#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT_DIR"

# 1. Strip any non-interactive early-return guard from ~/.bashrc and persist
#    PATH and Lake cache environment variables idempotently.
touch "$HOME/.bashrc"
if [ "$(uname -s)" = "Linux" ]; then
  sed -i '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true
else
  sed -i '' '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true
fi

ensure_bashrc_line() {
  grep -qxF "$1" "$HOME/.bashrc" || printf '%s\n' "$1" >> "$HOME/.bashrc"
}

ensure_bashrc_line 'export PATH="$HOME/.elan/bin:$PATH"'
ensure_bashrc_line 'export LAKE_ARTIFACT_CACHE=1'
ensure_bashrc_line 'export LAKE_RESTORE_ARTIFACTS=1'

export PATH="$HOME/.elan/bin:$PATH"
export LAKE_ARTIFACT_CACHE=1
export LAKE_RESTORE_ARTIFACTS=1

# 2. Install elan and the pinned Lean toolchain from lean-toolchain.
if ! command -v elan >/dev/null 2>&1; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi

TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
if ! elan which lean >/dev/null 2>&1; then
  elan toolchain install "$TOOLCHAIN"
fi

# 3. On Linux, ensure bubblewrap (required by `lake check`) is installed and
#    configure COMPARATOR_BWRAP to split the malformed single-arg "--cap-drop ALL"
#    flag passed by leanprover/lean4:nightly-2026-12-13 while preserving full
#    bwrap sandboxing.
if [ "$(uname -s)" = "Linux" ]; then
  if ! command -v bwrap >/dev/null 2>&1; then
    if command -v apt-get >/dev/null 2>&1; then
      if [ "$(id -u)" -eq 0 ]; then
        DEBIAN_FRONTEND=noninteractive apt-get update -qq
        DEBIAN_FRONTEND=noninteractive apt-get install -y -qq bubblewrap
      elif command -v sudo >/dev/null 2>&1; then
        sudo DEBIAN_FRONTEND=noninteractive apt-get update -qq
        sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq bubblewrap
      fi
    fi
  fi

  if command -v bwrap >/dev/null 2>&1; then
    BWRAP_BIN="$(command -v bwrap)"
    mkdir -p "$HOME/.local/bin"
    cat > "$HOME/.local/bin/bwrap-lean" <<EOF
#!/usr/bin/env bash
set -euo pipefail
args=()
for arg in "\$@"; do
  if [ "\$arg" = "--cap-drop ALL" ]; then
    args+=(--cap-drop ALL)
  else
    args+=("\$arg")
  fi
done
exec "$BWRAP_BIN" "\${args[@]}"
EOF
    chmod +x "$HOME/.local/bin/bwrap-lean"
    ensure_bashrc_line 'export COMPARATOR_BWRAP="$HOME/.local/bin/bwrap-lean"'
    export COMPARATOR_BWRAP="$HOME/.local/bin/bwrap-lean"
  fi
fi

# 4. Install Python scientific dependencies used by verification & experiment
#    scripts without creating an untracked .venv inside the git repository.
PY_PKGS=(numpy scipy sympy mpmath networkx python-flint)
PY_CHECK='import numpy, scipy, sympy, mpmath, networkx, flint'
if command -v uv >/dev/null 2>&1; then
  if ! uv run python -c "$PY_CHECK" >/dev/null 2>&1; then
    PY_BIN="$(uv run python -c 'import sys; print(sys.executable)')"
    uv pip install --python "$PY_BIN" "${PY_PKGS[@]}"
  fi
elif command -v python3 >/dev/null 2>&1; then
  if ! python3 -c "$PY_CHECK" >/dev/null 2>&1; then
    python3 -m pip install --quiet "${PY_PKGS[@]}"
  fi
fi

# 5. Bootstrap .lake/downstream at the exact revision pinned in checks/bootstrap.sh,
#    fetch prebuilt Lake artifact caches, and apply checks/nightly.patch idempotently.
DOWN=.lake/downstream
REV="$(sed -n 's/^rev=//p' checks/bootstrap.sh | head -n 1)"
test -n "$REV"

export GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 MATHLIB_NO_CACHE_ON_UPDATE=1
if [ ! -e "$DOWN" ]; then
  mkdir -p .lake
  git init -q "$DOWN"
  git -C "$DOWN" remote add origin https://github.com/leanprover/downstream-lean4.git
  git -C "$DOWN" config remote.origin.promisor true
  git -C "$DOWN" config remote.origin.partialclonefilter blob:none
  git -C "$DOWN" fetch --no-tags --depth=1 --filter=blob:none origin "$REV"
  git -C "$DOWN" sparse-checkout set .downstream .meta mathlib4 batteries aesop \
    ProofWidgets4 plausible quote4 import-graph LeanSearchClient lean4-cli
  git -C "$DOWN" checkout -q --detach "$REV"
elif [ "$(git -C "$DOWN" rev-parse HEAD 2>/dev/null || true)" != "$REV" ]; then
  git -C "$DOWN" fetch --no-tags --depth=1 --filter=blob:none origin "$REV"
  git -C "$DOWN" checkout -q --force --detach "$REV"
fi

test "$(git -C "$DOWN" rev-parse HEAD)" = "$REV"
cmp lean-toolchain "$DOWN/lean-toolchain"

if [ -f "$DOWN/.meta/lake-config.toml" ]; then
  export LAKE_CONFIG="$ROOT_DIR/$DOWN/.meta/lake-config.toml"
  for repo in lean4-cli batteries quote4 aesop ProofWidgets4 import-graph LeanSearchClient plausible mathlib4; do
    if [ -d "$DOWN/$repo" ]; then
      lake --dir="$DOWN/$repo" cache get --scope "$TOOLCHAIN/$repo" >/dev/null 2>&1 || true
    fi
  done
fi

git -C "$DOWN" apply --reverse --check "$ROOT_DIR/checks/nightly.patch" 2>/dev/null || {
  git -C "$DOWN" apply --check "$ROOT_DIR/checks/nightly.patch"
  git -C "$DOWN" apply "$ROOT_DIR/checks/nightly.patch"
}

lean --version
lake --version
