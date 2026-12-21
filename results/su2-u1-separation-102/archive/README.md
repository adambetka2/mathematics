# Archived Legacy $\beta \in \{1.020, 1.022\}$ Certification Scripts

Preserved verbatim as the historical baseline audit reference:

- `audit_certificate.py` — Original Python + `mpmath.iv` + inline C pthreads $\beta = 1.020$ certifier (`461.8 s`).
- `push_l4.py` — Original Python/C $\beta = 1.022$ scaling push (`905.6 s`).
- `scaling_probe.py` — Original exploratory $L = 4$ scaling probe.

**Default replacement:** Use [`ymcore/python/ymcore/beta_cert.py`](../../../ymcore/python/ymcore/beta_cert.py), which executes the identical certified proof in **`25.4 s`** (`35.6×` faster on Apple M1 Pro Metal `cert-gpu`, or `238.7 s` on CPU NEON `cert-cpu`) with verified 6–16 digit parity and strict soundness enclosure.

To run the archived scripts verbatim via `verify.sh`, pass `--legacy`:
```bash
bash results/su2-u1-separation-102/verify.sh --legacy
```
