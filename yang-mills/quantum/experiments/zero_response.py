import numpy as np


def check_face(t: float, s: float, size: int = 128, order: int = 52) -> None:
    theta = np.pi * np.arange(1, size + 1) / (size + 1)
    x = np.cos(theta)
    sine = np.sin(theta)
    haar = 2 * sine**2 / (size + 1)
    dim = np.arange(1, order + 2, dtype=float)
    angle = theta[:, None] * dim
    chars = np.sin(angle) / sine[:, None]
    dchars = (dim * np.cos(angle) - x[:, None] * chars) / sine[:, None]
    vectors = dchars[:, 1:] / np.sqrt(dim[1:] ** 2 - 1)
    weight = haar * np.exp(t * (x - 1))
    multiplier = ((weight @ chars) / (weight.sum() * dim)) ** 4
    scalar = (chars * multiplier) @ chars.T
    vector = (vectors * multiplier[1:]) @ vectors.T
    root = np.exp(s * (x - 1) / 2)
    diagonal = root * np.sqrt(haar)
    _, eigenvectors = np.linalg.eigh(diagonal[:, None] * scalar * diagonal)
    psi = abs(eigenvectors[:, -1]) / np.sqrt(haar)
    a = root * psi
    z = scalar @ (haar * a)
    prob = haar * psi**2
    P = scalar * (haar * a) / z[:, None]
    C = vector * (haar * a) / z[:, None]
    identity = np.eye(size)

    def norm(h):
        return np.sqrt(prob @ (h * h))

    def error(left, right):
        return norm(left - right) / (1 + norm(right))

    force = s * sine
    u = -np.linalg.solve(identity - C, force)
    derivative_z = dchars @ (multiplier * (chars.T @ (haar * a)))
    vacuum_error = error(u, derivative_z / z - force)
    q = 2 * t / (2 * t + 4)
    assert np.max(np.abs(np.linalg.eigvals(C))) <= q + 1e-10
    f = chars[:, 1] + 0.41 * chars[:, 3] - 0.07 * chars[:, 6]
    gradient = dchars[:, 1] + 0.41 * dchars[:, 3] - 0.07 * dchars[:, 6]
    prediction_ratio = 0.0
    cancellation_error = 0.0
    for _ in range(5):
        f = f - prob @ f
        scale = norm(f)
        f, gradient = f / scale, gradient / scale
        prediction = np.linalg.solve(identity + P @ P, P @ f)
        loss = prob @ (f * (f - 2 * (P @ prediction)))
        prediction_ratio = max(prediction_ratio, 4 * norm(C @ gradient) ** 2 /
                               ((4 * s + 2 * t) * loss))
        f_next = P @ f
        dzf = dchars @ (multiplier * (chars.T @ (haar * a * f)))
        gradient_next = (dzf - f_next * derivative_z) / z
        response = C @ gradient + C @ (u * f) - f_next * (C @ u)
        cancellation_error = max(cancellation_error, error(gradient_next, response))
        f, gradient = f_next, gradient_next
    assert prediction_ratio <= 1 + 1e-9
    assert vacuum_error < 1e-7 and cancellation_error < 1e-7
    print(f"t={t:g} s={s:g}   max prediction ratio {prediction_ratio:.5f}   "
          f"vacuum error {vacuum_error:.2e}   force error {cancellation_error:.2e}")


if __name__ == "__main__":
    for temporal, spatial in [(2, 0), (3, 0.5), (6, 2), (10, 4), (12, 12)]:
        check_face(temporal, spatial)
