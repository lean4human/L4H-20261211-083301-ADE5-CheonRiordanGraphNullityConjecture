import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (g : PowerSeries ℤ),
    PowerSeries.coeff 0 g % 2 = 1 →
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) g % 2 =
      PowerSeries.coeff k g % 2) →
    let A : Matrix (Fin n) (Fin n) ℝ :=
      fun i j =>
        if j.val < i.val then
          ((PowerSeries.coeff (i.val - 1) (g * (PowerSeries.X * g) ^ j.val) % 2 : ℤ) : ℝ)
        else if i.val < j.val then
          ((PowerSeries.coeff (j.val - 1) (g * (PowerSeries.X * g) ^ i.val) % 2 : ℤ) : ℝ)
        else 0
    A.det = 0 →
    ∀ (x : Fin n → ℝ), x ≠ 0 → A.mulVec x = 0 →
      ∀ i : Fin n, i.val % 2 = 0 → x i = 0
