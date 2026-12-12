import Target

private def RiordanExample.coefficient : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
      if (k + 1) % 2 = 1 then coefficient (k / 2)
      else if k + 1 ∈ ({6, 8, 12} : Finset ℕ) then 1 else 0
termination_by k => k
decreasing_by omega

private def RiordanExample.series : PowerSeries ℤ :=
  PowerSeries.mk RiordanExample.coefficient

private theorem RiordanExample.odd_coefficient (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) RiordanExample.series % 2 =
      PowerSeries.coeff k RiordanExample.series % 2 := by
  simp only [RiordanExample.series, PowerSeries.coeff_mk]
  rw [RiordanExample.coefficient.eq_2, ite_eq_left (by omega)]
  rw [show 2 * k / 2 = k by omega]

private def RiordanExample.column : ℕ → ℕ → ℤ
  | 0, d => RiordanExample.coefficient d
  | _ + 1, 0 => 0
  | j + 1, d + 1 =>
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
        RiordanExample.coefficient ab.1 * column j ab.2

private theorem RiordanExample.column_eq (j d : ℕ) :
    PowerSeries.coeff d
      (RiordanExample.series * (PowerSeries.X * RiordanExample.series) ^ j) =
        RiordanExample.column j d := by
  induction j generalizing d with
  | zero => simp [RiordanExample.column, RiordanExample.series]
  | succ j ih =>
    have h :
        RiordanExample.series * (PowerSeries.X * RiordanExample.series) ^ (j + 1) =
          PowerSeries.X * (RiordanExample.series *
            (RiordanExample.series * (PowerSeries.X * RiordanExample.series) ^ j)) := by
      rw [pow_succ]
      ac_rfl
    rw [h]
    cases d with
    | zero => simp [RiordanExample.column]
    | succ d =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, RiordanExample.column]
      congr 1
      funext ab
      rw [ih]
      simp [RiordanExample.series]

private def RiordanExample.adjacency (i j : Fin 15) : ℤ :=
  if j.val < i.val then RiordanExample.column j.val (i.val - 1) % 2
  else if i.val < j.val then RiordanExample.column i.val (j.val - 1) % 2
  else 0

private def RiordanExample.vector : Fin 15 → ℤ :=
  ![-1, 1, 0, 0, -1, 1, 0, 1, 1, -2, 0, 1, 1, -1, 1]

private theorem RiordanExample.kernel_entries (i : Fin 15) :
    (∑ j : Fin 15, RiordanExample.adjacency i j * RiordanExample.vector j) = 0 := by
  fin_cases i <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have claim := h 15 (by decide) RiordanExample.series
    (by simp [RiordanExample.series, RiordanExample.coefficient])
    RiordanExample.odd_coefficient
  dsimp only at claim
  let A : Matrix (Fin 15) (Fin 15) ℝ := fun i j =>
    (RiordanExample.adjacency i j : ℝ)
  have hA : (fun i j : Fin 15 =>
      if j.val < i.val then
        ((PowerSeries.coeff (i.val - 1)
          (RiordanExample.series * (PowerSeries.X * RiordanExample.series) ^ j.val) % 2 : ℤ) : ℝ)
      else if i.val < j.val then
        ((PowerSeries.coeff (j.val - 1)
          (RiordanExample.series * (PowerSeries.X * RiordanExample.series) ^ i.val) % 2 : ℤ) : ℝ)
      else 0) = A := by
    funext i j
    simp only [A, RiordanExample.adjacency, RiordanExample.column_eq]
    split_ifs <;> simp
  rw [hA] at claim
  let v : Fin 15 → ℝ := fun i => RiordanExample.vector i
  have hv0 : v 0 = -1 := by norm_num [v, RiordanExample.vector]
  have hv : v ≠ 0 := by
    intro heq
    have hz : v 0 = 0 := congrFun heq 0
    linarith
  have hAv : A.mulVec v = 0 := by
    funext i
    have hi := congrArg (fun z : ℤ => (z : ℝ)) (RiordanExample.kernel_entries i)
    push_cast at hi
    simpa [A, v, Matrix.mulVec, dotProduct] using hi
  have hdet : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hAv⟩
  have hz := claim hdet v hv hAv 0 (by decide)
  linarith
