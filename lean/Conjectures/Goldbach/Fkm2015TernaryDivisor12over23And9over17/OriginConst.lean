import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftOrigin

/-! At the origin all coordinates vanish except for the dummy variable at rank six.
Evaluation at this point descends through all six relations. -/
noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p : ℕ} [Fact p.Prime]

private def originPoint (large : Bool) (i : Fin 6) : ℂ_[p] :=
  if i = 4 ∧ large = false then 1 else 0

private lemma point_mem (large : Bool) (i : Fin 6) :
    ‖originPoint (p := p) large i‖ ≤ (p : ℝ) ^ (1/6 : ℝ) := by
  have hp := Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1:ℝ) ≤ p)
      (by norm_num : (0 : ℝ) ≤ 1/6)
  refine le_trans ?_ hp
  unfold originPoint
  split <;> simp

private lemma point_X {x : Fin 6 → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ (p:ℝ)^(1/6:ℝ))
    {i : Fin 6} (hi : x i = 0) (f : W p) : eval x hx (X i f) = 0 := by
  rw [X_apply, map_add, map_smul, map_mul, eval_var, hi, zero_mul, smul_zero, add_zero]
  change (∑' v : Idx, (eulerOp i f).coeff v * ∏ j, x j ^ v j) = 0
  refine Eq.trans (tsum_congr ?_) (tsum_zero (α := ℂ_[p]) (β := Idx))
  intro v
  by_cases h : v i = 0
  · simp [coeff_eulerOp, h]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_pow h]), mul_zero]

private lemma at_point {large : Bool} (f : W p)
    (hv : large = false → ∀ v : Idx, 0 < v 4 → f.coeff v = 0) :
    eval (originPoint large) (point_mem large) f = f.coeff 0 := by
  change (∑' v : Idx, f.coeff v * ∏ j, originPoint large j ^ v j) = _
  rw [tsum_eq_single 0]
  · simp
  intro v h
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  by_cases he : i = 4 ∧ large = false
  · rw [hv he.2 v (he.1 ▸ Nat.pos_of_ne_zero hi), zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [originPoint, ite_eq_right he, zero_pow hi]), mul_zero]

private lemma project_at_point {τ : Type} {T : τ → ℂ_[p]}
    {large : Bool} {A : Params large T} (D : Tower A) (t : τ)
    (ha : A.a t = 0) (hb : A.b t = if large then 0 else 1)
    (f : W p) (hv : large = false → ∀ v : Idx, 0 < v 4 → f.coeff v = 0) :
    (D.P t f).coeff 0 = f.coeff 0 := by
  have hp : large = false → ∀ v : Idx, 0 < v 4 → (D.P t f).coeff v = 0 := by
    intro hl v h
    apply (D.step6 t).support
    intro hs
    have hh := hs.1.2
    rw [hl] at hh
    exact Nat.not_lt_of_ge h hh
  rw [← at_point f hv, ← at_point (D.P t f) hp]
  have hX (i : Fin 6) (hi : ¬(i = 4 ∧ large = false)) (g : W p) :
      eval (originPoint large) (point_mem large) (X i g) = 0 :=
    point_X _ (ite_eq_right hi) g
  refine D.descent t (eval (originPoint large) (point_mem large)).toLinearMap ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro g
    simp [dxe, dx, hX 0 (by simp), hX 3 (by simp), hX 5 (by simp)]
  · intro g
    by_cases he : large = true
    · simp [dye, dy, ite_eq_left he, hX 1 (by simp), hX 4 (by simp [he]), hX 5 (by simp)]
    · simp [dye, dy, ite_eq_right he, hX 1 (by simp), hX 5 (by simp)]
  · intro g
    simp [dz, hX 2 (by simp), hX 5 (by simp)]
  · intro g
    simp [R1, L1, M1, ha, originPoint]
  · intro g
    cases large <;> simp [R2, L2, M2, hb, originPoint]
  · intro g
    cases large <;> simp [R3, L3, M3, originPoint]

theorem origin_const (hp : 101 < p) {τ : Type} {T : τ → ℂ_[p]}
    {large : Bool} {l : ℂ_[p]} {A : Params large T}
    (D : Tower A) (t : τ) (ha : A.a t = 0) (hb : A.b t = if large then 0 else 1)
    (_hl : A.l t = if large then l else 0) :
    (D.P t (Shift.T0 p hp large l 1)).coeff 0 = 1 := by
  rw [project_at_point D t ha hb _ (by rintro rfl; exact Shift.T0_coeff_v p hp l)]
  exact Shift.T0_coeff_zero p hp large l

end Dwork.FKM
