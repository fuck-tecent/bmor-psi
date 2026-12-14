import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Parameters
namespace KcShift95
noncomputable section

def budgetAt (ι t d E C : ℝ) (k : ℕ) : ℝ :=
  let A := t+d+3
  let c := 2*(k:ℝ)+3*A+1
  let En := E+d+3
  let E1 := En+10*A+1
  let A2 := (E1+A+4*C+4)/2
  max (max (12*(2*(k:ℝ)*ι+En+4*C+3*A+3)) (10*(c+t+d+2)))
    (600*(4*A2+2*(k:ℝ)+3)/(1/11:ℝ)^3)

theorem budgetAt_lt {ι t t' d E C : ℝ} {k : ℕ} (ht : t < t') :
    budgetAt ι t d E C k < budgetAt ι t' d E C k := by
  simp only [budgetAt]
  refine max_lt (max_lt ?_ ?_) ?_
  · apply lt_of_lt_of_le _ ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  · apply lt_of_lt_of_le _ ((le_max_right _ _).trans (le_max_left _ _))
    linarith
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    norm_num
    linarith

theorem inner_budget {γ : ℝ} {k : ℕ} (hγ : 0 < γ) (hk : 7+4*γ < (k:ℝ))
    {B : ℝ} (hB : budget (rho γ k) (rho γ k) (Fval γ k) (2*γ+1) (energy γ k) (coeff γ k) k ≤ B) :
    ∃ t B' : ℝ, Fval γ k < t ∧ 2*t+rho γ k < iota γ k*k ∧
      t+(2*γ+1)+rho γ k < iota γ k*k ∧
      budgetAt (iota γ k) t (2*γ+1) (energy γ k) (coeff γ k) k ≤ B' ∧ 2 ≤ B' ∧ B' < B := by
  obtain ⟨hg,hC,hCsmall,hCg,hι,hιρ,hρ,hF,hF1,hF2⟩ := parameter_bounds hγ hk
  let ts := tval (iota γ k) (rho γ k) (Fval γ k) (2*γ+1) k
  obtain ⟨ht,ht1,h2t,ht2⟩ := tval_bounds hF1 hF2
  let t := (Fval γ k+ts)/2
  have hFt : Fval γ k < t := by dsimp [t,ts]; linarith
  have htt : t < ts := by dsimp [t,ts]; linarith
  have hlt := budgetAt_lt (ι := iota γ k) (d := 2*γ+1) (E := energy γ k) (C := coeff γ k) (k := k) htt
  have hm : budgetAt (iota γ k) ts (2*γ+1) (energy γ k) (coeff γ k) k ≤ B :=
    (source_budget_le_frozen hγ hk).trans hB
  let bi := budgetAt (iota γ k) t (2*γ+1) (energy γ k) (coeff γ k) k
  have hbi : bi < B := hlt.trans_le hm
  have hEr : 0 < energy γ k := by unfold energy; linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hfirst : 2 ≤ bi := by
    unfold bi budgetAt
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    have hki : 0 ≤ (k:ℝ)*iota γ k := mul_nonneg hk0 hι.le
    linarith
  refine ⟨t,(bi+B)/2,hFt,?_,?_,?_,?_,?_⟩
  · change 2*ts+rho γ k < _ at h2t
    linarith
  · change ts+(2*γ+1)+rho γ k < _ at ht2
    linarith
  · change bi ≤ _; linarith
  · linarith
  · linarith
end
end KcShift95
