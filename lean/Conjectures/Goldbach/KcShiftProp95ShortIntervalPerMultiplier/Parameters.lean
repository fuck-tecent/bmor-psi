import Mathlib
namespace KcShift95
noncomputable def gap (γ : ℝ) (k : ℕ) := ((k : ℝ)-7)/4-γ
noncomputable def coeff (γ : ℝ) (k : ℕ) := min (1/100 : ℝ) (gap γ k/16)
noncomputable def energy (γ : ℝ) (k : ℕ) := 5+2*γ+gap γ k/2
noncomputable def Fval (γ : ℝ) (k : ℕ) := energy γ k+4*coeff γ k-2*(1-coeff γ k)
noncomputable def rho (γ : ℝ) (k : ℕ) := 1-gap γ k/(2*(k:ℝ))
noncomputable def iota (γ : ℝ) (k : ℕ) := 1-gap γ k/(k:ℝ)
noncomputable def tval (ι ϱ F d : ℝ) (k : ℕ) :=
  F+min (min 1 ((1/2)*((1/2)*(ι*(k:ℝ)-ϱ)-F))) ((1/2)*(ι*(k:ℝ)-ϱ-d-F))
noncomputable def budget (ι ϱ F d E C : ℝ) (k : ℕ) :=
  let t:=tval ι ϱ F d k
  let A:=t+d+3
  let c:=2*(k:ℝ)+3*A+1
  let En:=E+d+3
  let E1:=En+10*A+1
  let A2:=(E1+A+4*C+4)/2
  max (max (12*(2*(k:ℝ)*ι+En+4*C+3*A+3)) (10*(c+t+d+2)))
    (600*(4*A2+2*(k:ℝ)+3)/(1/11:ℝ)^3)

lemma parameter_bounds {γ : ℝ} {k : ℕ} (hγ : 0<γ) (hk : 7+4*γ<(k:ℝ)) :
    0<gap γ k ∧ 0<coeff γ k ∧ coeff γ k≤1/100 ∧ 16*coeff γ k≤gap γ k ∧
    0 < iota γ k ∧ iota γ k<rho γ k ∧ rho γ k<1 ∧
    0<Fval γ k ∧ 2*Fval γ k+rho γ k< iota γ k*(k:ℝ) ∧
    Fval γ k+(2*γ+1)+rho γ k< iota γ k*(k:ℝ) := by
  have hk0 : (0:ℝ)<k := by linarith
  have hg : 0<gap γ k := by dsimp [gap]; linarith
  have hC : 0<coeff γ k := lt_min (by norm_num) (div_pos hg (by norm_num))
  have hC1 : coeff γ k≤1/100 := min_le_left _ _
  have hCg : 16*coeff γ k≤gap γ k := by
    have h:=min_le_right (1/100:ℝ) (gap γ k/16)
    dsimp [coeff]; linarith
  have hgk : gap γ k<(k:ℝ) := by dsimp [gap]; linarith
  have hdiv : 0<gap γ k/(k:ℝ) := div_pos hg hk0
  have hdiv1 : gap γ k/(k:ℝ)<1 := (div_lt_one hk0).mpr hgk
  have hr : rho γ k=1-(gap γ k/(k:ℝ))/2 := by dsimp [rho]; ring
  have hi : iota γ k=1-gap γ k/(k:ℝ) := rfl
  have hik : iota γ k*(k:ℝ)=(k:ℝ)-gap γ k := by
    dsimp [iota]; field_simp <;> ring
  have hF : Fval γ k=3+2*γ+gap γ k/2+6*coeff γ k := by
    dsimp [Fval,energy]; ring
  have hkg : (k:ℝ)=7+4*γ+4*gap γ k := by dsimp [gap]; ring
  refine ⟨hg,hC,hC1,hCg,?_,?_,?_,?_,?_,?_⟩
  · rw [hi]; linarith
  · rw [hi,hr]; linarith
  · rw [hr]; linarith
  · rw [hF]; positivity
  · rw [hF,hik,hr]; nlinarith [hkg]
  · rw [hF,hik,hr]; nlinarith [hkg]

lemma tval_bounds {ι ϱ F d : ℝ} {k : ℕ}
    (h1 : 2*F+ϱ<ι*(k:ℝ)) (h2 : F+d+ϱ<ι*(k:ℝ)) :
    F<tval ι ϱ F d k ∧ tval ι ϱ F d k≤F+1 ∧
    2*tval ι ϱ F d k+ϱ<ι*(k:ℝ) ∧ tval ι ϱ F d k+d+ϱ<ι*(k:ℝ) := by
  let u := min (min (1:ℝ) ((1/2)*((1/2)*(ι*(k:ℝ)-ϱ)-F))) ((1/2)*(ι*(k:ℝ)-ϱ-d-F))
  have hu : 0<u := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hu1 : u≤1 := (min_le_left _ _).trans (min_le_left _ _)
  have hu2 : u≤(1/2)*((1/2)*(ι*(k:ℝ)-ϱ)-F) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hu3 : u≤(1/2)*(ι*(k:ℝ)-ϱ-d-F) := min_le_right _ _
  change F<F+u ∧ F+u≤F+1 ∧ 2*(F+u)+ϱ<ι*(k:ℝ) ∧ F+u+d+ϱ<ι*(k:ℝ)
  constructor; linarith
  constructor; linarith
  constructor <;> linarith

lemma budget_mono {ι ι' ϱ F d E C : ℝ} {k : ℕ} (hi : ι≤ι') :
    budget ι ϱ F d E C k ≤ budget ι' ϱ F d E C k := by
  have hm : ι*(k:ℝ)≤ι'*(k:ℝ) := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
  have ht : tval ι ϱ F d k ≤ tval ι' ϱ F d k := by
    unfold tval
    gcongr
  unfold budget
  apply max_le_max
  · apply max_le_max <;> nlinarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith

/-- Frozen budget is at least the source budget. The source has a strict gap iota<rho. -/
lemma source_budget_le_frozen {γ : ℝ} {k : ℕ} (hγ : 0<γ) (hk : 7+4*γ<(k:ℝ)) :
    budget (iota γ k) (rho γ k) (Fval γ k) (2*γ+1) (energy γ k) (coeff γ k) k ≤
    budget (rho γ k) (rho γ k) (Fval γ k) (2*γ+1) (energy γ k) (coeff γ k) k :=
  budget_mono (parameter_bounds hγ hk).2.2.2.2.2.1.le
end KcShift95
