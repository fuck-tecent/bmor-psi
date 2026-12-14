import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMomentRecombination

open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace DavenportLowFrequencies
open DavenportFourierShift (phase phase_add phase_continuous powerDiff)
open DavenportMomentBDG (wave boxVolume)
open DavenportShiftedAssembly
noncomputable section

def univariateWave (P : ℕ) (θ : ℝ) : ℂ := wave P 0 (![0,0,0,θ] : Fin 4 → ℝ)

def univariateMoment (M : Set ℝ) (P : ℕ) : ℝ :=
  ∫ θ : ℝ, ‖univariateWave P θ‖^(20:ℕ) ∂unitMeasure.restrict M

def lowProjection (M : Set ℝ) (P : ℕ) (a b : ℤ) : ℂ :=
  ∫ α : Fin 4 → ℝ,
    shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0) (fun j => if j = 2 then 0 else α j) *
      phase (-(a:ℝ)*α 0-(b:ℝ)*α 1) ∂topMinor M

private theorem top_phase_integrable (M : Set ℝ) (ν : Fin 4 → ℤ) :
    Integrable (fun α : Fin 4 → ℝ => phase (∑ i, (ν i:ℝ)*α i)) (topMinor M) := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  have hu (j : Fin 4) : Continuous (fun α : Fin 4 → ℝ => (ν j:ℝ)*α j) :=
    continuous_const.mul (continuous_apply j)
  have hs : Continuous (fun α : Fin 4 → ℝ => ∑ j, (ν j:ℝ)*α j) :=
    continuous_finsetSum Finset.univ (fun j _ => hu j)
  exact Integrable.mono' (integrable_const (1:ℝ)) (phase_continuous.comp hs).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)))

private theorem one_phase_integrable (M : Set ℝ) (h : ℤ) :
    Integrable (fun θ : ℝ => phase ((h:ℝ)*θ)) (unitMeasure.restrict M) := by
  let : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  let : IsFiniteMeasure (unitMeasure.restrict M) := by infer_instance
  exact Integrable.mono' (integrable_const (1:ℝ))
    (phase_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)))

def D {s P : ℕ} (xy : (Fin s → Fin P) × (Fin s → Fin P)) (j : ℕ) : ℤ :=
  powerDiff j (asInts xy.1) (asInts xy.2)

private theorem diff_as_D {s P : ℕ} (xy : (Fin s → Fin P) × (Fin s → Fin P)) (j : ℕ) :
    DavenportMomentBDG.diff j xy = D xy j := by
  unfold DavenportMomentBDG.diff DavenportMomentBDG.powSum D powerDiff asInts
  push_cast
  rw [Finset.sum_sub_distrib]

private theorem lowProjection_formula (M : Set ℝ) (P : ℕ) (a b : ℤ) :
    lowProjection M P a b =
    ∑ xy : (Fin 10 → Fin P) × (Fin 10 → Fin P), if D xy 1 = a ∧ D xy 2 = b then
      (∫ θ : ℝ, phase ((D xy 4:ℝ)*θ) ∂(unitMeasure.restrict M))
    else 0 := by
  classical
  let X := (Fin 10 → Fin P) × (Fin 10 → Fin P)
  let V (xy : X) : Fin 4 → ℤ := ![D xy 1-a,D xy 2-b,0,D xy 4]
  have he (xy : X) (α : Fin 4 → ℝ) :
      phase (∑ j : Fin 4, (D xy (j.val+1):ℝ)*(if j = 2 then 0 else α j))
       * phase (-(a:ℝ)*α 0-(b:ℝ)*α 1) =
        phase (∑ j : Fin 4, (V xy j:ℝ)*α j) := by
    rw [← phase_add, Fin.sum_univ_four, Fin.sum_univ_four]
    congr 1
    simp [V]
    ring
  unfold lowProjection
  calc
    _ = ∫ α : Fin 4 → ℝ, (∑ xy : X, phase (∑ j : Fin 4, (V xy j:ℝ)*α j)) ∂topMinor M := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun α => ?_
      change shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0) (fun j => if j = 2 then 0 else α j) *
        phase (-(a:ℝ)*α 0-(b:ℝ)*α 1) = _
      rw [shifted_product_expansion, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro xy _
      simp only [sub_zero,linearTwist,zero_mul,sub_self,Finset.sum_const_zero,zero_add]
      exact he xy α
    _ = _ := by
      rw [integral_finsetSum _ (fun xy _ => top_phase_integrable M (V xy))]
      apply Finset.sum_congr rfl
      intro xy _
      have h := integral_top_phase M 0 (V xy)
      simpa [V,sub_eq_zero] using h

private theorem univariate_formula (M : Set ℝ) (P : ℕ) :
    (univariateMoment M P:ℂ) = ∑ xy : (Fin 10 → Fin P) × (Fin 10 → Fin P),
      ∫ θ : ℝ, phase ((D xy 4:ℝ)*θ) ∂(unitMeasure.restrict M) := by
  unfold univariateMoment
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ θ : ℝ, (∑ xy : (Fin 10 → Fin P) × (Fin 10 → Fin P),
        phase ((D xy 4:ℝ)*θ)) ∂unitMeasure.restrict M := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun θ => ?_
      change ((‖univariateWave P θ‖^20:ℝ):ℂ) = _
      unfold univariateWave
      rw [show (20:ℕ) = 2*10 by rfl, DavenportMomentBDG.moment_expansion]
      apply Finset.sum_congr rfl
      intro xy _
      simp only [zero_mul,zero_add,Fin.sum_univ_four,diff_as_D]
      change DavenportMomentBDG.phase
        ((D xy 1:ℝ)*0+(D xy 2:ℝ)*0+(D xy 3:ℝ)*0+(D xy 4:ℝ)*θ) =
        phase ((D xy 4:ℝ)*θ)
      simp [DavenportMomentBDG.phase,phase]
    _ = _ := integral_finsetSum _ (fun xy _ => one_phase_integrable M (D xy 4))

private theorem D_bound {s P : ℕ} (xy : (Fin s → Fin P) × (Fin s → Fin P)) (j : ℕ) :
    |D xy j| ≤ (s:ℤ)*(P:ℤ)^j := by
  have h (w : Fin s → Fin P) (i : Fin s) :
      0 ≤ (asInts w i)^j ∧ (asInts w i)^j ≤ (P:ℤ)^j := by
    have h₀ : (0:ℤ) ≤ asInts w i := by unfold asInts; positivity
    have hb : asInts w i ≤ (P:ℤ) := by unfold asInts; exact_mod_cast (w i).isLt
    exact ⟨pow_nonneg h₀ _,pow_le_pow_left₀ h₀ hb _⟩
  have hsum (w : Fin s → Fin P) :
      (0:ℤ) ≤ (∑ i, (asInts w i)^j) ∧ (∑ i, (asInts w i)^j) ≤ (s:ℤ)*(P:ℤ)^j := by
    refine ⟨Finset.sum_nonneg (fun i _ => (h w i).1), ?_⟩
    exact (Finset.sum_le_sum (fun i _ => (h w i).2)).trans_eq (by simp)
  rw [D,powerDiff,Finset.sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith [(hsum xy.1).1,(hsum xy.2).2],
    by linarith [(hsum xy.2).1,(hsum xy.1).2]⟩

def rangeLow (P j : ℕ) : Finset ℤ :=
  Finset.Icc (-(10*(P:ℤ)^j)) (10*(P:ℤ)^j)

theorem univariateMoment_eq_lowProjections (M : Set ℝ) (P : ℕ) :
    (univariateMoment M P:ℂ) =
      ∑ a ∈ rangeLow P 1, ∑ b ∈ rangeLow P 2, lowProjection M P a b := by
  classical
  rw [univariate_formula]
  simp_rw [lowProjection_formula]
  rw [Finset.sum_comm]
  conv_rhs =>
    enter [2,b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  rw [Finset.sum_comm (s := rangeLow P 2) (t := rangeLow P 1)]
  let T := ∫ θ : ℝ, phase ((D xy 4:ℝ)*θ) ∂unitMeasure.restrict M
  change T = ∑ a ∈ rangeLow P 1, ∑ b ∈ rangeLow P 2,
    if D xy 1 = a ∧ D xy 2 = b then T else 0
  have h1 : D xy 1 ∈ rangeLow P 1 := Finset.mem_Icc.mpr (abs_le.mp (D_bound xy 1))
  have h2 : D xy 2 ∈ rangeLow P 2 := Finset.mem_Icc.mpr (abs_le.mp (D_bound xy 2))
  have h (a : ℤ) : (∑ b ∈ rangeLow P 2, if D xy 1 = a ∧ D xy 2 = b then T else 0) =
      if D xy 1 = a then T else 0 := by
    by_cases ha : D xy 1 = a
    · simp [ha,Finset.sum_ite_eq,h2]
    · simp [ha]
  simp_rw [h]
  simp [Finset.sum_ite_eq,h1]

private theorem shiftedProduct_zero_twists (P : ℕ) (α : Fin 4 → ℝ) :
    shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0) α = ((‖wave P 0 α‖^20:ℝ):ℂ) := by
  simp only [shiftedProduct,shiftedWave_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← mul_pow, Complex.mul_conj', ← pow_mul]
  norm_cast

theorem lowProjection_norm_le (M : Set ℝ) (P : ℕ) (a b : ℤ) :
    ‖lowProjection M P a b‖ ≤ ‖cubicOmittedIntegral M P‖ := by
  let f (α : Fin 4 → ℝ) := ‖wave P 0 (fun j => if j = 2 then 0 else α j)‖^20
  have hf : 0 ≤ ∫ α, f α ∂topMinor M := integral_nonneg (fun α => by dsimp [f]; positivity)
  have he : cubicOmittedIntegral M P = Complex.ofReal (∫ α, f α ∂topMinor M) := by
    unfold cubicOmittedIntegral
    simp_rw [shiftedProduct_zero_twists]
    change (∫ α, (f α:ℂ) ∂topMinor M) = Complex.ofReal (∫ α, f α ∂topMinor M)
    exact integral_complex_ofReal (μ := topMinor M) (f := f)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
  unfold lowProjection
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun α => ?_
  change ‖shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0)
    (fun j => if j = 2 then 0 else α j) * phase (-(a:ℝ)*α 0-(b:ℝ)*α 1)‖ = f α
  rw [shiftedProduct_zero_twists,norm_mul]
  have ho (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [ho,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem card_rangeLow {P : ℕ} (hP : 1 ≤ P) (j : ℕ) :
    ((rangeLow P j).card:ℝ) ≤ 21*(P:ℝ)^j := by
  rw [rangeLow, Int.card_Icc]
  have hp : (1:ℤ) ≤ P := by exact_mod_cast hP
  have hpow : (1:ℤ) ≤ (P:ℤ)^j := one_le_pow₀ hp
  have hn : 0 ≤ 10*(P:ℤ)^j+1 - -(10*(P:ℤ)^j) := by omega
  have He : (↑((10*(P:ℤ)^j+1 - -(10*(P:ℤ)^j)).toNat):ℤ) =
      10*(P:ℤ)^j+1 - -(10*(P:ℤ)^j) := Int.toNat_of_nonneg hn
  have he : ((10*(P:ℤ)^j+1 - -(10*(P:ℤ)^j)).toNat:ℝ) =
      10*(P:ℝ)^j+1 - -(10*(P:ℝ)^j) := by exact_mod_cast He
  rw [he]
  have Hpow : (1:ℝ) ≤ (P:ℝ)^j := by exact_mod_cast hpow
  linarith

/-- The explicit two-low-coordinate cost in Wooley (2.2). -/
theorem univariateMoment_le_cubicOmitted (M : Set ℝ) {P : ℕ} (hP : 1 ≤ P) :
    univariateMoment M P ≤ 441*(P:ℝ)^3*‖cubicOmittedIntegral M P‖ := by
  have hN : 0 ≤ univariateMoment M P :=
    integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have h1 := card_rangeLow hP 1
  have h2 := card_rangeLow hP 2
  let T := ‖cubicOmittedIntegral M P‖
  have h10 : 0 ≤ ((rangeLow P 1).card:ℝ) := by positivity
  have h20 : 0 ≤ ((rangeLow P 2).card:ℝ) := by positivity
  calc
    _ = ‖(univariateMoment M P:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN]
    _ = ‖∑ a ∈ rangeLow P 1, ∑ b ∈ rangeLow P 2, lowProjection M P a b‖ := by
      rw [univariateMoment_eq_lowProjections]
    _ ≤ ∑ a ∈ rangeLow P 1, ∑ b ∈ rangeLow P 2, ‖lowProjection M P a b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _a ∈ rangeLow P 1, ∑ _b ∈ rangeLow P 2, T :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => lowProjection_norm_le M P a b))
    _ = ((rangeLow P 1).card:ℝ)*((rangeLow P 2).card:ℝ)*T := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      have hh := mul_le_mul h1 h2 h20 (by positivity : 0 ≤ 21*(P:ℝ)^1)
      calc
        _ ≤ (21*(P:ℝ)^1*(21*(P:ℝ)^2))*T := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
        _ = _ := by ring

/-- Full quartic minor 20th-moment bound before applying the critical BDG count. -/
theorem univariateMoment_le_BDG {P : ℕ} (hP : 2 ≤ P) :
    univariateMoment (trueMinor P) P ≤ 441*(P:ℝ)^3 *
      ((1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P)*(DavenportMomentBDG.momentCount 4 10 (2*P):ℝ)) *
      (2*(1+Real.log P))^20) :=
  (univariateMoment_le_cubicOmitted _ (by omega)).trans
    (mul_le_mul_of_nonneg_left (DavenportMomentRecombination.cubicOmitted_le_BDG hP) (by positivity))

end
end DavenportLowFrequencies

