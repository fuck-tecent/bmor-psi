import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportFourierShift
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMomentBDG
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportShiftKernel
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportCompletionL1
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportWideArcs

open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace DavenportShiftedAssembly
open DavenportFourierShift (phase phase_add phase_continuous phase_int_period powerDiff)
open DavenportMomentBDG (boxVolume wave momentCount twisted_product_le_count)
noncomputable section

def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

def topMinor (M : Set ℝ) : Measure (Fin 4 → ℝ) :=
  (boxVolume 4).restrict {x | x (3:Fin 4) ∈ M}

def coordinateMeasure (M : Set ℝ) (i : Fin 4) : Measure ℝ :=
  unitMeasure.restrict (if i = 3 then M else Set.univ)

theorem topMinor_le (M : Set ℝ) : topMinor M ≤ boxVolume 4 := Measure.restrict_le_self

theorem topMinor_pi (M : Set ℝ) : topMinor M = Measure.pi (coordinateMeasure M) := by
  unfold topMinor boxVolume
  have he : ({x : Fin 4 → ℝ | x (3:Fin 4) ∈ M} : Set (Fin 4 → ℝ)) =
      Set.univ.pi (fun j => if j = 3 then M else Set.univ) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      by_cases hj : j = 3
      · simpa [hj] using h
      · simp [hj]
    · intro h
      simpa using h 3
  rw [he, Measure.restrict_pi_pi]
  rfl

private theorem phase_sum {I : Type*} (S : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]

private theorem phase_conj (t : ℝ) : (starRingEnd ℂ) (phase t) = phase (-t) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Orthogonality for the three low coordinates, retaining the arbitrary
minor-arc measure in the highest coefficient. -/
theorem integral_top_phase (M : Set ℝ) (c : ℝ) (ν : Fin 4 → ℤ) :
    (∫ α : Fin 4 → ℝ, phase (c+∑ i : Fin 4, (ν i:ℝ)*α i) ∂topMinor M) =
      if ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 0 then
        (∫ θ : ℝ, phase (c+(ν 3:ℝ)*θ) ∂(unitMeasure.restrict M))
      else 0 := by
  classical
  let : ∀ i : Fin 4, SigmaFinite (coordinateMeasure M i) := fun i => by
    unfold coordinateMeasure unitMeasure
    infer_instance
  rw [topMinor_pi]
  simp_rw [phase_add, phase_sum]
  rw [integral_const_mul, integral_fin_nat_prod_eq_prod
      (μ := coordinateMeasure M) (fun (j : Fin 4) (x : ℝ) => phase ((ν j:ℝ)*x)),
      Fin.prod_univ_four]
  have h0 : ¬ ((0:Fin 4) = 3) := by decide
  have h1 : ¬ ((1:Fin 4) = 3) := by decide
  have h2 : ¬ ((2:Fin 4) = 3) := by decide
  simp only [coordinateMeasure,h0,h1,h2,ite_false,ite_true,Measure.restrict_univ]
  simp_rw [integral_const_mul, unitMeasure]
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), phase_int_period]
  by_cases H : ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 0
  · simp [H]
  · rcases not_and_or.mp H with h | h
    · simp [h]
    · rcases not_and_or.mp h with h | h
      · simp [h]
      · simp [h]

def shiftedWave (P : ℕ) (v : ℤ) (γ : ℝ) (α : Fin 4 → ℝ) : ℂ :=
  ∑ x : Fin P, phase (γ * ((((x.val+1:ℕ):ℤ)-v):ℝ) +
    ∑ j : Fin 4, α j*(((((x.val+1:ℕ):ℤ)-v):ℝ))^(j.val+1))

def shiftedProduct {s : ℕ} (P : ℕ) (v : ℤ) (γ δ : Fin s → ℝ) (α : Fin 4 → ℝ) : ℂ :=
  (∏ i, shiftedWave P v (γ i) α) * ∏ i, (starRingEnd ℂ) (shiftedWave P v (δ i) α)

def asInts {s P : ℕ} (x : Fin s → Fin P) : Fin s → ℤ := fun i => ((x i).val+1:ℕ)

def linearTwist {s : ℕ} (γ δ : Fin s → ℝ) (x y : Fin s → ℤ) : ℝ :=
  ∑ i, (γ i*(x i:ℝ)-δ i*(y i:ℝ))

theorem shiftedWave_zero (P : ℕ) (γ : ℝ) (α : Fin 4 → ℝ) :
    shiftedWave P 0 γ α = wave P γ α := by
  simp [shiftedWave, wave, DavenportMomentBDG.mainPhase, phase, DavenportMomentBDG.phase]

private theorem weighted_phase_diff {s : ℕ} (x y : Fin s → ℤ) (γ δ : Fin s → ℝ)
    (α : Fin 4 → ℝ) :
    (∑ i, (γ i*(x i:ℝ) + ∑ j : Fin 4, α j*(x i:ℝ)^(j.val+1))) -
    (∑ i, (δ i*(y i:ℝ) + ∑ j : Fin 4, α j*(y i:ℝ)^(j.val+1))) =
    linearTwist γ δ x y + (∑ j : Fin 4, (powerDiff (j.val+1) x y:ℝ)*α j) := by
  unfold linearTwist powerDiff
  push_cast
  simp only [Finset.sum_add_distrib]
  simp_rw [add_sub_add_comm]
  congr 1
  · rw [Finset.sum_sub_distrib]
  · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin 4)))]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The shifted product in Wooley's corrected (2.8), with independently
twisted Weyl factors before any bound is taken. -/
theorem shifted_product_expansion {s : ℕ} (P : ℕ) (v : ℤ) (γ δ : Fin s → ℝ)
    (α : Fin 4 → ℝ) :
    shiftedProduct P v γ δ α =
    ∑ xy : (Fin s → Fin P) × (Fin s → Fin P),
      let x := fun i => asInts xy.1 i-v
      let y := fun i => asInts xy.2 i-v
      phase (linearTwist γ δ x y + ∑ j : Fin 4, (powerDiff (j.val+1) x y:ℝ)*α j) := by
  unfold shiftedProduct shiftedWave
  rw [← map_prod]
  simp only [Fintype.prod_sum, map_sum, Fintype.sum_prod_type, ← phase_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [phase_conj, ← phase_add, ← sub_eq_add_neg]
  apply congrArg phase
  simpa [asInts] using weighted_phase_diff (fun i => asInts x i-v) (fun i => asInts y i-v) γ δ α

private theorem top_phase_integrable (M : Set ℝ) (c : ℝ) (ν : Fin 4 → ℤ) :
    Integrable (fun α : Fin 4 → ℝ => phase (c+∑ i, (ν i:ℝ)*α i)) (topMinor M) := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  have hu (j : Fin 4) : Continuous (fun α : Fin 4 → ℝ => (ν j:ℝ)*α j) :=
    continuous_const.mul (continuous_apply j)
  have hs : Continuous (fun α : Fin 4 → ℝ => ∑ j, (ν j:ℝ)*α j) :=
    continuous_finsetSum Finset.univ (fun j _ => hu j)
  have hc : Continuous (fun α : Fin 4 → ℝ => phase (c+∑ j, (ν j:ℝ)*α j)) :=
    phase_continuous.comp (continuous_const.add hs)
  exact Integrable.mono' (integrable_const (1:ℝ)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)))

def projectedIntegral {s : ℕ} (M : Set ℝ) (P : ℕ) (v h r : ℤ)
    (c : ℝ) (γ δ : Fin s → ℝ) : ℂ :=
  ∫ α : Fin 4 → ℝ, shiftedProduct P v γ δ α *
    phase (c-(h:ℝ)*α 2+(r:ℝ)*α 3) ∂topMinor M

private theorem projected_formula {s : ℕ} (M : Set ℝ) (P : ℕ) (v h r : ℤ)
    (c : ℝ) (γ δ : Fin s → ℝ) :
    projectedIntegral M P v h r c γ δ =
      ∑ xy : (Fin s → Fin P) × (Fin s → Fin P),
        let x := fun i => asInts xy.1 i-v
        let y := fun i => asInts xy.2 i-v
        if powerDiff 1 x y = 0 ∧ powerDiff 2 x y = 0 ∧ powerDiff 3 x y = h then
          (∫ θ : ℝ, phase (linearTwist γ δ x y + c + ((powerDiff 4 x y+r:ℤ):ℝ)*θ)
            ∂(unitMeasure.restrict M))
        else 0 := by
  classical
  let x (xy : (Fin s → Fin P) × (Fin s → Fin P)) := fun i => asInts xy.1 i-v
  let y (xy : (Fin s → Fin P) × (Fin s → Fin P)) := fun i => asInts xy.2 i-v
  let ν (xy : (Fin s → Fin P) × (Fin s → Fin P)) : Fin 4 → ℤ :=
    ![powerDiff 1 (x xy) (y xy), powerDiff 2 (x xy) (y xy),
      powerDiff 3 (x xy) (y xy)-h, powerDiff 4 (x xy) (y xy)+r]
  let d (xy : (Fin s → Fin P) × (Fin s → Fin P)) := linearTwist γ δ (x xy) (y xy) + c
  have he (xy : (Fin s → Fin P) × (Fin s → Fin P)) (α : Fin 4 → ℝ) :
      phase (linearTwist γ δ (x xy) (y xy) + ∑ j : Fin 4, (powerDiff (j.val+1) (x xy) (y xy):ℝ)*α j)
      * phase (c-(h:ℝ)*α 2+(r:ℝ)*α 3) =
      phase (d xy+∑ j : Fin 4, ((ν xy j:ℤ):ℝ)*α j) := by
    rw [← phase_add, Fin.sum_univ_four, Fin.sum_univ_four]
    congr 1
    simp [ν,d]
    ring
  unfold projectedIntegral
  calc
    _ = ∫ α : Fin 4 → ℝ, (∑ xy : (Fin s → Fin P) × (Fin s → Fin P),
          phase (d xy+∑ j : Fin 4, ((ν xy j:ℤ):ℝ)*α j)) ∂topMinor M := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun α => ?_
      change shiftedProduct P v γ δ α * phase (c-(h:ℝ)*α 2+(r:ℝ)*α 3) = _
      rw [shifted_product_expansion, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun xy _ => he xy α)
    _ = _ := by
      rw [integral_finsetSum _ (fun xy _ => top_phase_integrable _ _ _)]
      apply Finset.sum_congr rfl
      intro xy _
      rw [integral_top_phase]
      simp [ν,d,x,y,sub_eq_zero]

/-- Corrected shift identity (Wooley (2.12) before taking absolute values).
The constant and quartic frequency changes are both retained. -/
theorem corrected_projected_shift {s : ℕ} (M : Set ℝ) (P : ℕ) (v h : ℤ)
    (γ δ : Fin s → ℝ) :
    projectedIntegral M P v h 0 0 γ δ =
      projectedIntegral M P 0 h (-4*v*h) (DavenportFourierShift.correction v γ δ) γ δ := by
  classical
  rw [projected_formula, projected_formula]
  apply Finset.sum_congr rfl
  intro xy _
  simp only [sub_zero, add_zero]
  let x := asInts xy.1
  let y := asInts xy.2
  have hL := DavenportFourierShift.shift_locus x y v h
  by_cases hh : powerDiff 1 x y = 0 ∧ powerDiff 2 x y = 0 ∧ powerDiff 3 x y = h
  · rw [ite_eq_left (hL.mpr hh), ite_eq_left hh]
    have hQ := DavenportFourierShift.shift_quartic_on_locus x y (v := v) hh
    have hT : linearTwist γ δ (fun i => x i-v) (fun i => y i-v) =
        linearTwist γ δ x y + DavenportFourierShift.correction v γ δ :=
      DavenportFourierShift.lower_linear_shift x y v γ δ
    rw [hT,hQ]
    have he : powerDiff 4 x y - 4 * v * h = powerDiff 4 x y + (-4*v*h) := by ring
    rw [he]
  · rw [ite_eq_right (fun hv => hh (hL.mp hv)), ite_eq_right hh]

def symmetricKernel (H : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), phase (-(h:ℝ)*t)

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_at_integer (a : ℤ) : phase (a:ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

private theorem kernel_period_integer (P : ℕ) (t : ℝ) (a : ℤ) :
    DavenportCompletionL1.kernel P (t+(a:ℝ)) = DavenportCompletionL1.kernel P t := by
  unfold DavenportCompletionL1.kernel
  apply Finset.sum_congr rfl
  intro n _
  change phase (-(t+(a:ℝ))*(n:ℝ)) = phase (-t*(n:ℝ))
  have he : -(t+(a:ℝ))*(n:ℝ) = -t*(n:ℝ) + ((-a*(n:ℤ):ℤ):ℝ) := by push_cast; ring
  rw [he, phase_add, phase_at_integer, mul_one]

private theorem kernel_neg_norm (P : ℕ) (t : ℝ) :
    ‖DavenportCompletionL1.kernel P (-t)‖ = ‖DavenportCompletionL1.kernel P t‖ := by
  have E : DavenportCompletionL1.kernel P (-t) =
      (starRingEnd ℂ) (DavenportCompletionL1.kernel P t) := by
    unfold DavenportCompletionL1.kernel
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    change phase (-(-t)*(n:ℝ)) = (starRingEnd ℂ) (phase (-t*(n:ℝ)))
    rw [phase_conj]
    congr 1
    ring
  rw [E, Complex.norm_conj]

private theorem kernel_norm_reciprocal (P : ℕ) (B : ℝ) (hB : (P:ℝ) ≤ B) (t : ℝ) :
    ‖DavenportCompletionL1.kernel P t‖ ≤ 2*DavenportShiftKernel.recDist B t := by
  have hB0 : 0 ≤ B := (Nat.cast_nonneg P).trans hB
  let d := DavenportShiftKernel.distInt t
  have hd : d ≤ 1/2 := DavenportShiftKernel.distInt_le_half t
  have E₁ : ‖DavenportCompletionL1.kernel P t‖ = ‖DavenportCompletionL1.kernel P d‖ := by
    have E : t = (t-(round t:ℝ))+(round t:ℝ) := by ring
    rw [E, kernel_period_integer]
    dsimp [d, DavenportShiftKernel.distInt]
    by_cases h : 0 ≤ t-(round t:ℝ)
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), kernel_neg_norm]
  have hc := (DavenportCompletionL1.kernel_norm_le_card P t).trans hB
  change _ ≤ 2*(if d = 0 then B else min B (1/(2*d)))
  split_ifs with h
  · linarith
  · have hd0 : 0 < d := lt_of_le_of_ne (DavenportShiftKernel.distInt_nonneg t) (Ne.symm h)
    by_cases hc' : B ≤ 1/(2*d)
    · rw [min_eq_left hc']; linarith
    · rw [min_eq_right (le_of_not_ge hc'), show 2*(1/(2*d)) = 1/d by field_simp, E₁]
      exact DavenportCompletionL1.kernel_norm_le_inverse P hd0 hd

theorem symmetricKernel_norm_le {H : ℕ} {B : ℝ} (hB : ((2*H+1:ℕ):ℝ) ≤ B) (t : ℝ) :
    ‖symmetricKernel H t‖ ≤ 2*DavenportShiftKernel.recDist B t := by
  have E : symmetricKernel H t =
      phase ((H+1:ℕ)*t) * DavenportCompletionL1.kernel (2*H+1) t := by
    unfold symmetricKernel DavenportCompletionL1.kernel
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => (a+(H:ℤ)+1).toNat) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a ha b hb h
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
      omega
    · intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      refine ⟨(n:ℤ)-(H:ℤ)-1, Finset.mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
    · intro a ha
      have ha₁ := (Finset.mem_Icc.mp ha).1
      change phase (-(a:ℝ)*t) = phase ((H+1:ℕ)*t) * phase (-t*((a+(H:ℤ)+1).toNat:ℝ))
      rw [← phase_add]
      have hi : (((a+(H:ℤ)+1).toNat):ℤ) = a+(H:ℤ)+1 := Int.toNat_of_nonneg (by omega)
      have hh : ((a+(H:ℤ)+1).toNat:ℝ) = (a:ℝ)+(H:ℝ)+1 := by exact_mod_cast hi
      rw [hh]
      congr 1
      push_cast
      ring
  rw [E, norm_mul, phase_norm, one_mul]
  exact kernel_norm_reciprocal _ _ hB t

def trueMinor (P : ℕ) : Set ℝ :=
  Set.Ioc (0:ℝ) 1 \ DavenportWideArcs.band (DavenportWideArcs.cut P) (DavenportWideArcs.span P)

theorem measurable_trueMinor (P : ℕ) : MeasurableSet (trueMinor P) :=
  measurableSet_Ioc.diff (DavenportWideArcs.measurableSet_band _ _)

theorem trueMinor_average_kernel {P : ℕ} (hP : 2 ≤ P) {θ : ℝ} (hθ : θ ∈ trueMinor P) (u : ℝ) :
    (∑ v ∈ Finset.Icc 1 P, ‖symmetricKernel (10*P^3) (u+4*(v:ℝ)*θ)‖) / (P:ℝ) ≤
      1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P) := by
  have hθI : θ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ.1.1.le,hθ.1.2⟩
  obtain ⟨q,a,hqC,hqU,hac,happrox,_,_⟩ :=
    DavenportWideArcs.quartic_minor_dirichlet hP hθI hθ.2
  have hq : 0 < q := by omega
  have hlower : (P:ℝ)^(3/4:ℝ) ≤ (q:ℝ) := by
    refine (Nat.lt_floor_add_one ((P:ℝ)^(3/4:ℝ))).le.trans ?_
    exact_mod_cast (show DavenportWideArcs.cut P+1 ≤ q by omega)
  have hgcd : Int.gcd (a:ℤ) q = 1 := by simpa [Int.gcd, Nat.Coprime] using hac
  have happ : |θ-(a:ℤ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by simpa only [Int.cast_natCast] using happrox
  have hmain := DavenportShiftKernel.quartic_averaged_kernel hP hq hgcd happ hlower hqU u
  have hPR : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hP3 : (1:ℝ) ≤ (P:ℝ)^3 := one_le_pow₀ hPR
  have hB : (((2*(10*P^3)+1):ℕ):ℝ) ≤ 21*(P:ℝ)^3 := by push_cast; nlinarith
  calc
    _ ≤ (∑ v ∈ Finset.Icc 1 P, 2*DavenportShiftKernel.recDist (21*(P:ℝ)^3) (4*(v:ℝ)*θ+u))/(P:ℝ) := by
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
      intro v _
      rw [add_comm u]
      exact symmetricKernel_norm_le hB _
    _ = 2*((∑ v ∈ Finset.Icc 1 P, DavenportShiftKernel.recDist (21*(P:ℝ)^3) (4*(v:ℝ)*θ+u))/(P:ℝ)) := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := by nlinarith

private theorem shiftedWave_cont (P : ℕ) (v : ℤ) (γ : ℝ) :
    Continuous (shiftedWave P v γ) := by
  unfold shiftedWave
  refine continuous_finsetSum _ fun x _ => phase_continuous.comp ?_
  have h (j : Fin 4) :
      Continuous (fun α : Fin 4 → ℝ => α j * ((((x.val+1:ℕ):ℤ)-v:ℤ):ℝ)^(j.val+1)) :=
    (continuous_apply j).mul continuous_const
  have H : Continuous (fun α : Fin 4 → ℝ => ∑ j : Fin 4,
      α j * ((((x.val+1:ℕ):ℤ)-v:ℤ):ℝ)^(j.val+1)) :=
    continuous_finsetSum Finset.univ (fun j _ => h j)
  have hh := (continuous_const (y := γ * ((((x.val+1:ℕ):ℤ)-v:ℤ):ℝ))).add H
  simpa only [Int.cast_sub, Int.cast_natCast, Pi.add_def] using hh

private theorem shiftedWave_norm_le (P : ℕ) (v : ℤ) (γ : ℝ) (α : Fin 4 → ℝ) :
    ‖shiftedWave P v γ α‖ ≤ P := by
  unfold shiftedWave
  exact (norm_sum_le _ _).trans_eq (by simp [phase_norm])

private theorem shiftedProduct_cont {s : ℕ} (P : ℕ) (v : ℤ) (γ δ : Fin s → ℝ) :
    Continuous (shiftedProduct P v γ δ) := by
  unfold shiftedProduct
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun i _ => shiftedWave_cont P v (γ i))
  · exact continuous_finsetProd _ (fun i _ =>
      Complex.continuous_conj.comp (shiftedWave_cont P v (δ i)))

private theorem shiftedProduct_norm_le {s : ℕ} (P : ℕ) (v : ℤ) (γ δ : Fin s → ℝ) (α : Fin 4 → ℝ) :
    ‖shiftedProduct P v γ δ α‖ ≤ (P:ℝ)^(2*s) := by
  simp only [shiftedProduct, norm_mul, norm_prod, Complex.norm_conj]
  have hm (η : Fin s → ℝ) : ∏ i, ‖shiftedWave P v (η i) α‖ ≤ (P:ℝ)^s :=
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
       (fun i _ => shiftedWave_norm_le P v (η i) α)).trans_eq (by simp)
  rw [two_mul,pow_add]
  exact mul_le_mul (hm γ) (hm δ) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

private theorem integrable_projectedTerm {s : ℕ} (M : Set ℝ) (P : ℕ) (v h r : ℤ)
    (c : ℝ) (γ δ : Fin s → ℝ) :
    Integrable (fun α : Fin 4 → ℝ => shiftedProduct P v γ δ α *
      phase (c-(h:ℝ)*α 2+(r:ℝ)*α 3)) (topMinor M) := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  have hp : Continuous (fun α : Fin 4 → ℝ => c-(h:ℝ)*α 2+(r:ℝ)*α 3) :=
    (continuous_const.sub (continuous_const.mul (continuous_apply 2))).add
      (continuous_const.mul (continuous_apply 3))
  have hc := (shiftedProduct_cont P v γ δ).mul (phase_continuous.comp hp)
  refine Integrable.mono' (integrable_const ((P:ℝ)^(2*s))) hc.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun α => ?_
  rw [norm_mul, phase_norm, mul_one]
  exact shiftedProduct_norm_le P v γ δ α

private theorem sum_h_projection (M : Set ℝ) (P H : ℕ) (v : ℤ) (γ δ : Fin 10 → ℝ) :
    (∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), projectedIntegral M P v h 0 0 γ δ) =
      ∫ α : Fin 4 → ℝ, shiftedProduct P 0 γ δ α *
        phase (DavenportFourierShift.correction v γ δ) *
        symmetricKernel H (α 2+4*(v:ℝ)*α 3) ∂topMinor M := by
  let c := DavenportFourierShift.correction v γ δ
  let f (h : ℤ) (α : Fin 4 → ℝ) :=
    shiftedProduct P 0 γ δ α * phase (c-(h:ℝ)*α 2+((-4*v*h:ℤ):ℝ)*α 3)
  have hf (h : ℤ) : Integrable (f h) (topMinor M) :=
    integrable_projectedTerm M P 0 h (-4*v*h) c γ δ
  calc
    _ = ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), ∫ α, f h α ∂topMinor M := by
      simp_rw [corrected_projected_shift]
      rfl
    _ = ∫ α : Fin 4 → ℝ, (∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), f h α) ∂topMinor M :=
      (integral_finsetSum _ (fun h _ => hf h)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun α => ?_
      change (∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), f h α) =
        shiftedProduct P 0 γ δ α * phase c * symmetricKernel H (α 2+4*(v:ℝ)*α 3)
      unfold symmetricKernel
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      dsimp only [f]
      rw [mul_assoc (shiftedProduct P 0 γ δ α) (phase c), ← phase_add]
      congr 2
      push_cast
      ring

theorem projected_average_le_BDG {P : ℕ} (hP : 2 ≤ P) (γ δ : Fin 10 → ℝ) :
    ‖((P:ℂ)⁻¹)*(∑ v ∈ Finset.Icc 1 P,
        ∑ h ∈ Finset.Icc (-((10*P^3:ℕ):ℤ)) ((10*P^3:ℕ):ℤ),
          projectedIntegral (trueMinor P) (2*P) (v:ℤ) h 0 0 γ δ)‖
    ≤ 1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P)*(momentCount 4 10 (2*P):ℝ) := by
  let H := 10*P^3
  let M := trueMinor P
  let ν := topMinor M
  let C : ℝ := 1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P)
  let F (α : Fin 4 → ℝ) := shiftedProduct (2*P) 0 γ δ α
  let ω (v : ℕ) := phase (DavenportFourierShift.correction (v:ℤ) γ δ)
  let K (v : ℕ) (α : Fin 4 → ℝ) := symmetricKernel H (α 2+4*(v:ℝ)*α 3)
  let Q (α : Fin 4 → ℝ) := ∑ v ∈ Finset.Icc 1 P, F α*ω v*K v α
  have hI (v : ℕ) : Integrable (fun α => F α*ω v*K v α) ν := by
    have hi (h : ℤ) : Integrable
        (fun α => F α * phase (DavenportFourierShift.correction (v:ℤ) γ δ -
          (h:ℝ)*α 2+((-4*(v:ℤ)*h:ℤ):ℝ)*α 3)) ν :=
        integrable_projectedTerm M _ 0 h _ _ γ δ
    have hs := integrable_finsetSum (Finset.Icc (-(H:ℤ)) (H:ℤ)) (fun h _ => hi h)
    apply hs.congr
    refine Filter.Eventually.of_forall fun α => ?_
    change (∑ j ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), F α *
        phase (DavenportFourierShift.correction (v:ℤ) γ δ -
          (j:ℝ)*α 2+((-4*(v:ℤ)*j:ℤ):ℝ)*α 3)) = F α*ω v*K v α
    unfold K symmetricKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc (F α) (ω v)]
    unfold ω
    rw [← phase_add]
    congr 2
    push_cast
    ring
  have hQI : Integrable Q ν := integrable_finsetSum _ (fun v _ => hI v)
  have hId :
      (∑ v ∈ Finset.Icc 1 P, ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ),
        projectedIntegral M (2*P) (v:ℤ) h 0 0 γ δ) = ∫ α, Q α ∂ν := by
    simp_rw [sum_h_projection]
    exact (integral_finsetSum _ (fun v _ => hI v)).symm
  have hNorm (α : Fin 4 → ℝ) :
      ‖F α‖ = ∏ i : Fin 20, ‖wave (2*P) ((Fin.append γ δ) i) α‖ := by
    unfold F shiftedProduct
    simp only [norm_mul, norm_prod, Complex.norm_conj, shiftedWave_zero]
    rw [Fin.prod_univ_add (a := 10) (b := 10)]
    simp only [Fin.append_left,Fin.append_right]
  have hFI : Integrable (fun α => ‖F α‖) ν := by
    let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
    let : IsFiniteMeasure ν := by unfold ν topMinor; infer_instance
    refine Integrable.mono' (integrable_const (((2*P:ℕ):ℝ)^20))
      ((shiftedProduct_cont (2*P) 0 γ δ).norm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun α => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact shiftedProduct_norm_le (2*P) 0 γ δ α
  have hBound := twisted_product_le_count (k := 4) (s := 10)
    (by decide) (by decide) (2*P) (Fin.append (m := 10) (n := 10) γ δ) (topMinor_le M)
  simp_rw [← hNorm] at hBound
  have hα : ∀ᵐ α ∂ν, α (3:Fin 4) ∈ M :=
    ae_restrict_mem ((measurable_trueMinor P).preimage (measurable_pi_apply 3))
  have hPpos : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP0 : (0:ℝ) ≤ P := hPpos.le
  have hC : 0 ≤ C := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast (show 1≤P by omega))
    dsimp [C]
    positivity
  have hpt : ∀ᵐ α ∂ν, (P:ℝ)⁻¹*‖Q α‖ ≤ C*‖F α‖ := by
    filter_upwards [hα] with α ha
    have hv := trueMinor_average_kernel hP ha (α 2)
    calc
      _ ≤ (P:ℝ)⁻¹*(∑ v ∈ Finset.Icc 1 P, ‖F α*ω v*K v α‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ‖F α‖*((∑ v ∈ Finset.Icc 1 P, ‖K v α‖)/(P:ℝ)) := by
        have ho (v : ℕ) : ‖ω v‖ = 1 := phase_norm _
        simp_rw [norm_mul,ho,mul_one,← Finset.mul_sum]
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  change ‖((P:ℂ)⁻¹) * (∑ v ∈ Finset.Icc 1 P, ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ),
    projectedIntegral M (2*P) (v:ℤ) h 0 0 γ δ)‖ ≤ C*(momentCount 4 10 (2*P):ℝ)
  rw [hId,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (P:ℝ)⁻¹ * ∫ α, ‖Q α‖ ∂ν :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ α, (P:ℝ)⁻¹*‖Q α‖ ∂ν := by rw [integral_const_mul]
    _ ≤ ∫ α, C*‖F α‖ ∂ν := integral_mono_ae
      (hQI.norm.const_mul _) (hFI.const_mul _) hpt
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hBound hC

def cubicOmittedIntegral (M : Set ℝ) (P : ℕ) : ℂ :=
  ∫ α : Fin 4 → ℝ, shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0)
    (fun j => if j = 2 then 0 else α j) ∂topMinor M

private theorem integer_tuple_diff_bound {s P : ℕ} (x y : Fin s → Fin P) (j : ℕ) :
    |powerDiff j (asInts x) (asInts y)| ≤ (s:ℤ)*(P:ℤ)^j := by
  have hb (w : Fin s → Fin P) (i : Fin s) : 0 ≤ (asInts w i)^j ∧ (asInts w i)^j ≤ (P:ℤ)^j := by
    have hp : (0:ℤ) ≤ asInts w i := by unfold asInts; positivity
    have hb' : asInts w i ≤ (P:ℤ) := by
      unfold asInts
      exact_mod_cast (w i).isLt
    exact ⟨pow_nonneg hp _, pow_le_pow_left₀ hp hb' _⟩
  have hsum (w : Fin s → Fin P) :
      (0:ℤ) ≤ (∑ i, (asInts w i)^j) ∧ (∑ i, (asInts w i)^j) ≤ (s:ℤ)*(P:ℤ)^j := by
    refine ⟨Finset.sum_nonneg (fun i _ => (hb w i).1), ?_⟩
    exact (Finset.sum_le_sum (fun i _ => (hb w i).2)).trans_eq (by simp)
  rw [powerDiff, Finset.sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith [(hsum x).1,(hsum y).2],by linarith [(hsum x).2,(hsum y).1]⟩

/-- Recover the moment with its cubic coefficient omitted by adding the
cubic Fourier coefficients, using that each original tuple is in [1,P]. -/
theorem cubicOmitted_eq_projection_sum (M : Set ℝ) (P : ℕ) :
    cubicOmittedIntegral M P =
      ∑ h ∈ Finset.Icc (-((10*P^3:ℕ):ℤ)) ((10*P^3:ℕ):ℤ),
        projectedIntegral (s := 10) M P 0 h 0 0 (fun _ => 0) (fun _ => 0) := by
  classical
  let J := (10*P^3:ℕ)
  let X := (Fin 10 → Fin P) × (Fin 10 → Fin P)
  let D (xy : X) (j : ℕ) := powerDiff j (asInts xy.1) (asInts xy.2)
  let V (xy : X) : Fin 4 → ℤ := ![D xy 1, D xy 2, 0, D xy 4]
  let T (xy : X) : ℂ := ∫ θ : ℝ, phase ((D xy 4:ℝ)*θ) ∂(unitMeasure.restrict M)
  have he :
      cubicOmittedIntegral M P = ∑ xy : X, if D xy 1 = 0 ∧ D xy 2 = 0 then T xy else 0 := by
    unfold cubicOmittedIntegral
    calc
      _ = ∫ α : Fin 4 → ℝ, (∑ xy : X, phase (0+∑ j : Fin 4, (V xy j:ℝ)*α j)) ∂topMinor M := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun α => ?_
        change shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0)
          (fun j => if j = 2 then 0 else α j) = _
        rw [shifted_product_expansion]
        apply Finset.sum_congr rfl
        intro xy _
        simp only [sub_zero, linearTwist, zero_mul, sub_self, Finset.sum_const_zero, zero_add]
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp [V,D]
      _ = _ := by
        rw [integral_finsetSum _ (fun xy _ => top_phase_integrable M 0 (V xy))]
        apply Finset.sum_congr rfl
        intro xy _
        rw [integral_top_phase]
        simp [V,T]
  rw [he]
  simp_rw [projected_formula, sub_zero, add_zero, linearTwist, zero_mul, sub_self,
    Finset.sum_const_zero, zero_add]
  change (∑ xy : X, if D xy 1 = 0 ∧ D xy 2 = 0 then T xy else 0) =
    ∑ h ∈ Finset.Icc (-(J:ℤ)) (J:ℤ),
      ∑ xy : X, if D xy 1 = 0 ∧ D xy 2 = 0 ∧ D xy 3 = h then T xy else 0
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  have hb := integer_tuple_diff_bound xy.1 xy.2 3
  have hmem : D xy 3 ∈ Finset.Icc (-(J:ℤ)) (J:ℤ) := by
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    dsimp [D,J]
    exact hb
  by_cases hh : D xy 1 = 0 ∧ D xy 2 = 0
  · simp [hh,Finset.sum_ite_eq,hmem]
  · have hn (h : ℤ) : ¬ (D xy 1 = 0 ∧ D xy 2 = 0 ∧ D xy 3 = h) :=
      fun h' => hh ⟨h'.1,h'.2.1⟩
    simp [hh,hn]

end
end DavenportShiftedAssembly

