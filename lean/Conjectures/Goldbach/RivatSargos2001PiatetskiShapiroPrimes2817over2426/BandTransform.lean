import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DiagonalBlock
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.MonomialTransform

/-! # B transformation of a positive frequency-difference band

The tent weight and the linear phase in the original signed block remain
inside each frequency row. The error counts only the selected quadruples.
-/

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add eK_norm)

noncomputable section

def dualPowerSum (γ u a b : ℝ) : ℂ :=
  eK (-(1/8)) * ∑ ν ∈ stationaryModes γ u a b,
    (((γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))) *
      u^(1/(2*(1-γ))) * (-(ν : ℝ))^((γ-2)/(2*(1-γ))) : ℝ) : ℂ) *
    eK (((1-γ)*γ^(γ/(1-γ))) * u^(1/(1-γ)) * (-(ν : ℝ))^(-γ/(1-γ)))

def bandMultiplier (u ξ W : ℝ) (n r : ℕ) : ℂ :=
  ((max 0 (1 - |u| / W) : ℝ) : ℂ) * eK (((n : ℝ) - r) * ξ)

def dualGapBlock (B : Finset ℕ) (a b γ ξ W : ℝ) (h k : ℕ)
    (P : ℝ → Prop) [DecidablePred P] : ℂ :=
  ∑ n ∈ B, ∑ r ∈ B,
    let u := frequencyGap γ ((h,k),(n,r))
    if P u then bandMultiplier u ξ W n r * dualPowerSum γ u a b else 0

def bandQuadruples (A B : Finset ℕ) (γ : ℝ) (P : ℝ → Prop) [DecidablePred P] :
    Finset Quad :=
  ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun q => P (frequencyGap γ q))

def bandTransformError (γ M U : ℝ) : ℝ :=
  transformConstant * ((2 / Real.sqrt (γ*(1-γ))) * M^(1-γ/2) / Real.sqrt U +
    Real.log (2 + (2*U)*M^(γ-1)) + 1)

private theorem transformConstant_nonneg : 0 ≤ transformConstant := by
  unfold transformConstant
  have hh := PSScratch.BProcess.C_sp_nonneg (A2 := 4) (A3 := 8) (A4 := 24) (A5 := 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hh]

theorem bandMultiplier_norm {u ξ W : ℝ} (hW : 0 < W) (n r : ℕ) :
    ‖bandMultiplier u ξ W n r‖ ≤ 1 := by
  rw [bandMultiplier, norm_mul, eK_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith only [div_nonneg (abs_nonneg u) hW.le])

theorem weightedGapTerm_factor (K : Finset ℕ) (γ ξ W : ℝ) (h k n r : ℕ) :
    let u := frequencyGap γ ((h,k),(n,r))
    weightedGapTerm K γ ξ W h k n r =
      bandMultiplier u ξ W n r * ∑ m ∈ K, eK (u*(m : ℝ)^γ) := by
  intro u
  change ((max 0 (1 - |u| / W) : ℝ) : ℂ) *
      (∑ m ∈ K, eK (u*(m : ℝ)^γ + ((n : ℝ)-r)*ξ)) = _
  simp_rw [eK_add]
  rw [← sum_mul]
  unfold bandMultiplier
  ring

private theorem band_term_error {γ ξ W M U a b : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b)
    (hW : 0 < W) (hU : 0 < U) (h k n r : ℕ)
    (hband : let u := frequencyGap γ ((h,k),(n,r)); U ≤ u ∧ u ≤ 2*U) :
    let u := frequencyGap γ ((h,k),(n,r))
    ‖weightedGapTerm (Ioc ⌊a⌋₊ ⌊b⌋₊) γ ξ W h k n r -
      bandMultiplier u ξ W n r * dualPowerSum γ u a b‖ ≤ bandTransformError γ M U := by
  let u := frequencyGap γ ((h,k),(n,r))
  have hu : 0 < u := hU.trans_le hband.1
  let S := ∑ m ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, eK (u * (m : ℝ)^γ)
  have hfac : weightedGapTerm (Ioc ⌊a⌋₊ ⌊b⌋₊) γ ξ W h k n r =
      bandMultiplier u ξ W n r * S := weightedGapTerm_factor _ _ _ _ _ _ _ _
  change ‖weightedGapTerm _ _ _ _ _ _ _ _ - bandMultiplier u ξ W n r * dualPowerSum γ u a b‖ ≤ _
  rw [hfac, ← mul_sub, norm_mul]
  have htrans : ‖S - dualPowerSum γ u a b‖ ≤ _ := monomial_transform_closed hg hg' hu hM ha hb hab
  apply (mul_le_of_le_one_left (norm_nonneg _) (bandMultiplier_norm hW n r)).trans
  apply htrans.trans
  apply mul_le_mul_of_nonneg_left _ transformConstant_nonneg
  have hM0 := zero_lt_one.trans_le hM
  have hden := div_le_div_of_nonneg_left
    (show 0 ≤ (2 / Real.sqrt (γ*(1-γ))) * M^(1-γ/2) by positivity)
    (Real.sqrt_pos.mpr hU) (Real.sqrt_le_sqrt hband.1)
  have hlog : Real.log (2 + u*M^(γ-1)) ≤ Real.log (2 + (2*U)*M^(γ-1)) :=
    Real.log_le_log (by positivity) (add_le_add_right
      (mul_le_mul_of_nonneg_right hband.2 (Real.rpow_nonneg hM0.le _)) _)
  exact add_le_add_left (add_le_add hden hlog) 1

/-- Approximation in the sum of row norms. In particular the error remains
valid under arbitrary unit phase choices for the ordered pair (h,k). -/
theorem positive_band_transform {γ ξ W M U a b : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b) (hW : 0 < W) (hU : 0 < U)
    (A B : Finset ℕ) (P : ℝ → Prop) [DecidablePred P] (hP : ∀ u, P u → U ≤ u ∧ u ≤ 2*U) :
    (∑ h ∈ A, ∑ k ∈ A,
      ‖signedGapBlock (Ioc ⌊a⌋₊ ⌊b⌋₊) B γ ξ W h k P - dualGapBlock B a b γ ξ W h k P‖) ≤
      ((bandQuadruples A B γ P).card : ℝ) * bandTransformError γ M U := by
  let F := fun q : Quad => if P (frequencyGap γ q) then bandTransformError γ M U else 0
  have row (h k : ℕ) : ‖signedGapBlock (Ioc ⌊a⌋₊ ⌊b⌋₊) B γ ξ W h k P -
      dualGapBlock B a b γ ξ W h k P‖ ≤ ∑ n ∈ B, ∑ r ∈ B, F ((h,k),(n,r)) := by
    unfold signedGapBlock dualGapBlock
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n _
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro r _
    let u := frequencyGap γ ((h,k),(n,r))
    change ‖(if P u then weightedGapTerm _ _ _ _ _ _ _ _ else 0) -
      (if P u then bandMultiplier u ξ W n r * dualPowerSum γ u a b else 0)‖ ≤
      if P u then bandTransformError γ M U else 0
    by_cases hp : P u
    · simp only [ite_eq_left hp]
      exact band_term_error hg hg' hM ha hb hab hW hU h k n r (hP u hp)
    · simp [hp]
  calc
    _ ≤ ∑ h ∈ A, ∑ k ∈ A, ∑ n ∈ B, ∑ r ∈ B, F ((h,k),(n,r)) :=
      sum_le_sum fun h _ => sum_le_sum fun k _ => row h k
    _ = _ := by
      have hsum : (∑ q ∈ (A ×ˢ A) ×ˢ (B ×ˢ B), F q) =
          ((bandQuadruples A B γ P).card : ℝ) * bandTransformError γ M U := by
        dsimp [F]
        rw [← sum_filter]
        simp [bandQuadruples]
      simpa only [sum_product] using hsum

/-- The integer support of (a,b] is unchanged by replacing both endpoints
by their floors. Thus even a real interval of length less than one is
covered when it contains a lattice point in an integral dyadic block.
The stationary modes in this version use the canonical integer endpoints. -/
theorem positive_band_transform_nonempty {γ ξ W U a b : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    {M : ℕ} (hM : 1 ≤ M) (ha : (M : ℝ) ≤ a) (hb : b ≤ 2*(M : ℝ))
    (hne : (Ioc ⌊a⌋₊ ⌊b⌋₊).Nonempty) (hW : 0 < W) (hU : 0 < U)
    (A B : Finset ℕ) (P : ℝ → Prop) [DecidablePred P] (hP : ∀ u, P u → U ≤ u ∧ u ≤ 2*U) :
    (∑ h ∈ A, ∑ k ∈ A, ‖signedGapBlock (Ioc ⌊a⌋₊ ⌊b⌋₊) B γ ξ W h k P -
      dualGapBlock B (⌊a⌋₊ : ℝ) (⌊b⌋₊ : ℝ) γ ξ W h k P‖) ≤
      ((bandQuadruples A B γ P).card : ℝ) * bandTransformError γ M U := by
  obtain ⟨m, hm⟩ := hne
  have hlen : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ := (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  have ha' : M ≤ ⌊a⌋₊ := Nat.le_floor ha
  have hbf : 0 < ⌊b⌋₊ := by omega
  have hb0 : 0 ≤ b := (Nat.floor_pos.mp hbf).trans' zero_le_one
  simpa only [Nat.floor_natCast] using positive_band_transform (γ := γ) (ξ := ξ)
    (a := (⌊a⌋₊ : ℝ)) (b := (⌊b⌋₊ : ℝ)) hg hg' (by exact_mod_cast hM : 1 ≤ (M : ℝ))
    (by exact_mod_cast ha') ((Nat.floor_le hb0).trans hb) (by exact_mod_cast hlen) hW hU A B P hP

/-- A positive band of the off-diagonal in the precise row-norm form
which occurs in the squared Type I estimate. -/
theorem dyadic_positive_band_bound {γ ξ W M U a b D : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b) (hW : 0 < W) (hU : 0 < U)
    (H N : ℕ) :
    let A := Ico H (2*H)
    let B := Ioc N (2*N)
    let P := fun u : ℝ => D < u ∧ u < W ∧ U ≤ u ∧ u < 2*U
    (∑ h ∈ A, ∑ k ∈ A, ‖signedGapBlock (Ioc ⌊a⌋₊ ⌊b⌋₊) B γ ξ W h k P‖) ≤
      (∑ h ∈ A, ∑ k ∈ A, ‖dualGapBlock B a b γ ξ W h k P‖) +
        ((bandQuadruples A B γ P).card : ℝ) * bandTransformError γ M U := by
  intro A B P
  let S := signedGapBlock (Ioc ⌊a⌋₊ ⌊b⌋₊) B γ ξ W
  let T := dualGapBlock B a b γ ξ W
  have row (h k : ℕ) : ‖S h k P‖ ≤ ‖T h k P‖ + ‖S h k P - T h k P‖ := by
    simpa only [add_sub_cancel] using norm_add_le (T h k P) (S h k P - T h k P)
  have habs := positive_band_transform (ξ := ξ) hg hg' hM ha hb hab hW hU A B P
    (fun _ hp => ⟨hp.2.2.1, hp.2.2.2.le⟩)
  calc
    _ ≤ ∑ h ∈ A, ∑ k ∈ A, (‖T h k P‖ + ‖S h k P - T h k P‖) :=
      sum_le_sum fun h _ => sum_le_sum fun k _ => row h k
    _ ≤ _ := by
      simp only [sum_add_distrib]
      exact add_le_add_right habs _

/-- A literal spacing bound for the number of quadruples in any such band. -/
theorem bandQuadruples_card_le {γ U : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hU : 0 < U)
    {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ u, P u → U ≤ u ∧ u ≤ 2*U) :
    ((bandQuadruples (Ico H (2*H)) (Ioc N (2*N)) γ P).card : ℝ) ≤
      (4096/γ) * (2*U) * H * (N : ℝ)^(2-γ) + 32*(H : ℝ)*N*logWidth H N := by
  apply le_trans _ (nearDiagonal_card hg hg' (by positivity : 0 ≤ 2*U) hH hN)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hbox, hp⟩ := mem_filter.mp hq
  obtain ⟨hu, hu'⟩ := hP _ hp
  exact mem_filter.mpr ⟨hbox, (abs_of_pos (hU.trans_le hu)).symm ▸ hu'⟩

end
end RivatSargos2001
