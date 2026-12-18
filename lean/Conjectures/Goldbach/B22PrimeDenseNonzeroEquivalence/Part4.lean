import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part3

section

-- B22PrimeDenseNonzeroProof.B22SingleMixedNearEstimate

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof.B22SingleMixedNear

noncomputable section

open DyadicMixedB3ShortStep (bigStep bigStep_pos bigStep_le B2cut Hcut
  finalScaleB sum_energy_tails_bigStep_le)
open DyadicMixedB4ArcGeometry (radius)
open DyadicMixedB4BilinearBlock (primitiveBlock)
open DyadicMixedB4BilinearEnergy (blockEnergy)
open DyadicMixedB4BlockModulus (norm_primitiveBlock_le)
open DyadicMixedB4DyadicPartition (dyadicBase dyadicBase_positive dyadicIndices
  dyadic_sum_partition mem_dyadicInterval)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget tailWeight tailWeight_nonnegative blockEnergy_nonnegative)
open DyadicMixedB4GcdSeries (gcdSeriesConstant gcdSeriesConstant_nonnegative)
open DyadicMixedB4ModulusAggregate (conductorCost sum_weighted_moduli_le)
open DyadicMixedB4Scale (cutoffR)
open DyadicMixedB4TailScale (natLog_succ_le)
open B22SecondaryWaves (Index indices step step_bounds shortBand weight fibre_norm_le)

private def dyadicShorts (n k : ℕ) : Finset ℕ :=
  (shortBand n).filter fun a => Nat.log 2 a = k

private def dyadicAtom (n : ℕ) (lhs : ℕ → ℂ) (k : ℕ) (i : Index) (q : ℕ) : ℂ :=
  primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
    (cutoff n) (dyadicShorts n k) (shortWeight n lhs)

private theorem primitive_eq_sum_dyadic (n : ℕ) (lhs rhs : ℕ → ℂ) (hn0 : 0 < n) :
    primitiveValue n lhs rhs =
      ∑ k ∈ dyadicIndices n, sumAtoms n rhs (dyadicAtom n lhs k) := by
  have each (i : Index) (q : ℕ) :
      primitiveAtom n lhs i q = ∑ k ∈ dyadicIndices n, dyadicAtom n lhs k i q := by
    unfold primitiveAtom dyadicAtom dyadicShorts primitiveBlock
    exact dyadic_sum_partition _ n
      (fun a ha => (mem_Ioc.mp ha).2.trans (B12Generic.b2cut_le n hn0)) _
  calc
    _ = ∑ i ∈ indices n, weight n rhs i *
        ∑ q ∈ moduli n i, ∑ k ∈ dyadicIndices n, dyadicAtom n lhs k i q := by
      unfold primitiveValue sumAtoms
      simp only [each]
    _ = ∑ i ∈ indices n, ∑ k ∈ dyadicIndices n, weight n rhs i *
        ∑ q ∈ moduli n i, dyadicAtom n lhs k i q := by
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm, mul_sum]
    _ = _ := sum_comm

/-- The B12 primitive block estimate, with the genuine Vaughan wave family on the
right and the original complex short phase on the left. -/
private theorem norm_dyadic_primitive_le (n : ℕ) (lhs rhs : ℕ → ℂ) (k : ℕ)
    {T : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖sumAtoms n rhs (dyadicAtom n lhs k)‖ ≤
      (3 * T ^ 3) * (2048000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 6 *
        (n : ℝ) ^ (255 / 256 : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hLog : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  by_cases hne : (dyadicShorts n k).Nonempty
  · let A := dyadicBase k
    let M := bigStep n
    let U := cutoff n
    let C := T ^ 2 * (16 + 24 * Real.log ((n : ℝ) + 1))
    let W := 3 * T ^ 3 * logBudget n
    let energy := blockEnergy n A U
    let cost := conductorCost (Icc 1 (2 * A)) (Icc 1 M) n.divisors energy
    let tail := ∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 M, ∑ f ∈ n.divisors,
      tailWeight (cutoffR n) g f d * energy g d
    have hCn : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))))
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have ha0 := dyadicBase_positive k
    have hm0 := bigStep_pos n hn0
    have hmN := bigStep_le n hn0
    have hRange : dyadicShorts n k ⊆ Ico A (2 * A) := by
      intro a ha
      obtain ⟨ha, hlog⟩ := mem_filter.mp ha
      exact mem_dyadicInterval ((Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1) hlog
    obtain ⟨a, ha⟩ := hne
    have haBand := mem_Ioc.mp (mem_filter.mp ha).1
    have haDyad := mem_Ico.mp (hRange ha)
    have haB : A ≤ B2cut n := haDyad.1.trans haBand.2
    have hU : U < 2 * A := ((B12Scales.cut_order n hn0).1.trans_lt haBand.1).trans haDyad.2
    have hr : radius M ≤ 1 := by
      have hm : (1 : ℝ) ≤ M := by exact_mod_cast hm0
      have hm2 : 0 < (M : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hm0.ne')
      unfold radius
      exact (div_le_one (mul_pos (by norm_num : (0 : ℝ) < 8) hm2)).mpr
        ((one_le_pow₀ hm).trans (le_mul_of_one_le_left hm2.le (by norm_num : (1 : ℝ) ≤ 8)))
    have each (i : Index) (hi : i ∈ indices n) (q : ℕ) (hq : q ∈ moduli n i) :
        ‖dyadicAtom n lhs k i q‖ ≤ C / (step i : ℝ) * cost q := by
      have hqd := (mem_filter.mp hq).1
      obtain ⟨hi0, hiM⟩ := step_bounds hi
      exact norm_primitiveBlock_le n M (B2cut n) (Hcut n) q (step i)
        (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
        U A hn0 ha0 (Nat.pos_of_mem_divisors hqd)
        ((Nat.le_of_dvd hi0 (Nat.dvd_of_mem_divisors hqd)).trans hiM) hmN hr
        (dyadicShorts n k) hRange (shortWeight n lhs) hT0
        (fun a ha => shortWeight_norm_le n lhs hn0 hDiv hL (mem_filter.mp ha).1) hDiv
    have weightBound (s : ℕ) (hs : s ∈ Icc 1 M) :
        (∑ i ∈ (indices n).filter (fun i => step i = s), ‖weight n rhs i‖) ≤ W := by
      obtain ⟨hs1, hsM⟩ := mem_Icc.mp hs
      exact fibre_norm_le n s rhs hs1 (hsM.trans hmN) hmN hT hDiv (fun a _ => hR a)
    have hMain := sum_weighted_moduli_le (indices n) step (fun i => ‖weight n rhs i‖)
      (cutoffR n) M hm0 hW (fun _ hi => mem_Icc.mpr (step_bounds hi)) weightBound
      (Icc 1 (2 * A)) (Icc 1 M) n.divisors energy
      (fun _ hg => (mem_Icc.mp hg).1) (fun _ hd => (mem_Icc.mp hd).1)
      (fun _ hf => Nat.pos_of_mem_divisors hf) (fun g _ d _ => blockEnergy_nonnegative n A U g d)
    have hTail := sum_energy_tails_bigStep_le hn ha0 haB hU hT0 hDiv
    have hTail0 : 0 ≤ tail :=
      sum_nonneg fun g _ => sum_nonneg fun d _ => sum_nonneg fun f _ =>
        mul_nonneg (tailWeight_nonnegative _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _)
    have hC : C ≤ 40 * T ^ 2 * logBudget n := by
      have logPlus : Real.log ((n : ℝ) + 1) ≤ logBudget n :=
        (Real.log_le_log (by positivity) (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
      dsimp [C]
      calc
        _ ≤ T ^ 2 * (40 * logBudget n) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith only [logPlus, one_le_logBudget n]
        _ = _ := by ring
    have hMlog0 : 0 ≤ 1 + Real.log (M : ℝ) :=
      (add_nonneg) zero_le_one (Real.log_nonneg (by exact_mod_cast hm0))
    have hMlog : 1 + Real.log (M : ℝ) ≤ logBudget n := by
      have hM' : (M : ℝ) ≤ n := by exact_mod_cast hmN
      have hLog' : Real.log (M : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast hm0) (hM'.trans (by linarith))
      exact add_le_add_right hLog' 1
    unfold sumAtoms
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ indices n, ‖weight n rhs i‖ * ∑ q ∈ moduli n i, C / (step i : ℝ) * cost q := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (each i hi)))
          (norm_nonneg _)
      _ = C * (∑ i ∈ indices n, (‖weight n rhs i‖ / (step i : ℝ)) * ∑ q ∈ moduli n i, cost q) := by
        conv_rhs => rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [← mul_sum]
        ring
      _ ≤ C * ((W * (1 + Real.log (M : ℝ))) * tail) :=
        mul_le_mul_of_nonneg_left hMain hCn
      _ ≤ (40 * T ^ 2 * logBudget n) * ((W * logBudget n) *
          (51200 * gcdSeriesConstant * T ^ 2 * logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ))) := by
        apply mul_le_mul hC _ (mul_nonneg (mul_nonneg hW hMlog0) hTail0) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMlog hW) hTail hTail0 (mul_nonneg hW hLog)
      _ = _ := by dsimp [W]; ring
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hne
    have hg := gcdSeriesConstant_nonnegative
    simp [sumAtoms, dyadicAtom, primitiveBlock, hEmpty]
    positivity

private theorem norm_primitiveValue_le (n : ℕ) (lhs rhs : ℕ → ℂ) {T : ℝ}
    (hn : 2 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖primitiveValue n lhs rhs‖ ≤ (3 * T ^ 3) * (10240000 * gcdSeriesConstant * finalScaleB n T) := by
  let C := (3 * T ^ 3) * (2048000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 6 *
    (n : ℝ) ^ (255 / 256 : ℝ))
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hCg := gcdSeriesConstant_nonnegative
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [primitive_eq_sum_dyadic n lhs rhs (by omega)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ dyadicIndices n, C := sum_le_sum fun k _ => norm_dyadic_primitive_le n lhs rhs k hn hT hDiv hL hR
    _ = ((Nat.log 2 n : ℝ) + 1) * C := by simp [dyadicIndices, nsmul_eq_mul]
    _ ≤ (5 * logBudget n) * C := mul_le_mul_of_nonneg_right (natLog_succ_le hn le_rfl) hC
    _ = _ := by dsimp [C, finalScaleB]; ring

def nearConstant : ℝ := 3 * (176 + 10240000 * gcdSeriesConstant)

theorem nearConstant_nonnegative : 0 ≤ nearConstant := by
  have := gcdSeriesConstant_nonnegative
  unfold nearConstant
  positivity

/-- Uniform finite estimate for the exact near windows, before the strict ratio
Fourier coefficients are summed. -/
theorem norm_near_le (n : ℕ) (lhs rhs : ℕ → ℂ) {T : ℝ}
    (hn : 65536 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖b22SingleMixedNearValue n lhs rhs‖ ≤ (nearConstant * T ^ 3) * finalScaleB n T := by
  calc
    _ ≤ ‖b22SingleMixedNearValue n lhs rhs - primitiveValue n lhs rhs‖ +
        ‖primitiveValue n lhs rhs‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (b22SingleMixedNearValue n lhs rhs - primitiveValue n lhs rhs)
          (primitiveValue n lhs rhs)
    _ ≤ (3 * T ^ 3) * (176 * finalScaleB n T) +
        (3 * T ^ 3) * (10240000 * gcdSeriesConstant * finalScaleB n T) :=
      (add_le_add) (norm_near_sub_primitive_le n lhs rhs hn hT hDiv hL hR)
        (norm_primitiveValue_le n lhs rhs (by omega) hT hDiv hL hR)
    _ = _ := by unfold nearConstant finalScaleB; ring

end

end B22PrimeDenseNonzeroProof.B22SingleMixedNear

end

section

-- B22PrimeDenseNonzeroProof.B22SingleMixedWeightedGrid

open Finset Filter Topology
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB3ShortStep (bigStep B2cut Hcut)
open DyadicMixedB4ArcGeometry (radius)
open DyadicMixedB4Scale (cutoffR)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private abbrev B22GridPhase (n : ℕ) := ZMod (shortRatioModulus n)

private def gridLeftPhase (n : ℕ) (k : B22GridPhase n) (a : ℕ) : ℂ :=
  ZMod.stdAddChar (k * (shortLogLabel n a : B22GridPhase n))

private def gridRightPhase (n : ℕ) (k : B22GridPhase n) (a : ℕ) : ℂ :=
  ZMod.stdAddChar (-(k * (shortLogLabel n a : B22GridPhase n)))

private theorem grid_witness (n : ℕ) (hn : 0 < n) :
    ∃ c : B22GridPhase n → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ u v : ℕ → ℕ → ℝ, b22SeparatedWeighted n u v =
        ∑ k : B22GridPhase n, c k * b22PhaseValue n u v (gridLeftPhase n k) (gridRightPhase n k) :=
  b22Separated_fourier_expansion (N := shortRatioModulus n) n n hn (B12Generic.b2cut_le n hn)
    (shortRatioModulus_properties hn).1

private def gridCoefficients (n : ℕ) : B22GridPhase n → ℂ :=
  if hn : 0 < n then Classical.choose (grid_witness n hn) else fun _ => 0

private theorem gridCoefficients_spec (n : ℕ) (hn : 0 < n) :
    (∀ k, ‖gridCoefficients n k‖ ≤ centeredCutEnvelope k) ∧
      ∀ u v : ℕ → ℕ → ℝ, b22SeparatedWeighted n u v =
        ∑ k : B22GridPhase n, gridCoefficients n k *
          b22PhaseValue n u v (gridLeftPhase n k) (gridRightPhase n k) := by
  simp only [gridCoefficients, dite_eq_left hn]
  exact Classical.choose_spec (grid_witness n hn)

def b22SingleMixedWeightedOutside (n : ℕ) : ℂ :=
  ∑ k : B22GridPhase n, gridCoefficients n k *
    b22SingleMixedOutsideValue n (gridLeftPhase n k) (gridRightPhase n k)

def b22SingleMixedWeightedNear (n : ℕ) : ℂ :=
  ∑ k : B22GridPhase n, gridCoefficients n k *
    b22SingleMixedNearValue n (gridLeftPhase n k) (gridRightPhase n k)

theorem b22SingleMixedWeighted_partition (n : ℕ) (hn : 65536 ≤ n)
    (hWidth : 4 * Hcut n * bigStep n ≤ n)
    (hCover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n) :
    b22SeparatedSingleMixedValue n =
      b22SingleMixedWeightedOutside n + b22SingleMixedWeightedNear n := by
  rw [b22SeparatedSingleMixedValue, (gridCoefficients_spec n (by omega)).2
    (fun _ => lambda) (b22VaughanMain n)]
  unfold b22SingleMixedWeightedOutside b22SingleMixedWeightedNear
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [b22SingleMixed_grid_partition n _ _ hn hWidth hCover, mul_add]

open Filter
open DyadicMixedB3ShortStep (eventually_width_bigStep eventually_cover_bigStep finalScaleB)

private theorem eventually_phase_budget (C e : ℝ) (hC : 0 ≤ C) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      C * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) ≤ e * n := by
  obtain ⟨D, hD, hDiv⟩ := B12Scales.divisor_envelope
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have lim : Tendsto (fun n : ℕ => (C * D ^ 7) * (n : ℝ) ^ (-(1 / 4096) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4096)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.mul h
  filter_upwards [eventually_ge_atTop (2 : ℕ), B12Scales.eventually_log_budget_le,
    lim.eventually_lt_const he] with n hn hLog hSmall
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let X := (n : ℝ) ^ (1/4096 : ℝ)
  let T := D * X
  have hX : 1 ≤ X := Real.one_le_rpow hnR (by norm_num)
  have hT : 1 ≤ T := hD.trans (le_mul_of_one_le_right hD0 hX)
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hPower : X ^ 15 * (n : ℝ) ^ (255/256 : ℝ) =
      (n : ℝ) ^ (-(1/4096) : ℝ) * n := by
    unfold X
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    rw [show (1 / 4096 : ℝ) * (15 : ℕ) + 255 / 256 = -(1 / 4096) + 1 by norm_num,
      Real.rpow_add hn0, Real.rpow_one]
  refine ⟨T, hT, hDiv n, ?_⟩
  calc
    _ ≤ C * T ^ 7 * X ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hLog 8) (mul_nonneg hC (pow_nonneg (zero_le_one.trans hT) _)))
          (Real.rpow_nonneg hn0.le _)
    _ = (C * D ^ 7) * (X ^ 15 * (n : ℝ) ^ (255 / 256 : ℝ)) := by dsimp [T]; ring
    _ = ((C * D ^ 7) * (n : ℝ) ^ (-(1 / 4096) : ℝ)) * n := by rw [hPower]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall.le hn0.le

private theorem norm_weighted_phases_le (n : ℕ) (hn0 : 0 < n)
    (F : (ℕ → ℂ) → (ℕ → ℂ) → ℂ) {E : ℝ} (hE0 : 0 ≤ E)
    (hPhase : ∀ lhs rhs, (∀ a, ‖lhs a‖ ≤ 1) → (∀ a, ‖rhs a‖ ≤ 1) → ‖F lhs rhs‖ ≤ E) :
    ‖∑ k : B22GridPhase n, gridCoefficients n k * F (gridLeftPhase n k) (gridRightPhase n k)‖ ≤
      ((5 + Real.log 37) * logBudget n) * E := by
  have h37 : 0 ≤ Real.log (37 : ℝ) := Real.log_nonneg (by norm_num)
  have hChar (x : B22GridPhase n) : ‖ZMod.stdAddChar x‖ ≤ 1 := by
    rw [ZMod.stdAddChar_apply]
    simp
  have hLog : 2 + Real.log 37 + 3 * Real.log n ≤ (5 + Real.log 37) * logBudget n := by
    have hLn := DyadicMixedB4TailScale.log_le_logBudget hn0 le_rfl
    nlinarith only [one_le_logBudget n, hLn,
      mul_nonneg h37 (sub_nonneg.mpr (one_le_logBudget n))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : B22GridPhase n, centeredCutEnvelope k * E := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      apply mul_le_mul ((gridCoefficients_spec n hn0).1 k) _ (norm_nonneg _) (centeredCutEnvelope_nonneg k)
      exact hPhase _ _ (fun _ => hChar _) (fun _ => hChar _)
    _ = (∑ k : B22GridPhase n, centeredCutEnvelope k) * E := (sum_mul _ _ _).symm
    _ ≤ (2 + Real.log 37 + 3 * Real.log n) * E :=
      mul_le_mul_of_nonneg_right (shortRatioEnvelope_sum_le n hn0) hE0
    _ ≤ ((5 + Real.log 37) * logBudget n) * E := mul_le_mul_of_nonneg_right hLog hE0

private theorem weighted_saving_of_bound (f : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ n (T : ℝ), 65536 ≤ n → 1 ≤ T → (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) →
      ‖f n‖ ≤ C * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ)) : Saving f := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (65536 : ℕ), eventually_phase_budget C e hC he]
    with n hn hBudget
  obtain ⟨T, hT, hDiv, hBudget⟩ := hBudget
  intro _
  exact (hBound n T hn hT hDiv).trans hBudget

private def outsideConstant : ℝ := (5 + Real.log 37) * (3 * 577)

private def weightedNearConstant : ℝ := (5 + Real.log 37) * B22SingleMixedNear.nearConstant

private theorem outsideConstant_pos : 0 < outsideConstant := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 37 by norm_num)
  unfold outsideConstant
  positivity

private theorem weightedNearConstant_nonneg : 0 ≤ weightedNearConstant := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 37 by norm_num)
  have := B22SingleMixedNear.nearConstant_nonnegative
  unfold weightedNearConstant
  positivity

private theorem norm_weightedOutside_le (n : ℕ) (T : ℝ) (hn : 65536 ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22SingleMixedWeightedOutside n‖ ≤
      outsideConstant * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  let E := (3 * T ^ 3) * (577 * finalScaleB n T)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hE : 0 ≤ E := by dsimp [E, finalScaleB]; positivity
  have hPhase (lhs rhs : ℕ → ℂ) (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
      ‖b22SingleMixedOutsideValue n lhs rhs‖ ≤ E :=
    b22SingleMixedOutside_norm_le n lhs rhs hn hT hDiv hL hR
  exact (norm_weighted_phases_le n (by omega) (b22SingleMixedOutsideValue n) hE hPhase).trans_eq
    (by dsimp [E, finalScaleB, outsideConstant]; ring)

private theorem norm_weightedNear_le (n : ℕ) (T : ℝ) (hn : 65536 ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22SingleMixedWeightedNear n‖ ≤
      weightedNearConstant * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  let E := (B22SingleMixedNear.nearConstant * T ^ 3) * finalScaleB n T
  have hC := B22SingleMixedNear.nearConstant_nonnegative
  have hE : 0 ≤ E := by dsimp [E, finalScaleB]; positivity
  have hPhase (lhs rhs : ℕ → ℂ) (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
      ‖b22SingleMixedNearValue n lhs rhs‖ ≤ E :=
    B22SingleMixedNear.norm_near_le n lhs rhs hn hT hDiv hL hR
  exact (norm_weighted_phases_le n (by omega) (b22SingleMixedNearValue n) hE hPhase).trans_eq
    (by dsimp [E, finalScaleB, weightedNearConstant]; ring)

theorem b22SingleMixedWeightedOutside_saving : Saving b22SingleMixedWeightedOutside :=
  weighted_saving_of_bound _ _ outsideConstant_pos.le norm_weightedOutside_le

/-- The strict scale Fourier cutoff costs one logarithm on the proved near-window bound. -/
theorem b22SingleMixedWeightedNear_saving : Saving b22SingleMixedWeightedNear :=
  weighted_saving_of_bound _ _ weightedNearConstant_nonneg norm_weightedNear_le

/-- A finite bound for the entire frozen mixed term, before absorbing the divisor
and logarithm factors. It is uniform in the target. -/
theorem b22SeparatedMixed_finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n (T : ℝ), 65536 ≤ n → 1 ≤ T →
      (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) →
      4 * Hcut n * bigStep n ≤ n →
      (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n →
      ‖b22SeparatedMixedValue n‖ ≤ C * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  let M := (5 + Real.log 37) * (36 * B12TwoWaves.K)
  have hLog37 := Real.log_nonneg (show (1 : ℝ) ≤ 37 by norm_num)
  have hM : 0 < M := by
    have := B12TwoWaves.Kpos
    dsimp [M]
    positivity
  have hOutside := outsideConstant_pos
  have hNear := weightedNearConstant_nonneg
  refine ⟨2 * (outsideConstant + weightedNearConstant) + M, by positivity, ?_⟩
  intro n T hn hT hDiv hWidth hCover
  let P := T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL := one_le_logBudget n
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hOutN : ‖b22SingleMixedWeightedOutside n‖ ≤ outsideConstant * P :=
    (norm_weightedOutside_le n T hn hT hDiv).trans_eq (by dsimp [P]; ring)
  have hNearN : ‖b22SingleMixedWeightedNear n‖ ≤ weightedNearConstant * P :=
    (norm_weightedNear_le n T hn hT hDiv).trans_eq (by dsimp [P]; ring)
  have hMain : ‖b22SeparatedMainMainValue n‖ ≤ M * P := calc
    _ ≤ M * T ^ 7 * logBudget n ^ 6 * (n : ℝ) ^ (127 / 128 : ℝ) :=
      b22Separated_mainMain_norm_le n hn hWidth hT hDiv
    _ ≤ M * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide))
        (mul_nonneg hM.le (pow_nonneg hT0 _)))
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by positivity) (by positivity)
    _ = _ := by dsimp [P]; ring
  rw [b22Separated_mixed_eq_single_and_mainMain, b22SingleMixedWeighted_partition n hn hWidth hCover]
  calc
    _ ≤ ‖(2 : ℂ) * (b22SingleMixedWeightedOutside n + b22SingleMixedWeightedNear n)‖ +
        ‖b22SeparatedMainMainValue n‖ := norm_sub_le _ _
    _ ≤ 2 * (outsideConstant * P + weightedNearConstant * P) + M * P := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hOutN hNearN)) (by norm_num)) hMain
    _ = _ := by dsimp [P]; ring

private theorem saving_add_eventual_eq {f g h : ℕ → ℂ} (hf : Saving f) (hg : Saving g)
    (heq : ∀ᶠ n : ℕ in atTop, f n + g n = h n) : Saving h := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_atTop.mpr (hf (e / 2) (half_pos he)),
    eventually_atTop.mpr (hg (e / 2) (half_pos he)), heq] with n hF hG hEq
  intro hEven
  rw [← hEq]
  linarith only [norm_add_le (f n) (g n), hF hEven, hG hEven]

/-- The single-main saving is equivalent to saving the near-window term with
the original strict scale comparison restored, including its complex signs. -/
theorem b22SingleMixed_iff_weightedNear :
    Saving b22SeparatedSingleMixedValue ↔ Saving b22SingleMixedWeightedNear := by
  have heq : ∀ᶠ n : ℕ in atTop, b22SeparatedSingleMixedValue n =
      b22SingleMixedWeightedOutside n + b22SingleMixedWeightedNear n := by
    filter_upwards [eventually_ge_atTop (65536 : ℕ), eventually_width_bigStep,
      eventually_cover_bigStep] with n hn hWidth hCover
    exact b22SingleMixedWeighted_partition n hn hWidth hCover
  constructor
  · intro h
    have hNeg : Saving (fun n => -b22SingleMixedWeightedOutside n) := by
      intro e he
      obtain ⟨N, hN⟩ := b22SingleMixedWeightedOutside_saving e he
      exact ⟨N, fun n hn hEven => by simpa only [norm_neg] using hN n hn hEven⟩
    apply saving_add_eventual_eq h hNeg
    filter_upwards [heq] with n hn
    change b22SeparatedSingleMixedValue n - b22SingleMixedWeightedOutside n = b22SingleMixedWeightedNear n
    rw [hn, add_sub_cancel_left]
  · intro h
    exact saving_add_eventual_eq b22SingleMixedWeightedOutside_saving h
      (heq.mono (fun _ hEq => hEq.symm))

theorem b22Separated_recovery_of_weightedNear (hNear : Saving b22SingleMixedWeightedNear)
    (hBilateral : B22SeparatedBilateral) : B22Separated :=
  b22Separated_recovery_of_single (b22SingleMixed_iff_weightedNear.mpr hNear) hBilateral

/-- The frozen Vaughan mixed estimate holds unconditionally. -/
theorem b22SeparatedMixed_saving : B22SeparatedMixed :=
  b22Separated_mixed_iff_single.mpr (b22SingleMixed_iff_weightedNear.mpr b22SingleMixedWeightedNear_saving)

/-- The original separated B22 estimate is now equivalent to its frozen bilateral remainder. -/
theorem b22Separated_iff_bilateral : B22Separated ↔ B22SeparatedBilateral := by
  constructor
  · intro h
    have hNeg : Saving (fun n => -b22SeparatedMixedValue n) := by
      intro e he
      obtain ⟨N, hN⟩ := b22SeparatedMixed_saving e he
      exact ⟨N, fun n hn hEven => by simpa only [norm_neg] using hN n hn hEven⟩
    change Saving (deepPart .second .second fun n r t => ¬ balancedShorts n r t) at h
    apply saving_add_eventual_eq h hNeg
    refine Filter.Eventually.of_forall fun n => ?_
    have hPartition := b22Separated_vaughan_partition n
    rw [← hPartition]
    ring
  · exact b22Separated_recovery b22SeparatedMixed_saving

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MixedPower

open Filter Topology

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB3ShortStep (eventually_width_bigStep eventually_cover_bigStep)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- A uniform divisor envelope with any fixed positive exponent. -/
theorem divisor_envelope_of_pos {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n m : ℕ, 1 ≤ n → m ≤ n →
      (m.divisors.card : ℝ) ≤ D * (n : ℝ) ^ p := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 : ℝ) (1 / p))
  have hk1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hkR : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have hkN : 0 < k := by exact_mod_cast hkR
  have hInv : (1 : ℝ) / k ≤ p := by
    apply (div_le_iff₀ hkR).2
    simpa only [mul_comm p] using (div_le_iff₀ hp).1 ((le_max_right _ _).trans hk)
  obtain ⟨D, hD, hPower⟩ := DyadicMixedB4DivisorGrowth.divisorPower k hkN
  have hD0 := zero_le_one.trans hD
  have hRoot : (0 : ℝ) ≤ 1 / k := by positivity
  refine ⟨D ^ (1 / (k : ℝ)), Real.one_le_rpow hD hRoot, ?_⟩
  intro n m hn hm
  by_cases hm0 : m = 0
  · subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h := (hPower m (Nat.pos_of_ne_zero hm0)).trans (mul_le_mul_of_nonneg_left hmR hD0)
  have hPowered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) h hRoot
  have hProduct : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card), hProduct,
    Real.rpow_one, Real.mul_rpow hD0 (Nat.cast_nonneg n)] at hPowered
  exact hPowered.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hInv) (by positivity))

/-- The common logarithm budget is eventually below any positive power. -/
theorem eventually_logBudget_le_power {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, logBudget n ≤ (n : ℝ) ^ p := by
  have hBound := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) hp).bound (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hBound] with n hn hSmall
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hLogTwo := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hnR
  have hUpper : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [hnR])
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hLogSquare := Real.log_le_log (show (0 : ℝ) < (n : ℝ) + 2 by positivity) hUpper
  rw [Real.log_pow] at hLogSquare
  norm_num at hLogSquare
  have hBudget : logBudget n ≤ 4 * Real.log (n : ℝ) := by
    unfold logBudget
    linarith only [hLogSquare, hLogTwo, Real.log_two_gt_d9]
  have hSmall' : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ p := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] using hSmall
  exact hBudget.trans (by linarith only [hSmall'])

/-- The entire frozen Vaughan mixed term has a pointwise bound with exponent
arbitrarily close to the exponent of the unsummed finite estimate. -/
theorem b22SeparatedMixed_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22SeparatedMixedValue n‖ ≤ C * (n : ℝ) ^ (255 / 256 + ε) := by
  let p := ε / 15
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨D, hD, hDiv⟩ := divisor_envelope_of_pos hp
  obtain ⟨C, hC, hFinite⟩ := b22SeparatedMixed_finite_bound
  have hD0 := zero_le_one.trans hD
  refine ⟨C * D ^ 7, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (65536 : ℕ), eventually_width_bigStep,
    eventually_cover_bigStep, eventually_logBudget_le_power hp] with n hn hWidth hCover hLog
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let V := (n : ℝ) ^ p
  let T := D * V
  have hV : 1 ≤ V := Real.one_le_rpow hnR hp.le
  have hT : 1 ≤ T := hD.trans (le_mul_of_one_le_right hD0 hV)
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hPower : V ^ 15 * (n : ℝ) ^ (255 / 256 : ℝ) = (n : ℝ) ^ (255 / 256 + ε) := by
    dsimp only [V]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    dsimp [p]
    ring
  calc
    _ ≤ C * T ^ 7 * logBudget n ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) :=
      hFinite n T hn hT (fun m hm => hDiv n m (by omega) hm) hWidth hCover
    _ ≤ C * T ^ 7 * V ^ 8 * (n : ℝ) ^ (255 / 256 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hLog 8) (by positivity)) (Real.rpow_nonneg hn0.le _)
    _ = (C * D ^ 7) * (V ^ 15 * (n : ℝ) ^ (255 / 256 : ℝ)) := by dsimp [T]; ring
    _ = _ := by rw [hPower]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PhysicalTrimming

open Finset Filter Topology MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

theorem b22EdgeTwo_pos {n : ℕ} (hn : 1 ≤ n) : 0 < edgeTwo n :=
  Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

theorem b22RatioCost_le_logBudget {n : ℕ} (hn : 1 ≤ n) :
    2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ) ≤ 41 * logBudget n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hQ : (0 : ℝ) < edgeTwo n := by exact_mod_cast b22EdgeTwo_pos hn
  have hQL : Real.log (edgeTwo n : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hQ (by exact_mod_cast b22EdgeTwo_le_self hn)
  have hNL := Real.log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
  have hL := one_le_logBudget n
  have hDef : logBudget n = 1 + Real.log ((n : ℝ) + 2) := rfl
  have h37 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 37 by norm_num)
  linarith only [hDef, hL, h37, hQL, hNL]

/-- Each marked weight only needs the divisor count of its own long variable. -/
theorem norm_b22VaughanMarkedRest_le_divisorCard {n r a k : ℕ} (hk : k ≤ n) :
    ‖b22VaughanMarkedRest n r a k‖ ≤ (k.divisors.card : ℝ) * logBudget n := by
  have hL0 := zero_le_one.trans (one_le_logBudget n)
  by_cases hR : r ∈ k.divisors
  · obtain ⟨hD, hk0⟩ := Nat.mem_divisors.mp hR
    have hkPos := Nat.pos_of_ne_zero hk0
    have hr := Nat.pos_of_dvd_of_pos hD hkPos
    have hrn := (Nat.le_of_dvd hkPos hD).trans hk
    have hLog : Real.log (r : ℝ) ≤ logBudget n := by
      have h := Real.log_le_log (show (0 : ℝ) < r by exact_mod_cast hr)
        (show (r : ℝ) ≤ (n : ℝ) + 2 by exact_mod_cast (show r ≤ n + 2 by omega))
      unfold logBudget
      linarith only [h]
    have hQuot : k / r ∣ k := ⟨r, (Nat.div_mul_cancel hD).symm⟩
    have hCard : ((k / r).divisors.card : ℝ) ≤ k.divisors.card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hk0 hQuot)
    have hMu := (norm_b22VaughanMuFactor_le (b22SecondaryCutoff n a) (k / r)).trans hCard
    rw [b22VaughanMarkedRest, ite_eq_left hR, norm_mul, mul_comm (k.divisors.card : ℝ)]
    exact mul_le_mul ((norm_b22VaughanLambdaFactor_le_log _ _).trans hLog) hMu (norm_nonneg _) hL0
  · simp only [b22VaughanMarkedRest, ite_eq_right hR, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hL0

theorem norm_b22VaughanMarkedRest_le {n r a k : ℕ} {T : ℝ} (hk : k ≤ n)
    (_hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22VaughanMarkedRest n r a k‖ ≤ T * logBudget n :=
  (norm_b22VaughanMarkedRest_le_divisorCard hk).trans
    (mul_le_mul_of_nonneg_right (hDiv k hk) (zero_le_one.trans (one_le_logBudget n)))

theorem norm_b22VaughanRest_le {n a k : ℕ} {T : ℝ} (hk : k ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22VaughanRest n a k‖ ≤ T ^ 2 * logBudget n := by
  rw [b22VaughanRest_eq_sum_divisor_marks]
  calc
    _ ≤ ∑ r ∈ k.divisors, ‖b22VaughanMarkedRest n r a k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ k.divisors, T * logBudget n :=
      sum_le_sum fun _ _ => norm_b22VaughanMarkedRest_le hk hT hDiv
    _ = (k.divisors.card : ℝ) * (T * logBudget n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T * (T * logBudget n) := mul_le_mul_of_nonneg_right (hDiv k hk)
      (mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans (one_le_logBudget n)))
    _ = _ := by ring

theorem b22RestrictPhysical_support {n : ℕ} {P : ℕ → Prop} {u : ℕ → ℕ → ℝ}
    {a : Atom} (ha : a ∈ atoms n .second)
    (h : b22RestrictPhysical P u a.short a.long ≠ 0) : P a.physical := by
  rw [b22Atom_physical_eq_mul ha]
  by_contra hp
  exact h (by simp [b22RestrictPhysical, hp])

theorem norm_b22RestrictPhysical_le {P : ℕ → Prop} {u : ℕ → ℕ → ℝ} {C : ℝ}
    {a k : ℕ} (hC : 0 ≤ C) (h : ‖u a k‖ ≤ C) : ‖b22RestrictPhysical P u a k‖ ≤ C := by
  by_cases hp : P (a * k)
  · simpa [b22RestrictPhysical, hp] using h
  · simpa [b22RestrictPhysical, hp] using hC

theorem b22AtomPhase_quotientCoefficient_bound {n r m : ℕ} {T : ℝ} {u : ℕ → ℕ → ℝ} {z : ℕ → ℂ}
    (hr : 0 < r) (hm : m ≤ n / r) (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    ‖b22PhysicalQuotientCoefficient n r (b22AtomPhaseWeight u z) m‖ ≤ T ^ 4 * logBudget n := by
  have hM : r * m ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hr).mp hm
  have hC : 0 ≤ T ^ 2 * logBudget n := mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  have h := norm_b22PhysicalQuotientCoefficient_le (n := n) (w := b22AtomPhaseWeight u z)
    (hDiv (r * m) hM) hC (fun a ha => norm_b22AtomPhaseWeight_le ha hC hu hz)
  convert h using 1
  ring

theorem b22AtomPhase_energy_le_support_card {n : ℕ} {T : ℝ} {u : ℕ → ℕ → ℝ} {z : ℕ → ℂ}
    (S : Finset ℕ) (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hz : ∀ a, ‖z a‖ ≤ 1) (hSupp : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → a.physical ∈ S) :
    (∫ x in 0..1, ‖atomFourierSeries (atoms n .second) (b22AtomPhaseWeight u z) x‖ ^ 2) ≤
      (S.card : ℝ) * (T ^ 4 * logBudget n) ^ 2 := by
  refine b22AtomSeries_energy_le S (fun a ha hw => hSupp a ha ?_) (fun m hm => ?_)
  · intro hZ
    exact hw (by simp [b22AtomPhaseWeight, Atom.weight, hZ])
  · exact b22AtomPhase_quotientCoefficient_bound Nat.one_pos (by simpa using hm) hDiv hu hz

theorem b22SeparatedWeighted_le_support_cards {n : ℕ} {T : ℝ} {u v : ℕ → ℕ → ℝ}
    (S U : Finset ℕ) (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hSuppU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → a.physical ∈ S)
    (hSuppV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → a.physical ∈ U) :
    ‖b22SeparatedWeighted n u v‖ ≤
      41 * logBudget n * (√((S.card : ℝ) * (U.card : ℝ)) * (T ^ 4 * logBudget n) ^ 2) := by
  let C := T ^ 4 * logBudget n
  let E := √((S.card : ℝ) * (U.card : ℝ)) * C ^ 2
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (zero_le_one.trans hT) _)
    (zero_le_one.trans (one_le_logBudget n))
  refine (b22Separated_norm_le_of_phaseBound n (edgeTwo n) (b22EdgeTwo_pos hn) le_rfl u v hE ?_).trans
    (mul_le_mul_of_nonneg_right (b22RatioCost_le_logBudget hn) hE)
  intro lhs rhs hL hR
  have hLeft := b22AtomPhase_energy_le_support_card S hDiv hu hL hSuppU
  have hRight := b22AtomPhase_energy_le_support_card U hDiv hv hR hSuppV
  calc
    _ ≤ √((S.card : ℝ) * C ^ 2) * √((U.card : ℝ) * C ^ 2) :=
      (b22PhaseValue_norm_le_sqrt_energy n u v lhs rhs).trans (mul_le_mul
        (Real.sqrt_le_sqrt hLeft) (Real.sqrt_le_sqrt hRight) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = E := by
      dsimp only [E]
      rw [Real.sqrt_mul (Nat.cast_nonneg S.card), Real.sqrt_mul (Nat.cast_nonneg U.card),
        Real.sqrt_mul (Nat.cast_nonneg S.card), Real.sqrt_sq hC]
      ring

private theorem b22BadPhysical_card_sqrt_le {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : (n.divisors.card : ℝ) ≤ T) :
    √(((b22BadPhysicalSet n).card : ℝ) * (n : ℝ)) ≤ 2 * T * (n : ℝ) ^ (95 / 96 : ℝ) := by
  let Y := b22PhysicalCutoff n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hY : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast b22PhysicalCutoff_pos hn
  have hFrac : (Y : ℝ)⁻¹ ≤ 2 * (n : ℝ) ^ (-(1 / 48) : ℝ) := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hY).2 (b22PhysicalCutoff_rpow_le_two_mul hn)
  have hT2 : T + 1 ≤ 2 * T ^ 2 := by
    nlinarith only [hT, sq_nonneg (T - 1)]
  have hN : ((b22BadPhysicalSet n).card : ℝ) ≤ 4 * T ^ 2 * (n : ℝ) ^ (47 / 48 : ℝ) := by
    refine (b22BadPhysicalSet_card_le hn).trans ?_
    change (n : ℝ) * ((n.divisors.card : ℝ) + 1) / (Y : ℝ) ≤ _
    rw [div_eq_mul_inv]
    calc
      _ ≤ (n : ℝ) * (2 * T ^ 2) * (2 * (n : ℝ) ^ (-(1 / 48) : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ((add_le_add hDiv (le_refl (1 : ℝ))).trans hT2) hn0.le)
          hFrac (inv_nonneg.mpr hY.le)
        positivity
      _ = 4 * T ^ 2 * ((n : ℝ) ^ (-(1 / 48) : ℝ) * n) := by ring
      _ = _ := by rw [← Real.rpow_add_one hn0.ne']; congr 2; norm_num
  have hExponent : ((n : ℝ) ^ (95 / 96 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (47 / 48 + 1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    norm_num
  have hSquare : (4 * T ^ 2 * (n : ℝ) ^ (47 / 48 : ℝ)) * (n : ℝ) =
      (2 * T * (n : ℝ) ^ (95 / 96 : ℝ)) ^ 2 := by
    rw [show (2 * T * (n : ℝ) ^ (95 / 96 : ℝ)) ^ 2 =
      4 * T ^ 2 * (((n : ℝ) ^ (95 / 96 : ℝ)) ^ 2) by ring, hExponent, mul_assoc, ← Real.rpow_add_one hn0.ne']
  exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hN hn0.le).trans_eq hSquare)).trans_eq
    (Real.sqrt_sq (by positivity))

def b22BadVaughanRest (n : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (fun m => ¬b22GoodPhysical n m) (b22VaughanRest n)

/-- The removed signed terms, with one side restricted to the bad support. -/
def b22PhysicalError (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22BadVaughanRest n) (b22VaughanRest n) +
    b22SeparatedWeighted n (b22GoodVaughanRest n) (b22BadVaughanRest n)

def b22BilateralGoodPhysicalValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22GoodVaughanRest n) (b22GoodVaughanRest n)

theorem b22Bilateral_physical_partition (n : ℕ) :
    b22BilateralGoodPhysicalValue n + b22PhysicalError n = b22SeparatedBilateralValue n := by
  unfold b22BilateralGoodPhysicalValue b22PhysicalError b22SeparatedBilateralValue b22SeparatedWeighted
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases hA : b22GoodPhysical n a.physical <;> by_cases hB : b22GoodPhysical n b.physical <;>
    by_cases hS : balancedShorts n a b <;>
    simp [hA, hB, hS, b22GoodVaughanRest, b22BadVaughanRest, b22RestrictPhysical, Atom.weight,
      ← b22Atom_physical_eq_mul ha, ← b22Atom_physical_eq_mul hb]

private theorem b22PhysicalError_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T) :
    ‖b22PhysicalError n‖ ≤ 164 * T ^ 9 * logBudget n ^ 3 * (n : ℝ) ^ (95 / 96 : ℝ) := by
  let A := b22BadPhysicalSet n
  let U := Icc 1 n
  let C := T ^ 4 * logBudget n
  have hC : 0 ≤ T ^ 2 * logBudget n := mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  have hW (a : Atom) (ha : a ∈ atoms n .second) :
      ‖b22VaughanRest n a.short a.long‖ ≤ T ^ 2 * logBudget n :=
    norm_b22VaughanRest_le (b22Atom_long_le ha) hT hDiv
  have hBad (a : Atom) (ha : a ∈ atoms n .second) : b22BadVaughanRest n a.short a.long ≠ 0 →
      a.physical ∈ A := fun h => mem_filter.mpr ⟨b22Atom_physical_mem_Icc ha, b22RestrictPhysical_support ha h⟩
  have hAll (a : Atom) (ha : a ∈ atoms n .second) : a.physical ∈ U := b22Atom_physical_mem_Icc ha
  have hNeg := b22SeparatedWeighted_le_support_cards A U hn hT hDiv
    (fun a ha => norm_b22RestrictPhysical_le hC (hW a ha)) hW hBad (fun a ha _ => hAll a ha)
  have hPos := b22SeparatedWeighted_le_support_cards (u := b22GoodVaughanRest n) U A hn hT hDiv
    (fun a ha => norm_b22RestrictPhysical_le hC (hW a ha))
    (fun a ha => norm_b22RestrictPhysical_le hC (hW a ha)) (fun a ha _ => hAll a ha) hBad
  have hCard : (U.card : ℝ) = n := by simp [U, Nat.card_Icc]
  rw [hCard] at hNeg hPos
  rw [mul_comm (n : ℝ) (A.card : ℝ)] at hPos
  have hHalf : 41 * logBudget n * (√((A.card : ℝ) * n) * C ^ 2) ≤
      41 * logBudget n * ((2 * T * (n : ℝ) ^ (95 / 96 : ℝ)) * C ^ 2) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (b22BadPhysical_card_sqrt_le hn hT (hDiv n le_rfl)) (sq_nonneg _))
      (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_logBudget n)))
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * (41 * logBudget n * ((2 * T * (n : ℝ) ^ (95 / 96 : ℝ)) * C ^ 2)) := by
      rw [two_mul]
      exact add_le_add (hNeg.trans hHalf) (hPos.trans hHalf)
    _ = _ := by dsimp only [C]; ring


/-- Fixed powers of a divisor envelope and of the logarithm cost at most
an arbitrarily small additional target exponent. -/
theorem b22_pointwise_power_of_divisor_log_bound {f : ℕ → ℂ} {A α : ℝ} {j k : ℕ}
    (hA : 0 < A) (hJK : 0 < j + k)
    (hFinite : ∀ᶠ n : ℕ in atTop, 1 ≤ n → ∀ T : ℝ, 1 ≤ T →
      (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) →
      ‖f n‖ ≤ A * T ^ j * logBudget n ^ k * (n : ℝ) ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ C * (n : ℝ) ^ (α + ε) := by
  let p := ε / ((j + k : ℕ) : ℝ)
  have hCount : (0 : ℝ) < ((j + k : ℕ) : ℝ) := by exact_mod_cast hJK
  have hp : 0 < p := div_pos hε hCount
  obtain ⟨D, hD, hDiv⟩ := divisor_envelope_of_pos hp
  have hD0 := zero_le_one.trans hD
  refine ⟨A * D ^ j, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hFinite, eventually_logBudget_le_power hp] with n hn hF hL
  let X := (n : ℝ) ^ p
  let T := D * X
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hT : 1 ≤ T := hD.trans (le_mul_of_one_le_right hD0 (Real.one_le_rpow hnR hp.le))
  have hL0 := zero_le_one.trans (one_le_logBudget n)
  have hPow : X ^ (j + k) * (n : ℝ) ^ α = (n : ℝ) ^ (α + ε) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    rw [show p * ((j + k : ℕ) : ℝ) = ε from div_mul_cancel₀ _ hCount.ne', add_comm]
  calc
    _ ≤ A * T ^ j * logBudget n ^ k * (n : ℝ) ^ α :=
      hF hn T hT (fun m hm => hDiv n m hn hm)
    _ ≤ A * T ^ j * X ^ k * (n : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL _)
        (by positivity)) (Real.rpow_nonneg hn0.le _)
    _ = (A * D ^ j) * (X ^ (j + k) * (n : ℝ) ^ α) := by dsimp only [T]; rw [pow_add, mul_pow]; ring
    _ = _ := by rw [hPow]

theorem b22_saving_of_pointwise_power {f : ℕ → ℂ} {α : ℝ} (hα : α < 1)
    (hPower : ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ C * (n : ℝ) ^ (α + ε)) :
    Saving f := by
  let p := (1 - α) / 2
  have hp : 0 < p := half_pos (sub_pos.mpr hα)
  obtain ⟨C, _, hB⟩ := hPower p hp
  have hLim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.mul h
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ), hB, hLim.eventually_lt_const he] with n hn hN hSmall
  intro _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hPow : (n : ℝ) ^ (α + p) = (n : ℝ) ^ (-p) * n := by
    rw [← Real.rpow_add_one hn0.ne']
    congr 1
    dsimp [p]
    ring
  calc
    _ ≤ C * (n : ℝ) ^ (α + p) := hN
    _ = (C * (n : ℝ) ^ (-p)) * n := by rw [hPow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall.le hn0.le

/-- Discarding a large target gcd or a large square costs a strict pointwise
power of the target, with both original coefficients retained. -/
theorem b22PhysicalError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22PhysicalError n‖ ≤ C * (n : ℝ) ^ (95 / 96 + ε) :=
  b22_pointwise_power_of_divisor_log_bound (j := 9) (k := 3) (by norm_num) (by decide)
    (Eventually.of_forall (fun _ hn _ hT hDiv => b22PhysicalError_finite_bound hn hT hDiv)) hε

theorem b22PhysicalError_saving : Saving b22PhysicalError :=
  b22_saving_of_pointwise_power (by norm_num : (95 / 96 : ℝ) < 1) (fun _ => b22PhysicalError_power_bound)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonPrimeMarks

open Finset Filter Topology
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22CommonPrimeMarkedValue (n : ℕ) : ℂ :=
  ∑ r ∈ (Icc 1 n).filter (fun r => r.Prime ∧ ¬r ∣ n),
    b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r)

private theorem b22_shared_mark_zero_of_small {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ cutoff n) :
    b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r) = 0 := by
  unfold b22SeparatedWeighted
  refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
  have hShort : 0 < a.short := by
    have h := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
    exact (Nat.zero_le _).trans_lt h
  have hD := b22SecondaryCutoff_ge_cutoff hn hShort (b22Atom_short_le_edgeTwo ha)
  have hW : b22VaughanMarkedRest n r a.short a.long = 0 :=
    b22VaughanMarkedRest_eq_zero_of_cutoff (hr.trans hD)
  simp [Atom.weight, hW]

theorem log2_nat_le_two_log {m : ℕ} (hm : 0 < m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have hReal : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast h
  have hLog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 m) hReal
  rw [Real.log_pow] at hLog
  have hHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hScaled := mul_le_mul_of_nonneg_left hHalf
    (Nat.cast_nonneg (Nat.log 2 m) : (0 : ℝ) ≤ Nat.log 2 m)
  linarith only [hScaled, hLog]

/-- For marks above the frozen cutoff, the arc cost saves a fixed power. -/
theorem b22_primeLiftCost_le {n r : ℕ} (hn : 1 ≤ n) (hr : cutoff n < r) :
    primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) ≤
      16388 * logBudget n ^ 2 * (n : ℝ) ^ (-(1 / 16) : ℝ) := by
  let Q := edgeTwo n
  let L := logBudget n
  let P := (n : ℝ) ^ (-(1 / 16) : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hr0 : 0 < r := (Nat.zero_le _).trans_lt hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hQ0 : 0 < Q := Nat.le_floor (Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hQn : Q ≤ n := b22EdgeTwo_le_self hn
  have hQR : (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hLogQ : Real.log (Q : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast (show Q ≤ n + 2 by omega))
  have hLog2Q : (Nat.log 2 Q : ℝ) + 1 ≤ 2 * L := by
    have h := log2_nat_le_two_log hQ0
    dsimp only [L, logBudget]
    linarith only [h, hLogQ]
  have hLog2n : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * L := by
    have h := log2_nat_le_two_log (show 0 < n + 2 by omega)
    push_cast at h
    dsimp only [L, logBudget]
    linarith only [h]
  have hPL : 0 ≤ P := by dsimp [P]; positivity
  have hQsq : (Q : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQR 2
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hQDiv : (Q : ℝ) ^ 2 / (n : ℝ) ≤ P := by
    apply (div_le_iff₀ hn0).2
    have hMult : P * (n : ℝ) = (n : ℝ) ^ (15 / 16 : ℝ) := by
      dsimp only [P]
      rw [← Real.rpow_add_one hn0.ne']
      congr 1
      norm_num
    rw [hMult]
    exact hQsq.trans (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hrLarge : (n : ℝ) ^ (1 / 16 : ℝ) < (r : ℝ) := (Nat.floor_lt (by positivity)).mp hr
  have hrInv : (r : ℝ)⁻¹ ≤ P := by
    dsimp only [P]
    rw [Real.rpow_neg hn0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hrLarge.le
  have hArcTerm : 16 * b22NormalizedArcWidth n * (Q : ℝ) ≤ 16384 * L ^ 2 * P := calc
    _ = 4096 * ((Q : ℝ) ^ 2 / n) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
      unfold b22NormalizedArcWidth height Q
      push_cast
      ring
    _ ≤ 4096 * P * (2 * L) ^ 2 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hQDiv (by norm_num))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hLog2n 2) (by positivity) (by positivity)
    _ = _ := by ring
  have hLsq : L ≤ L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hL1 hL0
    nlinarith only [h]
  have hShortTerm : 2 * ((Nat.log 2 Q : ℝ) + 1) / (r : ℝ) ≤ 4 * L ^ 2 * P := calc
    _ = (2 * ((Nat.log 2 Q : ℝ) + 1)) * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (4 * L ^ 2) * P := by
      refine mul_le_mul ?_ hrInv (inv_nonneg.mpr hrR.le) (by positivity)
      linarith only [hLog2Q, hLsq]
  change 16 * b22NormalizedArcWidth n * (Q : ℝ) +
      2 * ((Nat.log 2 Q : ℝ) + 1) / (r : ℝ) ≤ _
  linarith only [hArcTerm, hShortTerm]

theorem harmonic_bound_logBudget (n : ℕ) (hn : 1 ≤ n) :
    (∑ r ∈ Icc 1 n, (r : ℝ)⁻¹) ≤ logBudget n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hH : (∑ r ∈ Icc 1 n, (r : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log n
  have hLog := Real.log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
  exact hH.trans (by unfold logBudget; linarith only [hLog])

private def commonPrimeConstant : ℝ := 2 * 41 * 16388

private theorem b22_commonPrime_marked_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22CommonPrimeMarkedValue n‖ ≤
      commonPrimeConstant * T ^ 6 * logBudget n ^ 6 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  let I := (Icc 1 n).filter fun r => r.Prime ∧ ¬r ∣ n
  let L := logBudget n
  let P := (n : ℝ) ^ (-(1 / 16) : ℝ)
  let B := commonPrimeConstant * T ^ 6 * L ^ 5 * P * (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hQ : 0 < edgeTwo n := Nat.le_floor (Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hQPos : (0 : ℝ) < edgeTwo n := by exact_mod_cast hQ
  have hQL : Real.log (edgeTwo n : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hQPos (by exact_mod_cast b22EdgeTwo_le_self hn)
  have hNL := Real.log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
  have hT0 := zero_le_one.trans hT
  have hLogPos := Real.log_natCast_nonneg n
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B, commonPrimeConstant]; positivity
  have h37 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 37 by norm_num)
  have hRatio : 2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ) ≤ 41 * L := by
    have hDef : L = 1 + Real.log ((n : ℝ) + 2) := rfl
    linarith only [hDef, hL1, h37, hQL, hNL]
  have hLongLog : 1 + Real.log (n : ℝ) ≤ L := by
    dsimp only [L, logBudget]
    linarith only [hNL]
  have hEach (r : ℕ) (hr : r ∈ I) :
      ‖b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r)‖ ≤ B * (r : ℝ)⁻¹ := by
    obtain ⟨hrRng, hrPrime, hrNot⟩ := mem_filter.mp hr
    have hrn := (mem_Icc.mp hrRng).2
    by_cases hrSmall : r ≤ cutoff n
    · rw [b22_shared_mark_zero_of_small hn hrSmall, norm_zero]
      exact mul_nonneg hB (inv_nonneg.mpr (Nat.cast_nonneg r))
    · have hC := b22_primeLiftCost_le hn (lt_of_not_ge hrSmall)
      have hC0 : 0 ≤ primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) :=
        primeArcLiftCost_nonneg _ _ (by unfold b22NormalizedArcWidth; positivity)
      have h0 : 0 ≤ (2 * (n : ℝ) / r) := by positivity
      have hWeight : (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2 ≤ (T ^ 3 * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLongLog (by positivity)) 2
      calc
        _ ≤ (2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ)) *
            (primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) *
                ((2 * (n : ℝ) / r) * (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2)) :=
          b22_sharedPrime_mark_norm_le hrPrime hrNot hrn hT hDiv hQ hDisjoint
        _ ≤ (41 * L) * ((16388 * L ^ 2 * P) * ((2 * (n : ℝ) / r) * (T ^ 3 * L) ^ 2)) := by
          apply mul_le_mul hRatio _ (by positivity) (by positivity)
          exact mul_le_mul hC (mul_le_mul_of_nonneg_left hWeight h0) (by positivity) (by positivity)
        _ = _ := by dsimp only [B, commonPrimeConstant]; ring
  have hSumInv : (∑ r ∈ I, (r : ℝ)⁻¹) ≤ L := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => ?_)).trans
      (harmonic_bound_logBudget n hn)
    positivity
  have hPow : P * (n : ℝ) = (n : ℝ) ^ (15 / 16 : ℝ) := by
    dsimp only [P]
    rw [← Real.rpow_add_one hn0.ne']
    congr 1
    norm_num
  calc
    _ ≤ ∑ r ∈ I, ‖b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ I, B * (r : ℝ)⁻¹ := sum_le_sum hEach
    _ = B * ∑ r ∈ I, (r : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ B * L := mul_le_mul_of_nonneg_left hSumInv hB
    _ = _ := by dsimp only [B, L]; rw [← hPow]; ring

/-- Quantitative pointwise saving for all prime marks shared by the two original
Vaughan remainders that are coprime to the target. -/
theorem b22CommonPrimeMarked_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22CommonPrimeMarkedValue n‖ ≤ C * (n : ℝ) ^ (15 / 16 + ε) := by
  let p := ε / 12
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨D, hD, hDiv⟩ := divisor_envelope_of_pos hp
  have hC : 0 < commonPrimeConstant := by unfold commonPrimeConstant; norm_num
  refine ⟨commonPrimeConstant * D ^ 6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22WideArc_cover_disjoint,
    eventually_logBudget_le_power hp] with n hn hSmall hL
  let X := (n : ℝ) ^ p
  let T := D * X
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hX : 1 ≤ X := Real.one_le_rpow hnR hp.le
  have hT : 1 ≤ T := hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) hX)
  have hL0 := zero_le_one.trans (one_le_logBudget n)
  have hExp : X ^ 12 * (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (15 / 16 + ε) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    dsimp [p]
    ring
  calc
    _ ≤ commonPrimeConstant * T ^ 6 * logBudget n ^ 6 * (n : ℝ) ^ (15 / 16 : ℝ) :=
      b22_commonPrime_marked_finite_bound hn hT (fun k hk => hDiv n k hn hk) hSmall
    _ ≤ commonPrimeConstant * T ^ 6 * X ^ 6 * (n : ℝ) ^ (15 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hL _) (by positivity)) (Real.rpow_nonneg hn0.le _)
    _ = (commonPrimeConstant * D ^ 6) * (X ^ 12 * (n : ℝ) ^ (15 / 16 : ℝ)) := by dsimp [T]; ring
    _ = _ := by rw [hExp]


theorem b22CommonPrimeMarked_saving : Saving b22CommonPrimeMarkedValue := by
  obtain ⟨C, hC, hB⟩ := b22CommonPrimeMarked_power_bound (show (0 : ℝ) < 1 / 32 by norm_num)
  have hLim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 / 32) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.mul h
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ), hB, hLim.eventually_lt_const he] with n hn hN hSmall
  intro _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hPow : (n : ℝ) ^ (15 / 16 + 1 / 32 : ℝ) = (n : ℝ) ^ (-(1 / 32) : ℝ) * n := by
    rw [← Real.rpow_add_one hn0.ne']
    congr 1
    norm_num
  calc
    _ ≤ C * (n : ℝ) ^ (15 / 16 + 1 / 32 : ℝ) := hN
    _ = (C * (n : ℝ) ^ (-(1 / 32) : ℝ)) * (n : ℝ) := by rw [hPow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall.le hn0.le

/-- The signed remainder after deleting matching prime marks coprime to the target. -/
def b22BilateralAfterCommonPrimeValue (n : ℕ) : ℂ :=
  b22SeparatedBilateralValue n - b22CommonPrimeMarkedValue n

private def markedPair (n r s : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n s)

private theorem b22CommonPrimeMarked_eq_diagonal (n : ℕ) :
    b22CommonPrimeMarkedValue n = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n,
      if s = r ∧ r.Prime ∧ ¬ r ∣ n then markedPair n r s else 0 := by
  unfold b22CommonPrimeMarkedValue
  rw [sum_filter]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : r.Prime ∧ ¬ r ∣ n
  · have hTest (s : ℕ) : (s = r ∧ r.Prime ∧ ¬ r ∣ n) ↔ s = r := and_iff_left h
    simp only [ite_eq_left h, hTest]
    rw [sum_eq_single_of_mem r hr]
    · simp [markedPair]
    · intro s _ hs
      exact ite_eq_right hs
  · simp [h]

/-- The new remainder keeps exactly the other terms of the frozen marked sum. -/
theorem b22BilateralAfterCommonPrime_eq_mark_pairs (n : ℕ) :
    b22BilateralAfterCommonPrimeValue n = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n,
      if s = r ∧ r.Prime ∧ ¬ r ∣ n then 0 else
        b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n s) := by
  unfold b22BilateralAfterCommonPrimeValue
  rw [b22SeparatedBilateral_eq_mark_pairs, b22CommonPrimeMarked_eq_diagonal]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  by_cases h : s = r ∧ r.Prime ∧ ¬ r ∣ n <;> simp [h, markedPair]

/-- Proof of the remaining marked terms suffices for the original separated B22
estimate, and conversely. -/
theorem b22Separated_iff_afterCommonPrime :
    B22Separated ↔ Saving b22BilateralAfterCommonPrimeValue := by
  rw [b22Separated_iff_bilateral]
  change Saving b22SeparatedBilateralValue ↔ Saving b22BilateralAfterCommonPrimeValue
  constructor
  · intro h
    have hNeg : Saving (fun n => -b22CommonPrimeMarkedValue n) := by
      intro e he
      obtain ⟨N, hN⟩ := b22CommonPrimeMarked_saving e he
      exact ⟨N, fun n hn hEven => by simpa only [norm_neg] using hN n hn hEven⟩
    exact h.add hNeg (fun n _ => by simp only [b22BilateralAfterCommonPrimeValue, sub_eq_add_neg])
  · intro h
    exact h.add b22CommonPrimeMarked_saving (fun n _ => by
      simp only [b22BilateralAfterCommonPrimeValue, sub_add_cancel])

theorem b22_recovery_of_afterCommonPrime (hBalanced : B22Balanced)
    (hRest : Saving b22BilateralAfterCommonPrimeValue) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_afterCommonPrime.mpr hRest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonPhysicalPair

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem zero_of_no_physical_support {n r s : ℕ} {u : ℕ → ℕ → ℝ} {z : ℕ → ℂ}
    (hSupp : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r * s ∣ a.physical) :
    ∀ a ∈ atoms n .second, ¬r ∣ a.physical → b22AtomPhaseWeight u z a = 0 := by
  intro a ha hNot
  have hZero : u a.short a.long = 0 := by
    by_contra h
    exact hNot ((dvd_mul_right r s).trans (hSupp a ha h))
  simp [b22AtomPhaseWeight, Atom.weight, hZero]

private theorem b22CommonPhysical_quotient_energy_le {n r s : ℕ} {T : ℝ}
    {u : ℕ → ℕ → ℝ} {z : ℕ → ℂ} (hr : 0 < r) (hs : 0 < s)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hz : ∀ a, ‖z a‖ ≤ 1)
    (hSupp : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r * s ∣ a.physical) :
    (∫ x in 0..1, ‖b22FiniteFrequencySeries (n / r)
      (b22PhysicalQuotientCoefficient n r (b22AtomPhaseWeight u z)) x‖ ^ 2) ≤
        ((n : ℝ) / (r : ℝ) / (s : ℝ)) * (T ^ 4 * logBudget n) ^ 2 := by
  let U := (Icc 1 (n / r)).filter (fun m => s ∣ m)
  have hSupport (a : Atom) (ha : a ∈ atoms n .second) (m : ℕ) (hm : a.physical = r * m)
      (hw : b22AtomPhaseWeight u z a ≠ 0) : m ∈ U := by
    have hU : u a.short a.long ≠ 0 := by
      intro h
      exact hw (by simp [b22AtomPhaseWeight, Atom.weight, h])
    have hBounds := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
    have hmOne : 1 ≤ m := by
      by_contra! h
      have h0 : m = 0 := by omega
      simp [hm, h0] at hBounds
    have hmUpper : m ≤ n / r := (Nat.le_div_iff_mul_le hr).2 (by
      simpa only [hm, mul_comm m r] using hBounds.2)
    obtain ⟨k, hk⟩ := hSupp a ha hU
    have hmD : s ∣ m := by
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hr ?_⟩
      rw [← hm, hk, Nat.mul_assoc]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hmOne, hmUpper⟩, hmD⟩
  have hCard : (U.card : ℝ) ≤ (n : ℝ) / (r : ℝ) / (s : ℝ) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hR : (↑(n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := (le_div_iff₀ hrR).2
      (by exact_mod_cast Nat.div_mul_le_self n r)
    exact (card_multiples_in_Icc_le_div (n := n / r) hs).trans
      (div_le_div_of_nonneg_right hR (Nat.cast_nonneg _))
  refine (b22QuotientSeries_energy_le U hSupport (fun m hm => ?_)).trans
    (mul_le_mul_of_nonneg_right hCard (sq_nonneg _))
  exact b22AtomPhase_quotientCoefficient_bound hr hm hDiv hu hz

/-- Transfer a bound on quotient-frequency integrals to the original strict
scale condition and weights on both physical supports. -/
theorem b22SeparatedWeighted_le_of_shared_physical_support {n r s : ℕ} {T K : ℝ}
    {u v : ℕ → ℕ → ℝ} (hn : 1 ≤ n) (hr : 0 < r) (hs : 0 < s) (hK : 0 ≤ K)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hSuppU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r * s ∣ a.physical)
    (hSuppV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → r * s ∣ a.physical)
    (hLift : ∀ P S : ℝ → ℂ, Continuous P → Continuous S →
      (∀ u : ℝ, ∀ j : ℕ, P (u + j) = P u) → (∀ u : ℝ, ∀ j : ℕ, S (u + j) = S u) →
      ‖∫ x in 0..1, (wideArcs n)ᶜ.indicator
        (fun t => (P ((r : ℝ) * t) * S ((r : ℝ) * t)) * phase (-(n : ℝ) * t)) x‖ ≤
        K * (((∫ u in 0..1, ‖P u‖ ^ 2) + (∫ u in 0..1, ‖S u‖ ^ 2)) / 2)) :
    ‖b22SeparatedWeighted n u v‖ ≤
      (41 * logBudget n) * (K *
        (((n : ℝ) / (r : ℝ) / (s : ℝ)) * (T ^ 4 * logBudget n) ^ 2)) := by
  let E := ((n : ℝ) / (r : ℝ) / (s : ℝ)) * (T ^ 4 * logBudget n) ^ 2
  have hE : 0 ≤ E := by unfold E; positivity
  have hQ := b22EdgeTwo_pos hn
  refine (b22Separated_norm_le_of_phaseBound n (edgeTwo n) hQ le_rfl u v (mul_nonneg hK hE) ?_).trans
    (mul_le_mul_of_nonneg_right (b22RatioCost_le_logBudget hn) (mul_nonneg hK hE))
  intro lhs rhs hL hR
  let P := b22FiniteFrequencySeries (n / r) (b22PhysicalQuotientCoefficient n r (b22AtomPhaseWeight u lhs))
  let S := b22FiniteFrequencySeries (n / r) (b22PhysicalQuotientCoefficient n r (b22AtomPhaseWeight v rhs))
  have hP t : atomFourierSeries (atoms n .second) (b22AtomPhaseWeight u lhs) t = P ((r : ℝ) * t) :=
    b22AtomSeries_eq_physicalQuotient n r hr _ t (zero_of_no_physical_support hSuppU)
  have hS t : atomFourierSeries (atoms n .second) (b22AtomPhaseWeight v rhs) t = S ((r : ℝ) * t) :=
    b22AtomSeries_eq_physicalQuotient n r hr _ t (zero_of_no_physical_support hSuppV)
  simp_rw [b22PhaseValue_eq_masked_integral, hP, hS]
  refine (hLift P S
    (continuous_b22FiniteFrequencySeries _ _) (continuous_b22FiniteFrequencySeries _ _)
    (b22FiniteFrequencySeries_translate _ _) (b22FiniteFrequencySeries_translate _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  have hLeft : (∫ x in 0..1, ‖P x‖ ^ 2) ≤ E :=
    b22CommonPhysical_quotient_energy_le hr hs hDiv hu hL hSuppU
  have hRight : (∫ x in 0..1, ‖S x‖ ^ 2) ≤ E :=
    b22CommonPhysical_quotient_energy_le hr hs hDiv hv hR hSuppV
  linarith only [hLeft, hRight]

/-- Arbitrary original-coordinate weights on both sides can use the same
prime lift whenever the actual physical frequencies share the factor r*s. -/
theorem b22SeparatedWeighted_le_of_common_physical_factor {n r s : ℕ} {T : ℝ}
    {u v : ℕ → ℕ → ℝ} (hn : 1 ≤ n) (hr : r.Prime) (hNot : ¬r ∣ n) (hs : 0 < s)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hSuppU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r * s ∣ a.physical)
    (hSuppV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → r * s ∣ a.physical) :
    ‖b22SeparatedWeighted n u v‖ ≤
      (41 * logBudget n) * (primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) *
        (((n : ℝ) / (r : ℝ) / (s : ℝ)) * (T ^ 4 * logBudget n) ^ 2)) :=
  b22SeparatedWeighted_le_of_shared_physical_support hn hr.pos hs
    (primeArcLiftCost_nonneg r (edgeTwo n) (by unfold b22NormalizedArcWidth; positivity))
    hDiv hu hv hSuppU hSuppV
    (fun P S hP hS hPP hSP => b22_sharedPrime_pair_le P S hr hNot (b22EdgeTwo_pos hn) hDisjoint hP hS hPP hSP)

def b22CommonPhysicalBudget (n : ℕ) (T : ℝ) : ℝ :=
  (41 * 16388) * T ^ 8 * logBudget n ^ 5 * (n : ℝ) ^ (15 / 16 : ℝ)

theorem b22CommonPhysicalBudget_nonneg (n : ℕ) (T : ℝ) :
    0 ≤ b22CommonPhysicalBudget n T := by
  have hL := zero_le_one.trans (one_le_logBudget n)
  unfold b22CommonPhysicalBudget
  positivity

theorem b22SeparatedWeighted_le_harmonic_of_common_physical_factor {n r s : ℕ} {T : ℝ}
    {u v : ℕ → ℕ → ℝ} (hn : 1 ≤ n) (hr : r.Prime) (hNot : ¬r ∣ n) (hCut : cutoff n < r)
    (hs : 0 < s) (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hSuppU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r * s ∣ a.physical)
    (hSuppV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → r * s ∣ a.physical) :
    ‖b22SeparatedWeighted n u v‖ ≤ b22CommonPhysicalBudget n T * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
  let L := logBudget n
  let P := (n : ℝ) ^ (-(1 / 16) : ℝ)
  let E := ((n : ℝ) / (r : ℝ) / (s : ℝ)) * (T ^ 4 * L) ^ 2
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hE : 0 ≤ E := by unfold E; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hPow : P * (n : ℝ) = (n : ℝ) ^ (15 / 16 : ℝ) := by
    unfold P
    rw [← Real.rpow_add_one hn0.ne']
    congr 1
    norm_num
  calc
    _ ≤ (41 * L) * (primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) * E) :=
      b22SeparatedWeighted_le_of_common_physical_factor hn hr hNot hs hDisjoint hDiv hu hv hSuppU hSuppV
    _ ≤ (41 * L) * ((16388 * L ^ 2 * P) * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b22_primeLiftCost_le hn hCut) hE) (by positivity)
    _ = _ := by
      unfold b22CommonPhysicalBudget
      rw [← hPow]
      dsimp only [E, L]
      simp only [div_eq_mul_inv]
      ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22GoodPrimePairs

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

theorem b22GoodPrimeMarks_subset (n : ℕ) : b22GoodPrimeMarks n ⊆ Icc 1 n := by
  intro r hr
  obtain ⟨hrI, _⟩ := mem_filter.mp hr
  exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hrI).1; omega, (mem_Icc.mp hrI).2⟩

theorem b22GoodVaughanRest_eq_sum_prime_marks {n : ℕ} (hn : 1 ≤ n) {a : Atom}
    (ha : a ∈ atoms n .second) :
    b22GoodVaughanRest n a.short a.long =
      ∑ r ∈ b22GoodPrimeMarks n, b22GoodVaughanMark n r a.short a.long := by
  have hAll : b22GoodVaughanRest n a.short a.long =
      ∑ r ∈ Icc 1 n, b22GoodVaughanMark n r a.short a.long := by
    by_cases hg : b22GoodPhysical n (a.short * a.long)
    · simp only [b22GoodVaughanRest, b22GoodVaughanMark, b22RestrictPhysical, ite_eq_left hg]
      exact b22VaughanRest_eq_sum_marks n _ _ (b22Atom_long_le ha)
    · simp [b22GoodVaughanRest, b22GoodVaughanMark, b22RestrictPhysical, hg]
  exact hAll.trans (sum_subset (b22GoodPrimeMarks_subset n) (fun r _ hr =>
    not_not.mp fun hz => hr (b22GoodVaughanMark_support hn ha hz).1)).symm

theorem b22SeparatedWeighted_congr_atoms {n : ℕ} {u v u' v' : ℕ → ℕ → ℝ}
    (hu : ∀ a ∈ atoms n .second, u a.short a.long = u' a.short a.long)
    (hv : ∀ a ∈ atoms n .second, v a.short a.long = v' a.short a.long) :
    b22SeparatedWeighted n u v = b22SeparatedWeighted n u' v' := by
  unfold b22SeparatedWeighted
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
    by simp only [Atom.weight, hu a ha, hv b hb]

theorem b22SeparatedWeighted_sum_left {ι : Type*} (n : ℕ) (I : Finset ι)
    (U : ι → ℕ → ℕ → ℝ) (v : ℕ → ℕ → ℝ) :
    b22SeparatedWeighted n (fun a k => ∑ i ∈ I, U i a k) v =
      ∑ i ∈ I, b22SeparatedWeighted n (U i) v := by
  unfold b22SeparatedWeighted
  rw [sum_comm (s := I) (t := atoms n .second)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := I) (t := atoms n .second)]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ¬balancedShorts n a b
  · simp only [ite_eq_left h, Atom.weight, mul_sum, Complex.ofReal_sum, sum_mul]
  · simp [h]

theorem b22SeparatedWeighted_sum_right {ι : Type*} (n : ℕ) (u : ℕ → ℕ → ℝ)
    (I : Finset ι) (V : ι → ℕ → ℕ → ℝ) :
    b22SeparatedWeighted n u (fun a k => ∑ i ∈ I, V i a k) =
      ∑ i ∈ I, b22SeparatedWeighted n u (V i) := by
  unfold b22SeparatedWeighted
  rw [sum_comm (s := I) (t := atoms n .second)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := I) (t := atoms n .second)]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ¬balancedShorts n a b
  · simp only [ite_eq_left h, Atom.weight, mul_sum, Complex.ofReal_sum, sum_mul]
  · simp [h]

theorem b22SeparatedWeighted_expand_on_atoms {ι κ : Type*} {n : ℕ} {u v : ℕ → ℕ → ℝ}
    (I : Finset ι) (J : Finset κ) (U : ι → ℕ → ℕ → ℝ) (V : κ → ℕ → ℕ → ℝ)
    (hu : ∀ a ∈ atoms n .second, u a.short a.long = ∑ i ∈ I, U i a.short a.long)
    (hv : ∀ a ∈ atoms n .second, v a.short a.long = ∑ j ∈ J, V j a.short a.long) :
    b22SeparatedWeighted n u v = ∑ i ∈ I, ∑ j ∈ J, b22SeparatedWeighted n (U i) (V j) := by
  rw [b22SeparatedWeighted_congr_atoms (u' := fun a k => ∑ i ∈ I, U i a k)
    (v' := fun a k => ∑ j ∈ J, V j a k) hu hv, b22SeparatedWeighted_sum_left]
  exact sum_congr rfl fun i _ => b22SeparatedWeighted_sum_right n (U i) J V

theorem b22RestrictPhysical_sum {ι : Type*} (P : ℕ → Prop) (I : Finset ι)
    (u : ι → ℕ → ℕ → ℝ) (a k : ℕ) :
    b22RestrictPhysical P (fun a k => ∑ i ∈ I, u i a k) a k =
      ∑ i ∈ I, b22RestrictPhysical P (u i) a k := by
  by_cases h : P (a * k) <;> simp [b22RestrictPhysical, h]

theorem b22RestrictPhysical_congr (P : ℕ → Prop) {u v : ℕ → ℕ → ℝ}
    {a k : ℕ} (h : u a k = v a k) :
    b22RestrictPhysical P u a k = b22RestrictPhysical P v a k := by
  simp only [b22RestrictPhysical, h]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CrossPartition

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22MarkOnMultiples (n r s : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanMark n r)

def b22MarkOffMultiples (n r s : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (fun m => ¬s ∣ m) (b22GoodVaughanMark n r)

def b22CrossLeft (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n (b22GoodVaughanMark n r)
    (b22RestrictPhysical (fun m => r ∣ m) (b22GoodVaughanRest n))

def b22CrossRight (n : ℕ) : ℂ :=
  ∑ s ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n
    (b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanRest n)) (b22GoodVaughanMark n s)

def b22CrossBoth (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    b22SeparatedWeighted n (b22MarkOnMultiples n r s) (b22MarkOnMultiples n s r)

def b22CrossError (n : ℕ) : ℂ := b22CrossLeft n + b22CrossRight n - b22CrossBoth n

/-- Both marks are genuine primes on the good physical support. Each prime
is absent from the other physical frequency. -/
def b22BilateralNoCrossValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    b22SeparatedWeighted n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)

theorem b22Cross_restrict_sum {n s : ℕ} (hn : 1 ≤ n) {a : Atom} (ha : a ∈ atoms n .second) :
    b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanRest n) a.short a.long =
      ∑ r ∈ b22GoodPrimeMarks n, b22MarkOnMultiples n r s a.short a.long := by
  exact (b22RestrictPhysical_congr (fun m => s ∣ m) (u := b22GoodVaughanRest n)
    (v := fun a k => ∑ r ∈ b22GoodPrimeMarks n, b22GoodVaughanMark n r a k)
    (b22GoodVaughanRest_eq_sum_prime_marks hn ha)).trans
    (b22RestrictPhysical_sum (fun m => s ∣ m) (b22GoodPrimeMarks n) (b22GoodVaughanMark n) a.short a.long)

private theorem b22CrossLeft_eq_pairs {n : ℕ} (hn : 1 ≤ n) :
    b22CrossLeft n = ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      b22SeparatedWeighted n (b22GoodVaughanMark n r) (b22MarkOnMultiples n s r) := by
  refine sum_congr rfl fun r _ => ?_
  rw [b22SeparatedWeighted_congr_atoms
    (v' := fun a k => ∑ s ∈ b22GoodPrimeMarks n, b22MarkOnMultiples n s r a k)
    (fun _ _ => rfl) (fun _ ha => b22Cross_restrict_sum hn ha)]
  exact b22SeparatedWeighted_sum_right n _ _ _

private theorem b22CrossRight_eq_pairs {n : ℕ} (hn : 1 ≤ n) :
    b22CrossRight n = ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      b22SeparatedWeighted n (b22MarkOnMultiples n r s) (b22GoodVaughanMark n s) := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [b22SeparatedWeighted_congr_atoms
    (u' := fun a k => ∑ r ∈ b22GoodPrimeMarks n, b22MarkOnMultiples n r s a k)
    (fun _ ha => b22Cross_restrict_sum hn ha) (fun _ _ => rfl)]
  exact b22SeparatedWeighted_sum_left n _ _ _

theorem b22Bilateral_noCross_partition {n : ℕ} (hn : 1 ≤ n) :
    b22BilateralNoCrossValue n + b22CrossError n = b22BilateralGoodPhysicalValue n := by
  have hGood : b22BilateralGoodPhysicalValue n =
      ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
        b22SeparatedWeighted n (b22GoodVaughanMark n r) (b22GoodVaughanMark n s) :=
    b22SeparatedWeighted_expand_on_atoms (b22GoodPrimeMarks n) (b22GoodPrimeMarks n)
      (b22GoodVaughanMark n) (b22GoodVaughanMark n)
      (fun _ ha => b22GoodVaughanRest_eq_sum_prime_marks hn ha)
      (fun _ ha => b22GoodVaughanRest_eq_sum_prime_marks hn ha)
  rw [b22CrossError, b22CrossLeft_eq_pairs hn, b22CrossRight_eq_pairs hn, b22CrossBoth,
    b22BilateralNoCrossValue, hGood]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  unfold b22SeparatedWeighted
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases hShort : balancedShorts n a b <;> by_cases hA : s ∣ a.physical <;> by_cases hB : r ∣ b.physical <;>
    simp [hShort, hA, hB, Atom.weight, b22MarkOffMultiples, b22MarkOnMultiples, b22RestrictPhysical,
      ← b22Atom_physical_eq_mul ha, ← b22Atom_physical_eq_mul hb]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CrossSaving

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem goodPrime_mark_conditions {n r : ℕ} (h : r ∈ b22GoodPrimeMarks n) :
    cutoff n < r ∧ r.Prime ∧ ¬r ∣ n := by
  obtain ⟨hrI, hrP, hrN⟩ := mem_filter.mp h
  exact ⟨(mem_Icc.mp hrI).1, hrP, hrN⟩

private theorem goodPrime_harmonic_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ b22GoodPrimeMarks n, (r : ℝ)⁻¹) ≤ logBudget n := by
  exact (sum_le_sum_of_subset_of_nonneg (b22GoodPrimeMarks_subset n)
    (fun r _ _ => inv_nonneg.mpr (Nat.cast_nonneg r))).trans
    (harmonic_bound_logBudget n hn)

private theorem b22CrossError_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22CrossError n‖ ≤ (4 * (41 * 16388)) * T ^ 8 * logBudget n ^ 7 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  let I := b22GoodPrimeMarks n
  let L := logBudget n
  let B := b22CommonPhysicalBudget n T
  let C := T ^ 2 * L
  have hT0 := zero_le_one.trans hT
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hB0 : 0 ≤ B := b22CommonPhysicalBudget_nonneg n T
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg _) hL0
  have hInv : (∑ r ∈ I, (r : ℝ)⁻¹) ≤ L := goodPrime_harmonic_le hn
  have hSum (c : ℝ) (hc : 0 ≤ c) :
      (∑ r ∈ I, c * (r : ℝ)⁻¹) ≤ c * L := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hInv hc
  have hRest (a : Atom) (ha : a ∈ atoms n .second) :
      ‖b22GoodVaughanRest n a.short a.long‖ ≤ C :=
    norm_b22RestrictPhysical_le hC0 (norm_b22VaughanRest_le (b22Atom_long_le ha) hT hDiv)
  have hMark (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      ‖b22GoodVaughanMark n r a.short a.long‖ ≤ C := by
    apply norm_b22RestrictPhysical_le hC0
    refine (norm_b22VaughanMarkedRest_le (b22Atom_long_le ha) hT hDiv).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hT, sq_nonneg (T - 1)]) hL0
  have hOwn (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second)
      (h : b22GoodVaughanMark n r a.short a.long ≠ 0) : r ∣ a.physical :=
    (b22GoodVaughanMark_support hn ha h).2.1
  have hMarkBoth (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second)
      (h : b22MarkOnMultiples n r s a.short a.long ≠ 0) : r ∣ a.physical ∧ s ∣ a.physical := by
    refine ⟨hOwn r a ha ?_, b22RestrictPhysical_support ha h⟩
    intro hZ
    exact h (by simp [b22MarkOnMultiples, b22RestrictPhysical, hZ])
  have hSingle {r : ℕ} (hr : r ∈ I) {u v : ℕ → ℕ → ℝ}
      (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ C)
      (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ C)
      (hU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r ∣ a.physical)
      (hV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → r ∣ a.physical) :
      ‖b22SeparatedWeighted n u v‖ ≤ B * (r : ℝ)⁻¹ := by
    obtain ⟨hCut, hP, hN⟩ := goodPrime_mark_conditions hr
    simpa only [mul_one, Nat.cast_one, inv_one] using
      b22SeparatedWeighted_le_harmonic_of_common_physical_factor (s := 1) hn hP hN hCut Nat.one_pos
        hDisjoint hDiv hu hv (by simpa only [mul_one] using hU) (by simpa only [mul_one] using hV)
  have hLeft : ‖b22CrossLeft n‖ ≤ B * L := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r hr => hSingle hr (hMark r)
      (fun a ha => norm_b22RestrictPhysical_le hC0 (hRest a ha)) (hOwn r)
      (fun a ha h => b22RestrictPhysical_support ha h)).trans (hSum B hB0))
  have hRight : ‖b22CrossRight n‖ ≤ B * L := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun s hs => hSingle hs
      (fun a ha => norm_b22RestrictPhysical_le hC0 (hRest a ha)) (hMark s)
      (fun a ha h => b22RestrictPhysical_support ha h) (hOwn s)).trans (hSum B hB0))
  have hBothTerm (r s : ℕ) (hr : r ∈ I) (hs : s ∈ I) :
      ‖b22SeparatedWeighted n (b22MarkOnMultiples n r s) (b22MarkOnMultiples n s r)‖ ≤
        (if s = r then B * (r : ℝ)⁻¹ else 0) + B * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
    have hW (p q : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
        ‖b22MarkOnMultiples n p q a.short a.long‖ ≤ C :=
      norm_b22RestrictPhysical_le hC0 (hMark p a ha)
    by_cases hEq : s = r
    · subst s
      rw [ite_eq_left rfl]
      exact (hSingle hr (hW r r) (hW r r) (fun a ha h => (hMarkBoth r r a ha h).1)
        (fun a ha h => (hMarkBoth r r a ha h).1)).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨hCut, hP, hN⟩ := goodPrime_mark_conditions hr
      obtain ⟨_, hsP, _⟩ := goodPrime_mark_conditions hs
      have hCo := (Nat.coprime_primes hP hsP).2 (Ne.symm hEq)
      rw [ite_eq_right hEq, zero_add]
      refine b22SeparatedWeighted_le_harmonic_of_common_physical_factor hn hP hN hCut hsP.pos
        hDisjoint hDiv (hW r s) (hW s r) (fun a ha h => ?_) (fun a ha h => ?_)
      · exact hCo.mul_dvd_of_dvd_of_dvd (hMarkBoth r s a ha h).1 (hMarkBoth r s a ha h).2
      · exact hCo.mul_dvd_of_dvd_of_dvd (hMarkBoth s r a ha h).2 (hMarkBoth s r a ha h).1
  have hRow (r : ℕ) (hr : r ∈ I) :
      (∑ s ∈ I, ‖b22SeparatedWeighted n (b22MarkOnMultiples n r s) (b22MarkOnMultiples n s r)‖) ≤
        (2 * B * L) * (r : ℝ)⁻¹ := by
    let R := B * (r : ℝ)⁻¹
    have hR : 0 ≤ R := by unfold R; positivity
    calc
      _ ≤ ∑ s ∈ I, ((if s = r then R else 0) + R * (s : ℝ)⁻¹) :=
        sum_le_sum fun s hs => hBothTerm r s hr hs
      _ = R + ∑ s ∈ I, R * (s : ℝ)⁻¹ := by simp [sum_add_distrib, hr]
      _ ≤ R + R * L := add_le_add le_rfl (hSum R hR)
      _ ≤ _ := by dsimp only [R]; nlinarith only [mul_nonneg hR (sub_nonneg.mpr hL1)]
  have hBoth : ‖b22CrossBoth n‖ ≤ (2 * B * L) * L := by
    calc
      _ ≤ ∑ r ∈ I, ‖∑ s ∈ I, b22SeparatedWeighted n
            (b22MarkOnMultiples n r s) (b22MarkOnMultiples n s r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ I, (2 * B * L) * (r : ℝ)⁻¹ :=
        sum_le_sum fun r hr => (norm_sum_le _ _).trans (hRow r hr)
      _ ≤ _ := hSum _ (by positivity)
  calc
    _ ≤ (‖b22CrossLeft n‖ + ‖b22CrossRight n‖) + ‖b22CrossBoth n‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (B * L + B * L) + (2 * B * L) * L := add_le_add (add_le_add hLeft hRight) hBoth
    _ ≤ 4 * B * L ^ 2 := by nlinarith only [mul_nonneg (mul_nonneg hB0 hL0) (sub_nonneg.mpr hL1)]
    _ = _ := by dsimp only [B, L, b22CommonPhysicalBudget]; ring

/-- Any crossing between a genuine mark and the other physical frequency
has a pointwise power saving in the original signed pair. -/
theorem b22CrossError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22CrossError n‖ ≤ C * (n : ℝ) ^ (15 / 16 + ε) :=
  b22_pointwise_power_of_divisor_log_bound (j := 8) (k := 7) (by norm_num) (by decide)
    (eventually_b22WideArc_cover_disjoint.mono fun _ hW hn _ hT hDiv =>
      b22CrossError_finite_bound hn hT hDiv hW) hε

theorem b22CrossError_saving : Saving b22CrossError :=
  b22_saving_of_pointwise_power (by norm_num : (15 / 16 : ℝ) < 1) (fun _ => b22CrossError_power_bound)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22BoxMaskTransfer

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The exact Fourier coefficient of a masked product of two finite atom series. -/
theorem fourierCoeffOn_atomProduct_add_rankedArcMasks
    {D : Set ℝ} {S : Finset ℝ} {Q n : ℕ} {width : ℝ}
    (hD : MeasurableSet D) (hDeep : (wideArcs n)ᶜ ⊆ D)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    let coeff (s : Set ℝ) := fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      (s.indicator fun x => atomFourierSeries A u x * atomFourierSeries B v x) (n : ℤ)
    coeff (wideArcs n)ᶜ +
      (∑ C ∈ b22ArcTargetCells S Q n, coeff (b22RankedArcMask D S Q width C)) = coeff D := by
  dsimp only
  rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl,
    fourierCoeffOn_atomFourierProduct hD]
  have hCoeff (C : Fin 2 → DyadicCell) := fourierCoeffOn_atomFourierProduct
    (measurableSet_b22RankedArcMask hD S Q width C) (n : ℤ) A B u v
  simp_rw [hCoeff]
  rw [sum_comm (s := b22ArcTargetCells S Q n) (t := A), ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := b22ArcTargetCells S Q n) (t := B), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, ← mul_add, b22Kernel_add_rankedArcMasks hD hDeep hWidth hSmall hnQ hnW hnS]

/-- The coefficient for two fixed boxes and one fixed frequency mask. -/
def b22BoxMaskCoefficient (M n : ℕ) (s : Set ℝ)
    (C E : Fin 4 → DyadicCell) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
    (s.indicator fun x =>
      atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) x *
        atomFourierSeries (b22BoxAtoms M E) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) x)
    (n : ℤ)

/-- Both sides use fixed boxes and the frequency masks are fixed as well.
All dependence of the three selections on the target is in their finite index sets. -/
theorem b22PhaseValue_eq_boxMaskCoefficients
    {M n Q : ℕ} {S : Finset ℝ} {D : Set ℝ} {width : ℝ}
    (hPos : 1 ≤ n) (hn : n ≤ M) (hD : MeasurableSet D) (hDeep : (wideArcs n)ᶜ ⊆ D)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs =
      ∑ C ∈ b22TargetBoxes M n, ∑ E ∈ b22TargetBoxes M n,
        (b22BoxMaskCoefficient M n D C E u v lhs rhs -
          ∑ B ∈ b22ArcTargetCells S Q n,
            b22BoxMaskCoefficient M n (b22RankedArcMask D S Q width B) C E u v lhs rhs) := by
  rw [b22PhaseValue_eq_dyadicFourier hPos hn]
  refine sum_congr rfl fun C _ => sum_congr rfl fun E _ => ?_
  exact eq_sub_of_add_eq (fourierCoeffOn_atomProduct_add_rankedArcMasks hD hDeep hWidth hSmall
    hnQ hnW hnS (b22BoxAtoms M C) (b22BoxAtoms M E)
    (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
    (fun r => (r.weight (v r.short) : ℂ) * rhs r.short))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DyadicLevelBudget

open Finset

namespace B22PrimeDenseNonzeroProof

section Levels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest possible levels for each coordinate of a dyadic rectangle. -/
theorem dyadicRectangles_levels_le {depth : ℕ} {C : ι → DyadicCell}
    (hC : C ∈ dyadicRectangles (fun _ => depth)) (i : ι) : (C i).1 ≤ depth :=
  Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (Fintype.mem_piFinset.mp hC i)).1)

/-- Pay for the fixed-level budget once per vector of coordinate levels. -/
theorem dyadicRectangles_sum_le_of_levelBudget {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    (depth : ℕ) (f : (ι → DyadicCell) → A) (B : A)
    (hB : ∀ T : Finset (ι → DyadicCell),
      T ⊆ dyadicRectangles (fun _ => depth) →
      (∀ C ∈ T, ∀ E ∈ T, ∀ i, (C i).1 = (E i).1) → ∑ C ∈ T, f C ≤ B) :
    ∑ C ∈ dyadicRectangles (fun _ => depth), f C ≤
      ((depth + 1) ^ Fintype.card ι) • B := by
  classical
  let boxes : Finset (ι → DyadicCell) := dyadicRectangles (fun _ => depth)
  let levels : Finset (ι → ℕ) := Fintype.piFinset (fun _ => range (depth + 1))
  let ℓ (C : ι → DyadicCell) (i : ι) := (C i).1
  have hMap : ∀ C ∈ boxes, ℓ C ∈ levels := by
    intro C hC
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (dyadicRectangles_levels_le hC i))
  calc
    _ = ∑ L ∈ levels, ∑ C ∈ boxes.filter (fun C => ℓ C = L), f C :=
      (sum_fiberwise_of_maps_to hMap f).symm
    _ ≤ ∑ _L ∈ levels, B := by
      refine sum_le_sum fun L _ => hB _ (filter_subset _ _) ?_
      intro C hC E hE i
      exact congrFun ((mem_filter.mp hC).2.trans (mem_filter.mp hE).2.symm) i
    _ = _ := by simp [levels, sum_const, Fintype.card_piFinset]

end Levels

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SeparatedEnergy

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The two phases associated with one frequency of the common short-factor modulus. -/
def b22RatioPhaseValue (B n : ℕ) (k : ZMod (shortRatioModulus B)) : ℂ :=
  b22PhaseValue n (fun _ => lambda) (fun _ => lambda)
    (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod (shortRatioModulus B))))
    (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod (shortRatioModulus B)))))

/-- A uniform budget for the phase coefficients yields the same budget for the
frozen separated sum up to a logarithmic square. -/
theorem b22Separated_deepPart_energy_le_of_phaseBudget
    (T : Finset ℕ) (B : ℕ) (hB : 0 < B) (hEdge : ∀ n ∈ T, edgeTwo n ≤ B) (budget : ℝ)
    (hBudget : ∀ k : ZMod (shortRatioModulus B),
      ∑ n ∈ T, ‖b22RatioPhaseValue B n k‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ^ 2 ≤
      (2 + Real.log 37 + 3 * Real.log B) ^ 2 * budget := by
  have hMod := shortRatioModulus_properties hB
  have hEnergy := b22Separated_energy_le_of_phaseEnergy
    (N := shortRatioModulus B) T B hB hEdge hMod.1 (fun _ _ => lambda) (fun _ _ => lambda)
    budget (fun k => by simpa only [b22RatioPhaseValue] using hBudget k)
  change (∑ n ∈ T, ‖b22SeparatedWeighted n (fun _ => lambda) (fun _ => lambda)‖ ^ 2) ≤ _
  refine hEnergy.trans ?_
  have hEnvelope := shortRatioEnvelope_sum_le B hB
  have hBudget0 : 0 ≤ budget := (sum_nonneg fun n _ => sq_nonneg ‖b22RatioPhaseValue B n 0‖).trans
    (hBudget 0)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun k _ => centeredCutEnvelope_nonneg k) hEnvelope 2) hBudget0

private theorem disjointMasks_sum_norm_sq_le {κ : Type*} (masks : Finset κ) (E : κ → Set ℝ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (f : ℝ → ℂ) (x : ℝ) :
    ∑ k ∈ masks, ‖(E k).indicator f x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
  classical
  by_cases h : ∃ k ∈ masks, x ∈ E k
  · obtain ⟨k, hk, hx⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · rw [Set.indicator_of_mem hx]
    · intro j hj hjk
      have hxj : x ∉ E j := fun hmem =>
        Set.disjoint_left.mp (hDisjoint j hj k hk hjk) hmem hx
      simp [Set.indicator_of_notMem hxj]
  · refine (sum_eq_zero fun k hk => ?_).le.trans (sq_nonneg _)
    simp [Set.indicator_of_notMem (fun hmem => h ⟨k, hk, hmem⟩)]

/-- At a fixed pair of box levels, disjoint arc masks cost at most the product
of the two squared norms of the box series. -/
theorem disjointMasks_boxProduct_energy_le {ι κ ρ : Type*}
    (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (x : ℝ) :
    ∑ i ∈ left, ∑ j ∈ right, ∑ k ∈ masks,
      ‖(E k).indicator (fun t => u i t * v j t) x‖ ^ 2 ≤
        (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ left, ∑ j ∈ right, ‖u i x * v j x‖ ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        disjointMasks_sum_norm_sq_le masks E hDisjoint (fun t => u i t * v j t) x
    _ = _ := by simp only [norm_mul, mul_pow, sum_mul_sum]

/-- Target-dependent choices of fixed box products obey one Bessel bound.
Pairwise disjoint arc masks allow the fixed coefficients to be controlled by
the product of the two sums of squared box norms. -/
theorem varyingMaskedBoxFourierTargetEnergy_le {ι κ ρ : Type*}
    (T : Finset ℤ) (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ)
    (use : ℤ → Finset (ι × κ × ρ)) (limit : ℕ)
    (F : ℤ → ℂ) (w : ℤ → ι × κ × ρ → ℂ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (hSub : ∀ n ∈ T, use n ⊆ left ×ˢ (right ×ˢ masks))
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x) n)
    (hL2 : ∀ k ∈ left ×ˢ (right ×ˢ masks),
      MemLp ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hProduct : IntervalIntegrable
      (fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2)
        volume 0 1) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (limit : ℝ) *
      ∫ x in (0 : ℝ)..1, (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2 := by
  let boxes := left ×ˢ (right ×ˢ masks)
  let g (k : ι × κ × ρ) : ℝ → ℂ := (E k.2.2).indicator fun x => u k.1 x * v k.2.1 x
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hInt (k : ι × κ × ρ) (hk : k ∈ boxes) :
      IntervalIntegrable (fun x => ‖g k x‖ ^ 2) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).2
    exact (hL2 k hk).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine (varyingFourierTargetEnergy_le T boxes use limit F g w hSub hSize hWeight hF hL2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← intervalIntegral.integral_finsetSum hInt]
  have hSumInt : IntervalIntegrable (fun x => ∑ k ∈ boxes, ‖g k x‖ ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum boxes (f := fun k x => ‖g k x‖ ^ 2) hInt using 1
    ext x
    simp
  refine intervalIntegral.integral_mono_on h01 hSumInt hProduct fun x _ => ?_
  simpa only [boxes, g, sum_product] using
    disjointMasks_boxProduct_energy_le left right masks u v E hDisjoint x

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MaskedBoxOverlapEnergy

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem sum_norm_sq_indicators_eq_overlap {ρ : Type*} (masks : Finset ρ) (E : ρ → Set ℝ)
    (f : ℝ → ℂ) (x : ℝ) :
    (∑ k ∈ masks, ‖(E k).indicator f x‖ ^ 2) =
      (↑(masks.filter (fun k => x ∈ E k)).card : ℝ) * ‖f x‖ ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun k _ => by
    by_cases hx : x ∈ E k <;> simp [hx]

/-- Bessel's inequality for varying selections of fixed box products on masks
of bounded overlap inside a common frequency domain. -/
theorem varyingMaskedBoxFourierEnergy_le_of_overlap {ι κ ρ : Type*}
    (T : Finset ℤ) (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ) (D : Set ℝ)
    (use : ℤ → Finset (ι × κ × ρ)) (limit overlap : ℕ)
    (F : ℤ → ℂ) (w : ℤ → ι × κ × ρ → ℂ)
    (hMask : ∀ k ∈ masks, E k ⊆ D)
    (hOverlap : ∀ x, (masks.filter (fun k => x ∈ E k)).card ≤ overlap)
    (hSub : ∀ n ∈ T, use n ⊆ left ×ˢ (right ×ˢ masks))
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x) n)
    (hL2 : ∀ k ∈ left ×ˢ (right ×ˢ masks),
      MemLp ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hProduct : IntervalIntegrable
      (D.indicator fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2)
        volume 0 1) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ ((limit : ℝ) * (overlap : ℝ)) *
      ∫ x in (0 : ℝ)..1, D.indicator
        (fun t => (∑ i ∈ left, ‖u i t‖ ^ 2) * ∑ j ∈ right, ‖v j t‖ ^ 2) x := by
  let boxes := left ×ˢ (right ×ˢ masks)
  let g (k : ι × κ × ρ) : ℝ → ℂ := (E k.2.2).indicator fun x => u k.1 x * v k.2.1 x
  let P := D.indicator fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2
  have hInt (k : ι × κ × ρ) (hk : k ∈ boxes) :
      IntervalIntegrable (fun x => ‖g k x‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      (hL2 k hk).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hSumInt : IntervalIntegrable (fun x => ∑ k ∈ boxes, ‖g k x‖ ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum boxes (f := fun k x => ‖g k x‖ ^ 2) hInt using 1
    ext x
    simp
  have hPoint (x : ℝ) : ∑ k ∈ boxes, ‖g k x‖ ^ 2 ≤ (overlap : ℝ) * P x := by
    by_cases hx : x ∈ D
    · simp only [boxes, sum_product, g, P, Set.indicator_of_mem hx]
      calc
        _ ≤ ∑ i ∈ left, ∑ j ∈ right, (overlap : ℝ) * ‖u i x * v j x‖ ^ 2 := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          rw [sum_norm_sq_indicators_eq_overlap]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap x) (sq_nonneg _)
        _ = _ := by simp only [← mul_sum, norm_mul, mul_pow, sum_mul_sum]
    · have hOff (k : ι × κ × ρ) (hk : k ∈ boxes) : x ∉ E k.2.2 :=
        fun hxk => hx (hMask k.2.2 (mem_product.mp (mem_product.mp hk).2).2 hxk)
      rw [sum_eq_zero (fun k hk => by simp only [g, Set.indicator_of_notMem (hOff k hk), norm_zero, zero_pow (by decide : 2 ≠ 0)])]
      simp only [P, Set.indicator_of_notMem hx, mul_zero, le_refl]
  have hIntegrate := intervalIntegral.integral_mono_on zero_le_one hSumInt
    (hProduct.const_mul (overlap : ℝ)) (fun x _ => hPoint x)
  calc
    _ ≤ (limit : ℝ) * ∑ k ∈ boxes, ∫ x in (0 : ℝ)..1, ‖g k x‖ ^ 2 :=
      varyingFourierTargetEnergy_le T boxes use limit F g w hSub hSize hWeight hF hL2
    _ ≤ (limit : ℝ) * ∫ x in (0 : ℝ)..1, (overlap : ℝ) * P x := by
      rw [← intervalIntegral.integral_finsetSum hInt]
      exact mul_le_mul_of_nonneg_left hIntegrate (Nat.cast_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, mul_assoc]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22TargetMaskEnergy

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def b22PhaseMask (D : Set ℝ) (S : Finset ℝ) (Q : ℕ) (width : ℝ) :
    Option (Fin 2 → DyadicCell) → Set ℝ
  | none => D
  | some C => b22RankedArcMask D S Q width C

private theorem b22PhaseMask_overlap_le (D : Set ℝ) (S : Finset ℝ) (Q : ℕ) (width : ℝ)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1) (x : ℝ) :
    ((dyadicRectangles (fun _ : Fin 2 => b22ArcBoxDepth S Q)).insertNone.filter
        (fun k => x ∈ b22PhaseMask D S Q width k)).card ≤ (b22ArcBoxDepth S Q + 1) ^ 2 + 1 := by
  let d := b22ArcBoxDepth S Q
  let f (C : Fin 2 → DyadicCell) := if x ∈ b22RankedArcMask D S Q width C then (1 : ℕ) else 0
  have hCount : ∑ C ∈ dyadicRectangles (fun _ : Fin 2 => d), f C ≤ (d + 1) ^ 2 := by
    have hBudget (T : Finset (Fin 2 → DyadicCell))
        (hT : ∀ C ∈ T, ∀ E ∈ T, ∀ i, (C i).1 = (E i).1) : ∑ C ∈ T, f C ≤ 1 := by
      by_cases h : ∃ C ∈ T, x ∈ b22RankedArcMask D S Q width C
      · obtain ⟨C, hC, hx⟩ := h
        rw [sum_eq_single_of_mem C hC]
        · simp [f, hx]
        · intro E hE hne
          have hxE : x ∉ b22RankedArcMask D S Q width E :=
            fun hxE => Set.disjoint_left.mp (b22RankedArcMask_disjoint_of_same_levels hWidth hSmall
              (hT E hE C hC) hne) hxE hx
          simp [f, hxE]
      · exact (sum_eq_zero fun C hC => by simp [f, show x ∉ b22RankedArcMask D S Q width C from
          fun hx => h ⟨C, hC, hx⟩]).le.trans (Nat.zero_le _)
    simpa [Fintype.card_fin, nsmul_eq_mul] using
      dyadicRectangles_sum_le_of_levelBudget d f 1 (fun T _ hT => hBudget T hT)
  let boxes := (dyadicRectangles (fun _ : Fin 2 => d)).insertNone
  have hCard : (boxes.filter (fun k => x ∈ b22PhaseMask D S Q width k)).card =
      ∑ k ∈ boxes, if x ∈ b22PhaseMask D S Q width k then (1 : ℕ) else 0 := by
    simp
  change (boxes.filter _).card ≤ _
  rw [hCard, show boxes = (dyadicRectangles (fun _ : Fin 2 => d)).insertNone from rfl, sum_insertNone]
  change (if x ∈ D then 1 else 0) + ∑ C ∈ dyadicRectangles (fun _ : Fin 2 => d), f C ≤ (d + 1) ^ 2 + 1
  have hOne : (if x ∈ D then (1 : ℕ) else 0) ≤ 1 := by split <;> omega
  omega

/-- Exact original phase coefficients on any fixed target interval obey
the common-mask integral budget, with explicit box and frequency factors. -/
theorem b22PhaseValue_energy_le_maskIntegral
    (T : Finset ℕ) (M Q : ℕ) (S : Finset ℝ) (D : Set ℝ) (width : ℝ)
    (hD : MeasurableSet D) (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hPos : ∀ n ∈ T, 1 ≤ n) (hM : ∀ n ∈ T, n ≤ M)
    (hDeep : ∀ n ∈ T, (wideArcs n)ᶜ ⊆ D)
    (hQ : ∀ n ∈ T, edgeTwo n ≤ Q) (hW : ∀ n ∈ T, b22NormalizedArcWidth n ≤ width)
    (hS : ∀ n ∈ T, b22NormalizedArcWidth n ∈ S)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    let boxes := dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M)
    let U := fun C => atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
    let V := fun C => atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short)
    let limit : ℕ := (2 * (b22BoxDepth M + 1)) ^ 8 * ((2 * (b22ArcBoxDepth S Q + 1)) ^ 2 + 1)
    let overlap : ℕ := (b22ArcBoxDepth S Q + 1) ^ 2 + 1
    (∑ n ∈ T, ‖b22PhaseValue n u v lhs rhs‖ ^ 2) ≤ ((limit : ℝ) * (overlap : ℝ)) *
      ∫ x in (0 : ℝ)..1, D.indicator (fun t =>
        (∑ C ∈ boxes, ‖U C t‖ ^ 2) * ∑ C ∈ boxes, ‖V C t‖ ^ 2) x := by
  dsimp only
  let boxes := dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M)
  let masks := (dyadicRectangles (fun _ : Fin 2 => b22ArcBoxDepth S Q)).insertNone
  let E := b22PhaseMask D S Q width
  let U C := atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
  let V C := atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short)
  let limit : ℕ := (2 * (b22BoxDepth M + 1)) ^ 8 * ((2 * (b22ArcBoxDepth S Q + 1)) ^ 2 + 1)
  let overlap : ℕ := (b22ArcBoxDepth S Q + 1) ^ 2 + 1
  let J := T.map (Nat.castEmbedding (R := ℤ))
  let F (n : ℤ) := b22PhaseValue n.toNat u v lhs rhs
  let use (n : ℤ) := b22TargetBoxes M n.toNat ×ˢ
    (b22TargetBoxes M n.toNat ×ˢ (b22ArcTargetCells S Q n.toNat).insertNone)
  let w : ℤ → (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) × Option (Fin 2 → DyadicCell) → ℂ :=
    fun _ k => k.2.2.elim 1 (fun _ => -1)
  have hMem (n : ℤ) (hn : n ∈ J) : n.toNat ∈ T ∧ (n.toNat : ℤ) = n := by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hn
    simpa [Nat.castEmbedding_apply] using ha
  have hMeas (k : Option (Fin 2 → DyadicCell)) : MeasurableSet (E k) := by
    cases k
    · exact hD
    · exact measurableSet_b22RankedArcMask hD S Q width _
  have hSupport (k : Option (Fin 2 → DyadicCell)) (_ : k ∈ masks) : E k ⊆ D := by
    cases k
    · exact Set.Subset.rfl
    · exact Set.inter_subset_left
  have hSub (n : ℤ) (hn : n ∈ J) : use n ⊆ boxes ×ˢ (boxes ×ˢ masks) := by
    obtain ⟨hT, _⟩ := hMem n hn
    have hB := b22TargetBoxes_subset (hPos _ hT) (hM _ hT)
    have hA := b22ArcTargetCells_subset (S := S) (hQ _ hT)
    exact product_subset_product hB (product_subset_product hB (Finset.insertNone.monotone hA))
  have hSize (n : ℤ) (_ : n ∈ J) : (use n).card ≤ limit := by
    have hB := b22TargetBoxes_card_le M n.toNat
    have hA := b22ArcTargetCells_card_le S Q n.toNat
    simp only [use, card_product, card_insertNone]
    refine (Nat.mul_le_mul hB (Nat.mul_le_mul hB (Nat.add_le_add_right hA 1))).trans_eq ?_
    dsimp only [limit]
    ring
  have hSign (n : ℤ) (_ : n ∈ J) (k : (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) ×
      Option (Fin 2 → DyadicCell)) (_ : k ∈ use n) : ‖w n k‖ ≤ 1 := by
    unfold w
    cases k.2.2 <;> simp
  have hF (n : ℤ) (hn : n ∈ J) : F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => U k.1 x * V k.2.1 x) n := by
    obtain ⟨hT, hInt⟩ := hMem n hn
    rw [show F n = b22PhaseValue n.toNat u v lhs rhs from rfl,
      b22PhaseValue_eq_boxMaskCoefficients (hPos _ hT) (hM _ hT) hD (hDeep _ hT)
        hWidth hSmall (hQ _ hT) (hW _ hT) (hS _ hT)]
    simp only [use, w, E, b22PhaseMask, U, V, sum_product, sum_insertNone, Option.elim,
      b22BoxMaskCoefficient, one_mul, neg_one_mul, sum_neg_distrib, sub_eq_add_neg, hInt]
  have hL2 (k : (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) × Option (Fin 2 → DyadicCell))
      (_ : k ∈ boxes ×ˢ (boxes ×ˢ masks)) :
      MemLp ((E k.2.2).indicator fun x => U k.1 x * V k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    memLp_atomFourierProduct (hMeas _) _ _ _ _
  have hUc (C : Fin 4 → DyadicCell) : Continuous (U C) := by
    unfold U atomFourierSeries mode phase
    fun_prop
  have hVc (C : Fin 4 → DyadicCell) : Continuous (V C) := by
    unfold V atomFourierSeries mode phase
    fun_prop
  have hProd : IntervalIntegrable (D.indicator fun x =>
      (∑ C ∈ boxes, ‖U C x‖ ^ 2) * ∑ C ∈ boxes, ‖V C x‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      ((continuous_finsetSum _ (fun C _ => (hUc C).norm.pow 2)).mul
        (continuous_finsetSum _ (fun C _ => (hVc C).norm.pow 2))).integrableOn_Ioc.indicator hD
  have hEnergy := varyingMaskedBoxFourierEnergy_le_of_overlap J boxes boxes masks U V E D use limit overlap F w
    hSupport (b22PhaseMask_overlap_le D S Q width hWidth hSmall) hSub hSize hSign hF hL2 hProd
  rw [show (∑ n ∈ T, ‖b22PhaseValue n u v lhs rhs‖ ^ 2) = ∑ n ∈ J, ‖F n‖ ^ 2 by
    simp [J, F, sum_map, Nat.castEmbedding_apply]]
  exact hEnergy

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanActualBlockSizes

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The physical product cap gives the common long endpoint in a Type I slice. -/
def b22VaughanTypeOneLongUpper (cap aLo uLo : ℕ) : ℕ := cap / (aLo * uLo) + 1

/-- The numerical hypotheses of the Type I theorem on a nonempty pair
of short and auxiliary intervals. -/
theorem b22VaughanTypeOne_actual_sizes {X aLo aHi uLo uHi : ℕ}
    (hX : 1 ≤ X) (hA : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ))
    (hAHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU : 0 < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV : uHi ≤ (b22VaughanUniformCutoff X) ^ 2 + 1)
    (hNonempty : aLo * uLo ≤ 2 * X) :
    let M := aHi * uHi
    let N := b22VaughanTypeOneLongUpper (2 * X) aLo uLo
    (b22VaughanScale X) ^ 6 ≤ (↑(aLo * uLo) : ℝ) ∧
      1 ≤ M ∧ M ≤ 8 * X ∧ N ≤ 2 * X + 1 ∧
      (M : ℝ) ≤ 64 * (b22VaughanScale X) ^ 16 ∧
      (N : ℝ) ≤ 64 * (b22VaughanScale X) ^ 18 ∧
      (N : ℝ) * M ≤ 64 * (b22VaughanScale X) ^ 24 := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  let M := aHi * uHi
  let aU := aLo * uLo
  let N := b22VaughanTypeOneLongUpper (2 * X) aLo uLo
  have hs := b22VaughanScale_one_le hX
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha0 : 0 < aLo := by exact_mod_cast (pow_pos hs0 6).trans_le hA
  have hM1 : 1 ≤ M := Nat.mul_pos (ha0.trans_le ha) (hU.trans_le hu)
  have hLo : s ^ 6 ≤ (aU : ℝ) := by
    have hNat : aLo ≤ aU := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left aLo (show 1 ≤ uLo from hU)
    exact hA.trans (by exact_mod_cast hNat)
  have hM : M ≤ 4 * aU := calc
    _ ≤ (2 * aLo) * (2 * uLo) := Nat.mul_le_mul ha' hu'
    _ = _ := by unfold aU; ring
  have hMCap : M ≤ 8 * X := calc
    _ ≤ 4 * aU := hM
    _ ≤ 4 * (2 * X) := Nat.mul_le_mul_left _ hNonempty
    _ = _ := by ring
  have hNCap : N ≤ 2 * X + 1 :=
    Nat.succ_le_succ (Nat.div_le_self _ _)
  have hUHi : (uHi : ℝ) ≤ 2 * s ^ 4 := by
    have hVUpper : (V : ℝ) ≤ s ^ 2 := (b22VaughanUniformCutoff_scales hX).2.1
    have hV2 : (V : ℝ) ^ 2 ≤ s ^ 4 := calc
      _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVUpper 2
      _ = _ := by ring
    have hUH : (uHi : ℝ) ≤ (V : ℝ) ^ 2 + 1 := by exact_mod_cast hV
    have hs4 : 1 ≤ s ^ 4 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hs 4
    linarith only [hUH, hV2, hs4]
  have hMHigh : (M : ℝ) ≤ 64 * s ^ 16 := calc
    _ ≤ (3 * s ^ 8) * (2 * s ^ 4) := by
      unfold M
      rw [Nat.cast_mul]
      exact mul_le_mul hAHi hUHi (Nat.cast_nonneg _) (by positivity)
    _ = 6 * s ^ 12 := by ring
    _ ≤ 64 * s ^ 16 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hs (by decide : 12 ≤ 16)) (by positivity) (by norm_num)
  have hDiv : ((2 * X / aU : ℕ) : ℝ) ≤ 2 * s ^ 18 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hs0 6)
    calc
      _ ≤ ((2 * X / aU : ℕ) : ℝ) * (aU : ℝ) := mul_le_mul_of_nonneg_left hLo (Nat.cast_nonneg _)
      _ ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 * X) aU
      _ = _ := by rw [← b22VaughanScale_pow_twentyFour X]; unfold s; ring
  have hNHigh : (N : ℝ) ≤ 64 * s ^ 18 := by
    have hs18 : 1 ≤ s ^ 18 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hs 18
    have hN : (N : ℝ) = ((2 * X / aU : ℕ) : ℝ) + 1 := by simp only [N, aU, b22VaughanTypeOneLongUpper, Nat.cast_add, Nat.cast_one]
    linarith only [hN,hDiv,hs18]
  have hMass0 : N * aU ≤ 2 * X + aU := by
    change (2 * X / aU + 1) * aU ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hMassNat : N * M ≤ 16 * X := calc
    _ ≤ N * (4 * aU) := Nat.mul_le_mul_left _ hM
    _ = 4 * (N * aU) := by ring
    _ ≤ 4 * (2 * X + aU) := Nat.mul_le_mul_left _ hMass0
    _ ≤ 4 * (2 * X + 2 * X) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hNonempty _)
    _ = _ := by ring
  refine ⟨hLo, hM1, hMCap, hNCap, hMHigh, hNHigh, ?_⟩
  rw [b22VaughanScale_pow_twentyFour]
  have hMassR : (N : ℝ) * M ≤ 16 * (X : ℝ) := by exact_mod_cast hMassNat
  exact hMassR.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

/-- The numerical hypotheses of the fixed Type II estimate on a box with
positive lower factors and a nonempty physical product range. -/
theorem b22VaughanTypeTwo_actual_sizes {X aLo aHi uLo uHi vLo vHi : ℕ}
    (hX : 1 ≤ X) (hA : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ))
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU : b22VaughanUniformCutoff X < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV : b22VaughanUniformCutoff X < vLo) (hv : vLo ≤ vHi) (hv' : vHi ≤ 2 * vLo)
    (hNonempty : aLo * uLo * vLo ≤ 2 * X) :
    aHi ≤ 4 * X ∧ uHi ≤ 4 * X ∧ vHi ≤ 4 * X ∧
      (aHi : ℝ) * (uHi : ℝ) * (vHi : ℝ) ≤ 64 * (b22VaughanScale X) ^ 24 ∧
      (b22VaughanScale X) ^ 8 ≤ (aHi : ℝ) * (uHi : ℝ) ∧
      (b22VaughanScale X) ^ 8 ≤ (aHi : ℝ) * (vHi : ℝ) := by
  let s := b22VaughanScale X
  have hs := b22VaughanScale_one_le hX
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha0 : 1 ≤ aLo := by exact_mod_cast (pow_pos hs0 6).trans_le hA
  have hu0 : 1 ≤ uLo := (b22VaughanUniformCutoff_scales hX).1.trans hU.le
  have hv0 : 1 ≤ vLo := (b22VaughanUniformCutoff_scales hX).1.trans hV.le
  have hA0 : aLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left aLo hu0) hv0)
  have hU0 : uLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.one_mul, Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right uLo ha0) hv0)
  have hV0 : vLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.mul_one, Nat.one_mul] using Nat.mul_le_mul_right vLo (Nat.mul_le_mul ha0 hu0))
  have hMass : aHi * uHi * vHi ≤ 16 * X := calc
    _ ≤ (2 * aLo) * (2 * uLo) * (2 * vLo) := Nat.mul_le_mul (Nat.mul_le_mul ha' hu') hv'
    _ = 8 * (aLo * uLo * vLo) := by ring
    _ ≤ 8 * (2 * X) := Nat.mul_le_mul_left _ hNonempty
    _ = _ := by ring
  have hMassR : (aHi : ℝ) * uHi * vHi ≤ 16 * (X : ℝ) := by exact_mod_cast hMass
  have hVaughan : s ^ 2 < (↑(b22VaughanUniformCutoff X + 1) : ℝ) := (b22VaughanUniformCutoff_scales hX).2.2.1
  have hStep (w wHi : ℕ) (hw : b22VaughanUniformCutoff X < w) (hw' : w ≤ wHi) :
      s ^ 8 ≤ (aHi : ℝ) * (wHi : ℝ) := by
    have hRow : s ^ 2 ≤ (wHi : ℝ) := hVaughan.le.trans (by exact_mod_cast (Nat.succ_le_of_lt hw).trans hw')
    have hShort : s ^ 6 ≤ (aHi : ℝ) := hA.trans (by exact_mod_cast ha)
    calc
      _ = s ^ 6 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul hShort hRow (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, hStep uLo uHi hU hu, hStep vLo vHi hV hv⟩
  · exact ha'.trans ((Nat.mul_le_mul_left 2 hA0).trans_eq (by ring))
  · exact hu'.trans ((Nat.mul_le_mul_left 2 hU0).trans_eq (by ring))
  · exact hv'.trans ((Nat.mul_le_mul_left 2 hV0).trans_eq (by ring))
  · rw [b22VaughanScale_pow_twentyFour]
    exact hMassR.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanAtomReindex

open Finset

namespace B22PrimeDenseNonzeroProof

private theorem mem_b22VaughanAtomFilter {M m a d : ℕ} (A : Finset ℕ)
    (S D : DyadicCell) (C : DyadicCell × DyadicCell) :
    (⟨m, a, d⟩ : Atom) ∈ (b22BoxAtoms M ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A) ↔
      m ≤ M ∧ a ∈ m.divisors ∧ d ∈ a.divisors ∧ a ∈ A ∧
        a ∈ dyadicCell S ∧ m / a ∈ dyadicCell C.1 ∧ d ∈ dyadicCell D ∧ m ∈ dyadicCell C.2 := by
  simp only [b22BoxAtoms, b22AmbientAtoms, mem_filter, mem_sigma, mem_range, Nat.lt_succ_iff,
    b22AtomCoordinates, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Atom.physical, Atom.short, Atom.long, Atom.divisor]
  tauto

/-- Reorder the original atomic records by short factor, long cofactor and
Möbius divisor, preserving all four dyadic cells and the physical cutoff. -/
theorem sum_b22BoxAtoms_eq_shortLong {G : Type*} [AddCommMonoid G] (M : ℕ) (A : Finset ℕ)
    (S D : DyadicCell) (C : DyadicCell × DyadicCell) (w : ℕ → ℕ → ℕ → G)
    (hA : ∀ a ∈ A, 0 < a) :
    (∑ r ∈ (b22BoxAtoms M ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A), w r.short r.long r.divisor) =
      ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        ∑ p ∈ (Icc 1 (M / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2),
          ∑ d ∈ a.divisors.filter (fun d => d ∈ dyadicCell D), w a p d := by
  let P (a : ℕ) := (Icc 1 (M / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2)
  let F (a : ℕ) := a.divisors.filter (fun d => d ∈ dyadicCell D)
  let T : Finset Atom := (A.filter (fun a => a ∈ dyadicCell S)).sigma fun a => (P a).sigma fun _ => F a
  calc
    _ = ∑ t ∈ T, w t.1 t.2.1 t.2.2 := by
      refine sum_bij (fun r _ => (⟨r.short, r.long, r.divisor⟩ : Atom)) ?_ ?_ ?_ ?_
      · rintro ⟨m, a, d⟩ hr
        obtain ⟨hm, ha, hd, haA, haS, hpC, hdD, hmC⟩ := (mem_b22VaughanAtomFilter A S D C).1 hr
        obtain ⟨haDvd, hmNe⟩ := Nat.mem_divisors.mp ha
        have hma : a * (m / a) = m := Nat.mul_div_cancel' haDvd
        have hmPos := Nat.pos_of_ne_zero hmNe
        have hpPos := Nat.div_pos (Nat.le_of_dvd hmPos haDvd) (hA a haA)
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨haA, haS⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpPos, Nat.div_le_div_right hm⟩, hpC,
              by change a * (m / a) ∈ dyadicCell C.2; rwa [hma]⟩,
            mem_filter.mpr ⟨hd, hdD⟩⟩⟩
      · rintro ⟨m, a, d⟩ hr ⟨n, b, e⟩ hs heq
        have hShort : a = b := congrArg Atom.physical heq
        have hLong : m / a = n / b := congrArg Atom.short heq
        have hDiv : d = e := congrArg Atom.divisor heq
        subst b
        have ha := (Nat.mem_divisors.mp ((mem_b22VaughanAtomFilter A S D C).1 hr).2.1).1
        have hb := (Nat.mem_divisors.mp ((mem_b22VaughanAtomFilter A S D C).1 hs).2.1).1
        have hPhysical : m = n := (Nat.mul_div_cancel' ha).symm.trans
          ((congrArg (a * ·) hLong).trans (Nat.mul_div_cancel' hb))
        subst n
        subst e
        rfl
      · rintro ⟨a, p, d⟩ ht
        obtain ⟨ha, hRest⟩ := mem_sigma.mp ht
        obtain ⟨hp, hd⟩ := mem_sigma.mp hRest
        obtain ⟨haA, haS⟩ := mem_filter.mp ha
        obtain ⟨hp, hpC, hmC⟩ := mem_filter.mp hp
        obtain ⟨hd, hdD⟩ := mem_filter.mp hd
        obtain ⟨hpPos, hpM⟩ := mem_Icc.mp hp
        have haPos := hA a haA
        have hm : a * p ≤ M := by
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le haPos).mp hpM
        have hmNe := (Nat.mul_pos haPos hpPos).ne'
        have hLong : a * p / a = p := Nat.mul_div_cancel_left p haPos
        refine ⟨⟨a * p, a, d⟩, (mem_b22VaughanAtomFilter A S D C).2
          ⟨hm, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hmNe⟩, hd, haA, haS,
            by rwa [hLong], hdD, hmC⟩, ?_⟩
        change (⟨a, a * p / a, d⟩ : Atom) = ⟨a, p, d⟩
        rw [hLong]
      · intro _ _
        rfl
    _ = _ := by simp only [T, P, F, sum_sigma]

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanRowWeights

open Finset

namespace B22PrimeDenseNonzeroProof

/-- A product of two positive factors has at most as many presentations as
positive divisors, even when the two factors have separately restricted supports. -/
theorem card_productRows_le_divisorCount (A U : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u) (x : ℕ) :
    ((A ×ˢ U).filter fun r => r.1 * r.2 = x).card ≤ natDivisorCount x := by
  let R := (A ×ˢ U).filter fun r => r.1 * r.2 = x
  have hMap : Set.MapsTo Prod.fst (↑R : Set (ℕ × ℕ)) (↑x.divisors : Set ℕ) := by
    intro p hp
    obtain ⟨hp, hpEq⟩ := mem_filter.mp (show p ∈ R from hp)
    obtain ⟨ha, hu⟩ := mem_product.mp hp
    have hpos : 0 < x := hpEq ▸ Nat.mul_pos (hA _ ha) (hU _ hu)
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hpEq.symm⟩, hpos.ne'⟩
  have hInj : Set.InjOn Prod.fst (↑R : Set (ℕ × ℕ)) := by
    intro p hp r hr h
    obtain ⟨hp, hpEq⟩ := mem_filter.mp (show p ∈ R from hp)
    have hrEq := (mem_filter.mp (show r ∈ R from hr)).2
    have hmul : p.1 * p.2 = p.1 * r.2 := hpEq.trans (hrEq.symm.trans (by rw [h]))
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (hA _ (mem_product.mp hp).1) hmul)
  exact card_le_card_of_injOn Prod.fst hMap hInj

/-- Dividing each row weight by the divisor count pays all repeated products. -/
theorem sum_productRows_div_count_le {A U W : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hW : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ W)
    (f : ℕ → ℝ) (hf : ∀ x ∈ W, 0 ≤ f x) :
    (∑ a ∈ A, ∑ u ∈ U, f (a * u) / (natDivisorCount (a * u) : ℝ)) ≤ ∑ x ∈ W, f x := by
  let R := A ×ˢ U
  let product (r : ℕ × ℕ) := r.1 * r.2
  have hMaps : ∀ r ∈ R, product r ∈ W := by
    intro r hr
    obtain ⟨ha, hu⟩ := mem_product.mp hr
    exact hW _ ha _ hu
  calc
    _ = ∑ r ∈ R, f (product r) / (natDivisorCount (product r) : ℝ) := by
      simp only [R, product, sum_product]
    _ = ∑ x ∈ W, ∑ r ∈ R.filter (fun r => product r = x), f x / (natDivisorCount x : ℝ) := by
      rw [← sum_fiberwise_of_maps_to hMaps]
      refine sum_congr rfl fun x _ => sum_congr rfl fun r hr => ?_
      rw [(mem_filter.mp hr).2]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have hCard : ((R.filter fun r => product r = x).card : ℝ) ≤ (natDivisorCount x : ℝ) := by
        exact_mod_cast card_productRows_le_divisorCount A U hA hU x
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hCard (div_nonneg (hf _ hx) (Nat.cast_nonneg _))).trans ?_
      by_cases h0 : natDivisorCount x = 0
      · simpa [h0] using hf x hx
      · have hτ : (natDivisorCount x : ℝ) ≠ 0 := by exact_mod_cast h0
        calc
          _ = (f x * (natDivisorCount x : ℝ)) / (natDivisorCount x : ℝ) := by
            rw [← mul_div_assoc, mul_comm (natDivisorCount x : ℝ) (f x)]
          _ ≤ f x := by rw [mul_div_assoc, div_self hτ, mul_one]

/-- Cauchy–Schwarz with the same positive weight in the first norm and
in the denominator of the second norm. -/
theorem norm_sum_mul_sq_le_weighted {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, f i * g i‖ ^ 2 ≤
      (∑ i ∈ S, w i * ‖f i‖ ^ 2) * ∑ i ∈ S, ‖g i‖ ^ 2 / w i := by
  let F (i : ι) := Real.sqrt (w i) * ‖f i‖
  let G (i : ι) := ‖g i‖ / Real.sqrt (w i)
  have hFG (i : ι) (hi : i ∈ S) : F i * G i = ‖f i * g i‖ := by
    have hs : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.2 (hw i hi)).ne'
    rw [norm_mul]
    dsimp [F, G]
    field_simp
  have hF (i : ι) (hi : i ∈ S) : (F i) ^ 2 = w i * ‖f i‖ ^ 2 := by
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  have hG (i : ι) (hi : i ∈ S) : (G i) ^ 2 = ‖g i‖ ^ 2 / w i := by
    dsimp [G]
    rw [div_pow, Real.sq_sqrt (hw i hi).le]
  calc
    _ ≤ (∑ i ∈ S, ‖f i * g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ S, F i * G i) ^ 2 := by rw [sum_congr rfl hFG]
    _ ≤ (∑ i ∈ S, (F i) ^ 2) * ∑ i ∈ S, (G i) ^ 2 := sum_mul_sq_le_sq_mul_sq S F G
    _ = _ := by rw [sum_congr rfl hF, sum_congr rfl hG]

end B22PrimeDenseNonzeroProof

end
