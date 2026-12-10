import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.TwoLinearSieve
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.WeightTail
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmooth
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A1
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftTailU
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftTailTyp
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltSliceMainPeakCore
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltSliceMainPeakLower

-- Source: KcOmegaBeyondPbClt.SliceMainPeakSieve by whyself.
section
namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.Tail KcSatheShift.TailSieve
open scoped BigOperators Classical

def PairPSlice (X1 : ℝ) (h i : ℕ) (b : ℤ) (S E : ℕ → Prop) (d q : ℕ) : Prop :=
  1 ≤ d ∧ Nat.Prime q ∧ d.primeFactors.sup id ≤ q ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
    ArithmeticFunction.cardFactors d = i ∧ ¬ (Pb b ∣ d) ∧ S d ∧ E d ∧
    Nat.Prime (Int.toNat (b + ((Pb b ^ h * d : ℕ) : ℤ) * (q : ℤ)))

def NpairsSlice (X1 : ℝ) (h i : ℕ) (b : ℤ) (S E : ℕ → Prop) : ℕ :=
  (((Finset.range (Nat.floor X1 + 1)) ×ˢ (Finset.range (Nat.floor X1 + 1))).filter
    (fun dq : ℕ × ℕ => PairPSlice X1 h i b S E dq.1 dq.2)).card

def MxSlice (b' : ℤ) (x : ℝ) (i : ℕ) (S : ℕ → Prop) : ℝ :=
  ∑ d ∈ Finset.range (Nat.floor (x ^ (i : ℝ)) + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = i ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
    then wb false b' d / (d : ℝ) else 0

lemma rho_eq_rhoFn (d : ℕ) : rho d = rhoFn d := rfl

lemma Sb_mul_rho_pow {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {h d : ℕ}
    (hh : 1 ≤ h) (hd : d ≠ 0) (hndvd : ¬ (Pb b ∣ d)) :
    Sb b * rho (Pb b ^ h * d) = Sb (b * (Pb b : ℤ)) * rho d := by
  rw [rho_eq_rhoFn, rho_eq_rhoFn, rhoFn_mul_pow_Pb hb hbe hh hd hndvd, Sb_mul_Pb hb hbe]
  ring

set_option maxHeartbeats 800000 in
lemma count_le_slice {b : ℤ} (hb : b ≠ 0) (hbe : Even b) (X1 : ℝ) (hX1 : 1 < X1) (h i : ℕ)
    (S E : ℕ → Prop) (uu : ℝ) (Ksv : ℝ) (hKsv : 0 ≤ Ksv)
    (hsieve : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      ¬ (Pb b ∣ d) → Nat.Coprime d (Int.natAbs (b * (Pb b : ℤ))) →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + ((Pb b ^ h * d : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
        Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2)
    (hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) → 0 < Real.log (X1 / (d : ℝ)))
    (hE : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) → E d →
      uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))) :
    (NpairsSlice X1 h i b S E : ℝ) ≤
      Ksv / (Real.log X1) ^ 2 * X1 * ysum X1 i S (wb false (b * (Pb b : ℤ))) uu +
        2 * (((Finset.range (Nat.floor X1 + 1)).filter
          (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)))).card : ℝ) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hPpr := (Pb_spec hb).1
  have hPhpos : 0 < P ^ h := pow_pos hPpr.pos h
  have hbe' : Even b' := mul_Pb_even hbe
  set M := Nat.floor X1
  set Y : ℝ := X1 ^ (1 - 1 / ((i : ℝ) + 1))
  set L1 : ℝ := Real.log X1
  have hX1pos : 0 < X1 := by linarith only [hX1]
  have hL1 : 0 < L1 := Real.log_pos hX1
  let fib : ℕ → Finset ℕ := fun d =>
    (Finset.range (M + 1)).filter (fun q => PairPSlice X1 h i b S E d q)
  have hcard : NpairsSlice X1 h i b S E = ∑ d ∈ Finset.range (M + 1), (fib d).card := by
    unfold NpairsSlice
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
  let cond : ℕ → Prop := fun d => 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = i ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
  let term : ℕ → ℝ := fun d => wb false b' d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ)
  have hterm_nn : ∀ d, 0 ≤ term d := fun d =>
    div_nonneg (mul_nonneg (wb_nonneg false b' d) (sq_nonneg _)) (Nat.cast_nonneg d)
  have hfac_nn : 0 ≤ Ksv / L1 ^ 2 * X1 := by positivity
  have hper : ∀ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) ≤
      Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
        2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0) := by
    intro d _
    by_cases hne : (fib d).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      obtain ⟨hd1, hq0p, hsup, hdq, hΩ, hndvd, hS, hEd, _⟩ := (Finset.mem_filter.mp hq0).2
      have hdpow : (d : ℝ) ≤ (q0 : ℝ) ^ i := by
        have h1 := le_pow_cardFactors (by omega) hsup
        rw [hΩ] at h1
        exact_mod_cast h1
      have hdY : (d : ℝ) ≤ Y := le_rpow_of_pair hd1 hdpow hdq
      have hlg := hlogpos d hd1 hdY
      have hsupR : (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 :=
        le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) (Nat.cast_nonneg _)) hdq
      have hcond : cond d := ⟨hd1, hS, hΩ, hsupR, hE d hd1 hdY hEd⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
        ite_eq_left_of_eq_true _ _ (eq_true (show 1 ≤ d ∧ (d : ℝ) ≤ Y from ⟨hd1, hdY⟩))]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      by_cases hgood : Nat.Coprime d (Int.natAbs b')
      · have hwd : wb false b' d = rho d := by
          unfold wb
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hgood, hbe'.mul_right _⟩)]
          rfl
        have hsub : fib d ⊆ (Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
            Nat.Prime (Int.toNat (b + ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)))) := by
          intro q hq
          obtain ⟨_, _, hqp, _, hdq', _, _, _, _, hpp⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hqp, hpp⟩
          rw [le_div_iff₀ hdpos]
          linarith only [hdq', mul_comm (d : ℝ) (q : ℝ)]
        have h1 : ((fib d).card : ℝ) ≤ Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) (hsieve d hd1 hdY hndvd hgood)
        have heq : Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 =
            Ksv / L1 ^ 2 * X1 * term d := by
          have h1' := hlg.ne'
          have h2' := hdpos.ne'
          have h3' : Real.log X1 ≠ 0 := hL1.ne'
          simp only [term, hwd, L1]
          field_simp
        linarith only [h1, heq]
      · have hbad_full : ¬ (Nat.Coprime (P ^ h * d) (Int.natAbs b) ∧ Even (b * ((P ^ h * d : ℕ) : ℤ))) := by
          intro hc
          apply hgood
          rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
          exact ⟨(Nat.coprime_mul_iff_left.mp hc.1).2, (hPpr.coprime_iff_not_dvd.mpr hndvd).symm⟩
        have h2 : (fib d).card ≤ 2 := fiber_le_two (b := b) (σ := 1) (d := P ^ h * d)
          (Or.inl rfl) (Nat.mul_pos hPhpos hd1) hbad_full (fib d) (fun q hq => by
            obtain ⟨_, _, hqp, _, _, _, _, _, _, hpp⟩ := Finset.mem_filter.mp hq
            refine ⟨hqp, ?_⟩
            simpa only [one_mul] using hpp)
        have h2R : ((fib d).card : ℝ) ≤ 2 := by exact_mod_cast h2
        have hnn := mul_nonneg hfac_nn (hterm_nn d)
        linarith only [h2R, hnn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) := by
        split_ifs
        · exact mul_nonneg hfac_nn (hterm_nn d)
        · simp
      have h2 : 0 ≤ 2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith only [h1, h2]
  have hys : ysum X1 i S (wb false b') uu = ∑ d ∈ Finset.range (M + 1), (if cond d then term d else 0) := by
    simp only [ysum, cond, term, M]
  calc (NpairsSlice X1 h i b S E : ℝ)
      = ∑ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) := by rw [hcard]; push_cast; rfl
    _ ≤ ∑ d ∈ Finset.range (M + 1), (Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
        2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0)) := Finset.sum_le_sum hper
    _ = Ksv / L1 ^ 2 * X1 * ysum X1 i S (wb false b') uu +
        2 * (((Finset.range (M + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, hys]

def R'_of (b : ℤ) : ℝ := (R_of b + (pR (R_of b) : ℝ)) / 2

lemma R_of_lt_R'_of (b : ℤ) : R_of b < R'_of b := by
  unfold R'_of
  have := lt_pR (R_of b)
  linarith only [this]

lemma R'_of_pos (b : ℤ) : 0 < R'_of b := lt_trans (R_of_pos b) (R_of_lt_R'_of b)

set_option maxHeartbeats 1200000 in
theorem sieve_unif_slice (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K4 : ℝ, 1 ≤ K4 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ h i : ℕ, 1 ≤ h →
        (i : ℝ) ≤ R'_of b * (Real.log (Real.log x) - KcSatheShift.sb (b * (Pb b : ℤ))) →
      ∀ X1 u0 : ℝ, x ^ (1 / 2 : ℝ) ≤ X1 → X1 ≤ 3 * x →
        2 ≤ u0 → u0 ≤ (Real.log x) ^ (1 / 2 : ℝ) →
      ∀ S : ℕ → Prop,
        ((NpairsSlice X1 h i b S (fun _ => True) : ℝ) ≤
          20 * Sb (b * (Pb b : ℤ)) * X1 / (Real.log x) ^ 2 *
            (u0 ^ 2 * MxSlice (b * (Pb b : ℤ)) x i S +
              K4 * u0 ^ 2 * Real.exp (-u0) *
                ((Real.log (Real.log x) - KcSatheShift.sb (b * (Pb b : ℤ))) ^ i / (Nat.factorial i : ℝ))) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) ∧
        ((NpairsSlice X1 h i b S (fun d => X1 ^ (1 - 1 / u0) < (d : ℝ)) : ℝ) ≤
          20 * K4 * Sb (b * (Pb b : ℤ)) * X1 / (Real.log x) ^ 2 * u0 ^ 2 * Real.exp (-u0) *
            ((Real.log (Real.log x) - KcSatheShift.sb (b * (Pb b : ℤ))) ^ i / (Nat.factorial i : ℝ)) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hPpr := (Pb_spec hb).1
  set R' : ℝ := R'_of b with hR'def
  have hR' : 0 < R' := R'_of_pos b
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' :=
    RCond_dvd_mid (RCond_mul_Pb hb hbe)
  obtain ⟨K4, hK4, x0', hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'
  obtain ⟨X0, hX0⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 one_pos
  set A : ℝ := Real.log (max X0 2) with hA_def
  have hA : 0 < A := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 2 * A * (R' * Real.log L + 2) ≤ L := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * A * R') by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop (8 * A), Filter.eventually_ge_atTop 1] with L hL hL8 hL1
    have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_of_nonneg hlog_nn, id, Real.norm_of_nonneg (by linarith only [hL1])] at hL
    have h2 : 2 * A * R' * Real.log L ≤ L / 2 := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * A * R' by positivity)
      have heq : 2 * A * R' * (1 / (4 * A * R') * L) = L / 2 := by field_simp; ring
      linarith only [this, heq]
    linarith only [h2, hL8]
  obtain ⟨Lth, hLth⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 4))
  refine ⟨K4, hK4, max (max x0' (Int.natAbs b' : ℝ)) (Real.exp Lth), ?_⟩
  intro x hx h i hh hi_rm X1 u0 hX1lo hX1hi hu0lo hu0hi S
  have hx' : x0' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hbx : (Int.natAbs b' : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp Lth ≤ x := le_trans (le_max_right _ _) hx
  set L : ℝ := Real.log x with hLdef
  set L2 : ℝ := Real.log L with hL2def
  set m : ℝ := L2 - KcSatheShift.sb b' with hmdef
  set T : ℝ := m ^ i / (Nat.factorial i : ℝ) with hTdef
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLge : Lth ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
  obtain ⟨hLbig, hL4⟩ := hLth L hLge
  have hLpos : 0 < L := by linarith only [hL4]
  have hsb : 0 ≤ KcSatheShift.sb b' := sb_nonneg b'
  have hj_le : ((i + 1 : ℕ) : ℝ) ≤ R' * L2 + 2 := by
    have hm_le : m ≤ L2 := by rw [hmdef]; linarith only [hsb]
    have h1 : (i : ℝ) ≤ R' * L2 := hi_rm.trans (mul_le_mul_of_nonneg_left hm_le hR'.le)
    push_cast; linarith only [h1]
  have hX1pos : 0 < X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hX1lo
  have hL1ge : L / 2 ≤ Real.log X1 := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hX1lo
    rw [Real.log_rpow hxpos] at this
    linarith only [this]
  have hL1pos : 0 < Real.log X1 := by linarith only [hL1ge, hLpos]
  have hX1gt1 : 1 < X1 := by
    by_contra h1; push Not at h1
    have := Real.log_le_log hX1pos h1
    rw [Real.log_one] at this; linarith only [this, hL1pos]
  have hAj : A ≤ Real.log X1 / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : A * ((i : ℝ) + 1) ≤ A * (R' * L2 + 2) := by
      have : (i : ℝ) + 1 ≤ R' * L2 + 2 := by exact_mod_cast hj_le
      exact mul_le_mul_of_nonneg_left this hA.le
    linarith only [h1, hLbig, hL1ge]
  have hlogd : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      Real.log X1 / ((i : ℝ) + 1) ≤ Real.log (X1 / (d : ℝ)) := by
    intro d hd hdY
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := Real.log_le_log hdpos hdY
    rw [Real.log_rpow hX1pos] at h1
    rw [Real.log_div hX1pos.ne' hdpos.ne']
    have heq : Real.log X1 / ((i : ℝ) + 1) = Real.log X1 - (1 - 1 / ((i : ℝ) + 1)) * Real.log X1 := by
      field_simp; ring
    linarith only [h1, heq]
  have hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      0 < Real.log (X1 / (d : ℝ)) := fun d hd hdY => lt_of_lt_of_le hA (le_trans hAj (hlogd d hd hdY))
  have hsieve : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      ¬ (P ∣ d) → Nat.Coprime d (Int.natAbs b') →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + ((P ^ h * d : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (5 * Sb b') * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
    intro d hd hdY hndvd hcop
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlg := le_trans hAj (hlogd d hd hdY)
    have hXd : X0 ≤ X1 / (d : ℝ) := by
      have hmpos : 0 < max X0 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have := (Real.log_le_log_iff hmpos (div_pos hX1pos hdpos)).mp hlg
      exact le_trans (le_max_left _ _) this
    have hcop_full : Nat.Coprime (P ^ h * d) (Int.natAbs b) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right] at hcop
      exact Nat.coprime_mul_iff_left.mpr ⟨(coprime_Pb_natAbs hb).pow_left h, hcop.1⟩
    have hPhd_pos : 1 ≤ P ^ h * d := Nat.mul_pos (pow_pos hPpr.pos h) hd
    have hsev := hX0 (X1 / (d : ℝ)) hXd (P ^ h * d) b 1 hPhd_pos hb hcop_full
      (hbe.mul_right _) (Or.inl rfl)
    simp only [one_mul] at hsev
    have hSb_eq : (4 + 1) * ((2 * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ (P ^ h * d).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        (5 * Sb b') * rho d := by
      have h1 : (2 * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
          ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
          Sb b := rfl
      have h2 : (∏ p ∈ (P ^ h * d).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
          rho (P ^ h * d) := rfl
      rw [h1, h2]
      have h3 := Sb_mul_rho_pow hb hbe hh (by omega) hndvd
      linarith only [h3]
    have hsev' : (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + ((P ^ h * d : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
        ((4 + 1) * ((2 * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
          ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (P ^ h * d).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
      simpa only [mul_assoc] using hsev
    rwa [hSb_eq] at hsev'
  have hKsv_nn : 0 ≤ 5 * Sb b' := mul_nonneg (by norm_num) (Sb_nonneg b')
  have hfac_le : (5 * Sb b') / (Real.log X1) ^ 2 * X1 ≤ 20 * Sb b' * X1 / L ^ 2 := by
    have hsq : L ^ 2 / 4 ≤ (Real.log X1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL1ge 2
      linarith only [this]
    have hinv : 1 / (Real.log X1) ^ 2 ≤ 4 / L ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL1pos) (sq_pos_of_pos hLpos)]
      linarith only [hsq]
    have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 5 * Sb b' * X1 by positivity)
    have e1 : 5 * Sb b' * X1 * (1 / (Real.log X1) ^ 2) = 5 * Sb b' / (Real.log X1) ^ 2 * X1 := by ring
    have e2 : 5 * Sb b' * X1 * (4 / L ^ 2) = 20 * Sb b' * X1 / L ^ 2 := by ring
    linarith only [hmul, e1, e2]
  have htail_card : 2 * (((Finset.range (Nat.floor X1 + 1)).filter
      (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)))).card : ℝ) ≤
      2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
    have hsub : (Finset.range (Nat.floor X1 + 1)).filter
        (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1))) ⊆
        Finset.Icc 1 (Nat.floor (X1 ^ (1 - 1 / ((i : ℝ) + 1)))) := by
      intro d hd
      have hd' := (Finset.mem_filter.mp hd).2
      exact Finset.mem_Icc.mpr ⟨hd'.1, Nat.le_floor hd'.2⟩
    have hc1 : (((Finset.range (Nat.floor X1 + 1)).filter
        (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)))).card : ℝ) ≤
        X1 ^ (1 - 1 / ((i : ℝ) + 1)) := by
      have h1 : ((Finset.range (Nat.floor X1 + 1)).filter
          (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)))).card ≤
          Nat.floor (X1 ^ (1 - 1 / ((i : ℝ) + 1))) :=
        (Finset.card_le_card hsub).trans (by simp)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.rpow_nonneg hX1pos.le _))
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hpow_nn : 0 ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) := Real.rpow_nonneg hX1pos.le _
    nlinarith only [hc1, hi1, hpow_nn, hcast]
  obtain ⟨_, hWT2⟩ := hWT x hx' b' hb' hbx i hi_rm X1 u0 hX1lo hX1hi hu0lo hu0hi S 2 (Or.inr rfl)
  simp only [hbe', ↓reduceIte, add_zero] at hWT2
  obtain ⟨hWT_tail, hWT_full⟩ := hWT2 hdivR'
  constructor
  · have hE1 : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) → True →
        1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ)) := by
      intro d hd hdY _
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlg := hlogpos d hd hdY
      rw [le_div_iff₀ hlg, one_mul]
      exact Real.log_le_log (div_pos hX1pos (by linarith only [hd1])) (div_le_self hX1pos.le hd1)
    have hcnt := count_le_slice hb hbe X1 hX1gt1 h i S (fun _ => True) 1 (5 * Sb b') hKsv_nn
      hsieve hlogpos hE1
    have hys_nn : 0 ≤ ysum X1 i S (wb false b') 1 := ysum_nonneg _ _ _ _ _ (wb_nonneg false b')
    have hys_eq : ysum X1 i S (wb false b') 1 ≤
        u0 ^ 2 * MxSlice b' x i S + K4 * u0 ^ 2 * Real.exp (-u0) * T := by
      simpa only [ysum, MxSlice, wb, KcSatheShift.sb, hLdef, hL2def, hmdef, hTdef,
        Bool.false_eq_true, ↓reduceIte] using hWT_full
    have h1 := mul_le_mul_of_nonneg_right hfac_le hys_nn
    have h2 := mul_le_mul_of_nonneg_left hys_eq (show 0 ≤ 20 * Sb b' * X1 / L ^ 2 by
      have := Sb_nonneg b'; positivity)
    linarith only [hcnt, h1, h2, htail_card]
  · have hE2 : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
        X1 ^ (1 - 1 / u0) < (d : ℝ) → u0 ≤ Real.log X1 / Real.log (X1 / (d : ℝ)) := by
      intro d hd hdY hdgt
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hlg := hlogpos d hd hdY
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hX1pos _) hdgt
      rw [Real.log_rpow hX1pos] at h1
      rw [le_div_iff₀ hlg, Real.log_div hX1pos.ne' hdpos.ne']
      have hu0pos : 0 < u0 := by linarith only [hu0lo]
      have h2 : Real.log X1 - Real.log (d : ℝ) < (1 / u0) * Real.log X1 := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_left h2.le hu0pos.le
      have e : u0 * (1 / u0 * Real.log X1) = Real.log X1 := by field_simp
      linarith only [h3, e]
    have hcnt := count_le_slice hb hbe X1 hX1gt1 h i S (fun d => X1 ^ (1 - 1 / u0) < (d : ℝ)) u0
      (5 * Sb b') hKsv_nn hsieve hlogpos hE2
    have hys_nn : 0 ≤ ysum X1 i S (wb false b') u0 := ysum_nonneg _ _ _ _ _ (wb_nonneg false b')
    have hys_eq : ysum X1 i S (wb false b') u0 ≤ K4 * u0 ^ 2 * Real.exp (-u0) * T := by
      simpa only [ysum, wb, KcSatheShift.sb, hLdef, hL2def, hmdef, hTdef,
        Bool.false_eq_true, ↓reduceIte] using hWT_tail
    have h1 := mul_le_mul_of_nonneg_right hfac_le hys_nn
    have h2 := mul_le_mul_of_nonneg_left hys_eq (show 0 ≤ 20 * Sb b' * X1 / L ^ 2 by
      have := Sb_nonneg b'; positivity)
    have e : 20 * Sb b' * X1 / L ^ 2 * (K4 * u0 ^ 2 * Real.exp (-u0) * T) =
        20 * K4 * Sb b' * X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) * T := by ring
    linarith only [hcnt, h1, h2, e, htail_card]

def sliceM (b : ℤ) (h p : ℕ) : ℕ := shiftNat b p / Pb b ^ h
def sliceCofE (b : ℤ) (h p : ℕ) : ℕ := sliceM b h p / Pplus (sliceM b h p)

def GoodUSlice (lam0 : ℝ) (b : ℤ) (B k h p : ℕ) : Prop :=
  Nat.Coprime (sliceCofE b h p) (Int.natAbs (b * (Pb b : ℤ))) ∧
    ¬ (∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p) ∧
    ∀ t, t < k → ∃ u, blkA B k t ≤ u ∧ u ≤ blkB B k t ∧
      1 ≤ omegaI lam0 (b * (Pb b : ℤ)) u (sliceCofE b h p)

lemma slice_pair_spec {b : ℤ} (hb : b ≠ 0) {h i x p : ℕ} (hi : 1 ≤ i)
    (hp : p ∈ slicePset b h i x) :
    p ≤ x ∧ p.Prime ∧ Pb b ^ h * sliceM b h p = shiftNat b p ∧ ¬ (Pb b ∣ sliceM b h p) ∧
      ArithmeticFunction.cardFactors (sliceM b h p) = i + 1 ∧
      1 ≤ sliceCofE b h p ∧ (Pplus (sliceM b h p)).Prime ∧
      sliceCofE b h p * Pplus (sliceM b h p) = sliceM b h p ∧
      ¬ (Pb b ∣ sliceCofE b h p) ∧
      (∀ l ∈ (sliceCofE b h p).primeFactors, l ≤ Pplus (sliceM b h p)) ∧
      ArithmeticFunction.cardFactors (sliceCofE b h p) = i := by
  set P : ℕ := Pb b
  have hPpr := (Pb_spec hb).1
  have hPh0 : P ^ h ≠ 0 := pow_ne_zero h hPpr.ne_zero
  obtain ⟨hpx, hpp, hex, hΩn⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpx
  have hmul : P ^ h * sliceM b h p = shiftNat b p := Nat.mul_div_cancel' hex.1
  have hndvd : ¬ (P ∣ sliceM b h p) := (exactPow_iff_div hPpr.pos hex.1).mp hex
  have hm0 : sliceM b h p ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero P)
  have hΩPh : ArithmeticFunction.cardFactors (P ^ h) = h := by
    rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hPpr, mul_one]
  have hΩm : ArithmeticFunction.cardFactors (sliceM b h p) = i + 1 := by
    have h1 := ArithmeticFunction.cardFactors_mul hPh0 hm0
    rw [hmul, hΩPh, hΩn] at h1
    omega
  have hm2 : 2 ≤ sliceM b h p := by
    by_contra hlt
    have : sliceM b h p = 0 ∨ sliceM b h p = 1 := by omega
    rcases this with h0 | h1
    · exact hm0 h0
    · rw [h1, ArithmeticFunction.cardFactors_one] at hΩm; omega
  obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts (sliceM b h p) hm2
  have hndvd_e : ¬ (P ∣ sliceCofE b h p) := fun hPe =>
    hndvd (hPe.trans ⟨Pplus (sliceM b h p), heq.symm⟩)
  refine ⟨by omega, hpp, hmul, hndvd, hΩm, he1, hqp, heq, hndvd_e, ?_, ?_⟩
  · intro l hl
    exact le_trans (Finset.le_sup (f := id) hl) hsup
  · unfold sliceCofE; omega

lemma oterm_slice (R A c : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) + 2 →
    ∀ D X1 : ℝ, 0 < D → (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 → X1 ≤ 2 * (x : ℝ) / D →
      2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ c * ((x : ℝ) / D) * Real.log (x : ℝ) ^ (-A) := by
  obtain ⟨x0, hx0⟩ := oterm (2 * R + 4) A (c / 4) (by positivity) hA (by positivity)
  obtain ⟨x1, hx1⟩ := ev_log2_ge 1
  refine ⟨max (max x0 x1) 4, fun x hx j hj1 hjR D X1 hD hXlo hXhi => ?_⟩
  have hx0' : x0 ≤ x := by omega
  have hx1' : x1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL21 : 1 ≤ Real.log (Real.log (x : ℝ)) := hx1 x hx1'
  have hj2R : ((2 * j : ℕ) : ℝ) ≤ (2 * R + 4) * Real.log (Real.log (x : ℝ)) + 2 := by
    push_cast; nlinarith only [hjR, hL21]
  have hO := hx0 x hx0' (2 * j) (by omega) hj2R
  have hXpos : 0 < X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hXlo
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hinv_le : X1 ^ (-(1 / (j : ℝ))) ≤ (x : ℝ) ^ (-(1 / ((2 * j : ℕ) : ℝ))) := by
    have h1 : (x : ℝ) ^ (-(1 / ((2 * j : ℕ) : ℝ))) = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 / (j : ℝ))) := by
      rw [← Real.rpow_mul hxpos.le]
      congr 1; push_cast; field_simp
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hXlo
      (neg_nonpos.mpr (by positivity))
  have hXpow : X1 ^ (1 - 1 / (j : ℝ)) = X1 * X1 ^ (-(1 / (j : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
  have h2x_ge : (x : ℝ) ^ (1 - 1 / ((2 * j : ℕ) : ℝ)) ≤ (2 * (x : ℝ)) ^ (1 - 1 / ((2 * j : ℕ) : ℝ)) := by
    have hexp0 : 0 ≤ 1 - 1 / ((2 * j : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * j by omega)
    exact Real.rpow_le_rpow hxpos.le (by linarith only [hxpos]) hexp0
  have hxpow_eq : (x : ℝ) * (x : ℝ) ^ (-(1 / ((2 * j : ℕ) : ℝ))) =
      (x : ℝ) ^ (1 - 1 / ((2 * j : ℕ) : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  calc 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ))
      = 2 * (j : ℝ) * X1 * X1 ^ (-(1 / (j : ℝ))) := by rw [hXpow]; ring
    _ ≤ 2 * (j : ℝ) * (2 * (x : ℝ) / D) * (x : ℝ) ^ (-(1 / ((2 * j : ℕ) : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hXhi (by positivity)) hinv_le
          (Real.rpow_nonneg hXpos.le _) (by positivity)
    _ = (1 / D) * (2 * ((2 * j : ℕ) : ℝ) * ((x : ℝ) * (x : ℝ) ^ (-(1 / ((2 * j : ℕ) : ℝ))))) / 1 := by
        push_cast; ring
    _ = (1 / D) * (2 * ((2 * j : ℕ) : ℝ) * (x : ℝ) ^ (1 - 1 / ((2 * j : ℕ) : ℝ))) := by
        rw [hxpow_eq, div_one]
    _ ≤ (1 / D) * (2 * ((2 * j : ℕ) : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / ((2 * j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2x_ge (by positivity)) (by positivity)
    _ ≤ (1 / D) * ((c / 4) * (x : ℝ) * Real.log (x : ℝ) ^ (-A)) :=
        mul_le_mul_of_nonneg_left hO (by positivity)
    _ ≤ c * ((x : ℝ) / D) * Real.log (x : ℝ) ^ (-A) := by
        have hnn : 0 ≤ (x : ℝ) / D * Real.log (x : ℝ) ^ (-A) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg x) _)
        have e1 : 1 / D * (c / 4 * (x : ℝ) * Real.log (x : ℝ) ^ (-A)) =
            (c / 4) * ((x : ℝ) / D * Real.log (x : ℝ) ^ (-A)) := by ring
        have e2 : c * ((x : ℝ) / D) * Real.log (x : ℝ) ^ (-A) =
            c * ((x : ℝ) / D * Real.log (x : ℝ) ^ (-A)) := by ring
        rw [e1, e2]; nlinarith only [hc, hnn]

lemma ev_log_le_c_rpow (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → Real.log (x : ℝ) ≤ c * (x : ℝ) ^ α := by
  have h1 := (isLittleO_log_rpow_atTop hα).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h1.and (eventually_ge_atTop (3 : ℝ))))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨ho, hx3⟩ := hx0 x hx
  have hL0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hx3])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx3]) _)] at ho
  exact ho

lemma Hstar_eq_sieve (b' : ℤ) (x i : ℕ) :
    Sb b' * (x : ℝ) / Real.log (x : ℝ) ^ 2 *
      ((Real.log (Real.log (x : ℝ)) - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ)) =
      Hstar b' x i := by
  unfold Hstar mb; field_simp

lemma exists_small_lam {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 / 8 ∧
      K * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) ≤ c := by
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-(t / 4))) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun t : ℝ => t / 4) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
    have h3 : Tendsto (fun t : ℝ => (t / 4) ^ 2 * Real.exp (-(t / 4))) atTop (nhds 0) := h1.comp h2
    have h4 := h3.const_mul 16
    simp only [mul_zero] at h4
    refine h4.congr fun t => ?_
    ring
  have hev := (hlim.eventually (Metric.ball_mem_nhds 0 (div_pos hc hK))).and (eventually_ge_atTop (8 : ℝ))
  obtain ⟨t, ht_ball, ht8⟩ := hev.exists
  have ht0 : 0 < t := by linarith only [ht8]
  refine ⟨1 / t, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith only [ht8]
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht_ball
    have hinv : (1 / t)⁻¹ = t := by field_simp
    have hexp : -1 / (4 * (1 / t)) = -(t / 4) := by field_simp
    rw [hinv, hexp]
    have h1 := (lt_div_iff₀ hK).mp ht_ball
    linarith only [h1]

end

end KcBeyondPbClt.MainPeak

end
