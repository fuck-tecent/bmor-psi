import Mathlib
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaMertensSmooth
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.TailSieve
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp
import Conjectures.Goldbach.KcOmegaSatheShift.TailU
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakCore
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakLower

/-!
# Slice two-linear-forms sieve, prime-side tail bounds, and uniform `slicePset` asymptotic

Builds `sieve_unif_slice` on `b' = b * Pb b` by feeding `d_full = P^h * d` into
`KcOmegaTwoLinearSieve` and pairing with `KcOmegaWeightTail` at `X1 ∈ [x^(1/2), 3 x]`.
Then bounds the three prime-side bad sets (Cases 4, 3, 2) and combines with
`slice_W_asymp` to obtain the uniform main-peak asymptotic `slicePset_asymp`.
-/

namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.Tail KcSatheShift.TailSieve
open scoped BigOperators Classical

/-! ### 1. Slice two-linear-forms sieve (`sieve_unif_slice`) -/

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

/-! ### 2. Slice prime pairing, `oterm_slice`, and prime-side bad sets (Cases 4, 3, 2) -/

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

/-! #### Case (4): `p < η x` -/

set_option maxHeartbeats 1200000 in
lemma slice_U4 (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ))).card : ℝ) ≤
        (K * η + ε) * (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b with hR'def
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  refine ⟨160 * (K3 + K4), by linarith only [hK3, hK4], ?_⟩
  intro Hc hHc η hη hη4 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm_slice R (κ + 2) (ε * C2 / 2) hR (by positivity)
    (by have := C2_pos; positivity)
  obtain ⟨x4, hx4⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  obtain ⟨x5, hx5⟩ := ev_log_le_c_rpow (2 * η) (1 / 2) (by positivity) (by norm_num)
  obtain ⟨x6, hx6⟩ := ev_log_ge 4
  have hconst_lim : Tendsto (fun x : ℕ => (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 3))) atTop atTop := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (κ + 3) (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [Filter.tendsto_atTop]
    intro M
    have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (h1.and (eventually_ge_atTop (3 : ℝ)))).and (h2.eventually (eventually_ge_atTop M))
    filter_upwards [hev] with x ⟨⟨ho, hx3r⟩, hxM⟩
    simp only [Function.comp] at hxM
    have hxpos : 0 < (x : ℝ) := by linarith only [hx3r]
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith only [hx3r])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at ho
    have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hpow_pos : 0 < Real.log (x : ℝ) ^ (κ + 3) := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    by_cases hM0 : 0 ≤ M
    · have := mul_le_mul hxM ho hpow_pos.le (Real.rpow_nonneg hxpos.le _)
      linarith only [this, hsplit]
    · have hnp : M * Real.log (x : ℝ) ^ (κ + 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) hpow_pos.le
      linarith only [hnp, hxpos]
  obtain ⟨x7, hx7⟩ := eventually_atTop.mp (hconst_lim.eventually_ge_atTop
    (((Int.natAbs b : ℝ) + 1) / (ε * C2 / 2)))
  set Xmin : ℝ := max (max x0_s x0_m) (max ((Int.natAbs b : ℝ) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 (⌈Xmin⌉₊ + 1))), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  obtain ⟨_, hPh_fn⟩ := hx4 x hx4'
  have hL_le_η : Real.log (x : ℝ) ≤ (2 * η) * (x : ℝ) ^ (1 / 2 : ℝ) := hx5 x hx5'
  have hL4 : 4 ≤ Real.log (x : ℝ) := hx6 x hx6'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : (Int.natAbs b : ℝ) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hb'x : (Int.natAbs b' : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hLpos : 0 < L := by linarith only [hL4]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhL : (P : ℝ) ^ h ≤ L := by have h1 := hPh_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  have hb_le_ηx : (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith only [this]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set X1 : ℝ := 2 * η * (x : ℝ) / (P : ℝ) ^ h with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    rw [hX1def, le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    calc (x : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ h
        ≤ (x : ℝ) ^ (1 / 2 : ℝ) * L := mul_le_mul_of_nonneg_left hPhL (Real.rpow_nonneg hxpos.le _)
      _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * ((2 * η) * (x : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le_η (Real.rpow_nonneg hxpos.le _)
      _ = 2 * η * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * η * (x : ℝ) := by rw [hsplit]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    rw [hX1def]
    have h1 : 2 * η * (x : ℝ) / (P : ℝ) ^ h ≤ 2 * η * (x : ℝ) :=
      div_le_self (by positivity) hPh1
    nlinarith only [h1, hη4, hxpos]
  have hu0_hi : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL4
  have hsu1 := (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 2
    hX1_lo hX1_hi le_rfl hu0_hi (fun _ => True)).1
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' :=
    RCond_dvd_mid (RCond_mul_Pb hb hbe)
  have hD1 : (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (i : ℝ)) + 1)).filter
        (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)),
      if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i then wb false b' d / (d : ℝ) else 0) ≤
      K3 * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    have h1 := (hms (x : ℝ) hx_m b' hb' hb'x i
      (by simpa only [mb, KcSatheShift.sb] using hi_m)).2.2.2 hdivR'
    simpa only [hbe', ↓reduceIte, add_zero, wb, mb, KcSatheShift.sb, Bool.false_eq_true] using h1.1
  have hMx : MxSlice b' (x : ℝ) i (fun _ => True) ≤ K3 * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    have h1 := (Mx_le_D (x : ℝ) (by linarith only [hx4r]) i (wb false b') (wb_nonneg false b')).trans hD1
    refine le_trans (le_of_eq ?_) h1
    unfold MxSlice
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> rfl
  set S0 := (slicePset b h i x).filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ)) with hS0
  set S_sm := S0.filter (fun p : ℕ => p ≤ Int.natAbs b) with hSsm
  set S_gt := S0.filter (fun p : ℕ => Int.natAbs b < p) with hSgt
  have hcard_split : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + ((Int.natAbs b : ℝ) + 1) := by
    have hcov : S0 ⊆ S_gt ∪ S_sm := fun p hp => by
      by_cases h1 : Int.natAbs b < p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsm_card : S_sm.card ≤ Int.natAbs b + 1 := by
      have hsub : S_sm ⊆ Finset.range (Int.natAbs b + 1) := fun p hp => by
        rw [hSsm] at hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast (show S0.card ≤ S_gt.card + (Int.natAbs b + 1) by omega)
  have hSgt_le : (S_gt.card : ℝ) ≤ (NpairsSlice X1 h i b (fun _ => True) (fun _ => True) : ℝ) := by
    apply Nat.cast_le.mpr
    unfold NpairsSlice
    refine Finset.card_le_card_of_injOn (fun p => (sliceCofE b h p, Pplus (sliceM b h p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt : Int.natAbs b < p := hp1.2
      have hpη : (p : ℝ) < η * (x : ℝ) := hp0.2
      obtain ⟨_, hpp, hmulPh, _, _, he1, hqp, heq, hndvd_e, hle, hΩe⟩ :=
        slice_pair_spec hb hbox.2.1 hp0.1
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hmX1 : (sliceM b h p : ℝ) ≤ X1 := by
        rw [hX1def, le_div_iff₀ hPhpos]
        have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
        have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        linarith only [h1, h2, hpη, hb_le_ηx]
      have heqR : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) ≤ X1 := by
        have h1 : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) = (sliceM b h p : ℝ) := by
          exact_mod_cast heq
        linarith only [h1, hmX1]
      have he_le : sliceCofE b h p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith only [heqR, hq1, Nat.cast_nonneg (α := ℝ) (sliceCofE b h p)])
      have hq_le : Pplus (sliceM b h p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (sliceCofE b h p : ℝ) := by exact_mod_cast he1
        nlinarith only [heqR, he1R, Nat.cast_nonneg (α := ℝ) (Pplus (sliceM b h p))])
      have hz : b + ((P ^ h * sliceCofE b h p : ℕ) : ℤ) * (Pplus (sliceM b h p) : ℤ) = (p : ℤ) := by
        have h1 : (P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) = shiftNat b p := by
          rw [mul_assoc, heq, hmulPh]
        have h2 : (((P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) : ℕ) : ℤ) =
            ((shiftNat b p : ℕ) : ℤ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h2
        linarith only [h2, hsnZ]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only
      unfold PairPSlice
      refine ⟨⟨Nat.lt_succ_of_le he_le, Nat.lt_succ_of_le hq_le⟩, he1, hqp, Finset.sup_le hle,
        heqR, hΩe, hndvd_e, trivial, trivial, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, hmulp, _, _, _, _, heqp, _, _, _⟩ :=
        slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1.1).1
      obtain ⟨_, _, hmulq, _, _, _, _, heqq, _, _, _⟩ :=
        slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1.1).1
      simp only [Prod.mk.injEq] at hpq
      have hsn_eq : shiftNat b p = shiftNat b q := by
        rw [← hmulp, ← hmulq, ← heqp, ← heqq, hpq.1, hpq.2]
      exact shiftNat_injOn b hp1.2 hq1.2 hsn_eq
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hX1_le_2xh : X1 ≤ 2 * (x : ℝ) / (P : ℝ) ^ h := by
    rw [hX1def]
    exact div_le_div_of_nonneg_right (by nlinarith only [hη4, hxpos]) hPhpos.le
  have hO := hx3 x hx3' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo hX1_le_2xh
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hO2 : 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    calc 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))
        ≤ (ε * C2 / 2) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2)) := hO
      _ = (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hconst_le : ((Int.natAbs b : ℝ) + 1) ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h7 := hx7 x hx7'
    rw [div_le_iff₀ (show 0 < ε * C2 / 2 by have := C2_pos; positivity)] at h7
    have hL_pow_div : L ^ (-(κ + 3)) = L ^ (-(κ + 2)) / L := by
      rw [show -(κ + 3) = -(κ + 2) + -(1 : ℝ) by ring, Real.rpow_add hLpos,
        Real.rpow_neg hLpos.le 1, Real.rpow_one, div_eq_mul_inv]
    have hL_le_Ph : L ^ (-(κ + 2)) / L ≤ L ^ (-(κ + 2)) / (P : ℝ) ^ h :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hLpos.le _) hPhpos hPhL
    have hstep1 : (Int.natAbs b : ℝ) + 1 ≤
        (ε * C2 / 2) * (x : ℝ) * (L ^ (-(κ + 2)) / (P : ℝ) ^ h) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le_Ph (show 0 ≤ (ε * C2 / 2) * (x : ℝ) by
        have := C2_pos; positivity)
      rw [hL_pow_div] at h7
      linarith only [h7, hmul]
    have hstep2 : (ε * C2 / 2) * (x : ℝ) * (L ^ (-(κ + 2)) / (P : ℝ) ^ h) =
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
      rw [hκe]; ring
    exact (hstep1.trans_eq hstep2).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))
  set TT : ℝ := (L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ) with hTTdef
  have hm0 : 0 ≤ L2 - KcSatheShift.sb b' := by
    have : 0 ≤ (R / R') * L2 := by positivity
    exact this.trans (by simpa only [mb] using hm)
  have hTT0 : 0 ≤ TT := div_nonneg (pow_nonneg hm0 i) (by positivity)
  have hH_id : Sb b' * ((x : ℝ) / (P : ℝ) ^ h) / L ^ 2 * TT = Hstar b' x i / (P : ℝ) ^ h := by
    rw [hTTdef, hLdef, hL2def, ← Hstar_eq_sieve b' x i]; ring
  set OT : ℝ := max ((Int.natAbs b : ℝ) + 1)
    (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) with hOTdef
  have hOT2 : 2 * OT ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h1 : OT ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := max_le hconst_le hO2
    have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
      div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
    have hεH : 0 ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := mul_nonneg hε.le hH0
    linarith only [h1, hεH]
  have h1' : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + OT := by
    have : ((Int.natAbs b : ℝ) + 1) ≤ OT := le_max_left _ _
    linarith only [hcard_split, this]
  have h2' : (S_gt.card : ℝ) ≤ 20 * Sb b' * (2 * η * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
      (2 ^ 2 * MxSlice b' (x : ℝ) i (fun _ => True) + K4 * 2 ^ 2 * Real.exp (-2) * TT) + OT := by
    have hOT_r : 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) ≤ OT := le_max_right _ _
    have hXeq : X1 = 2 * η * ((x : ℝ) / (P : ℝ) ^ h) := by rw [hX1def]; ring
    have hsu1' : (NpairsSlice X1 h i b (fun _ => True) (fun _ => True) : ℝ) ≤
        20 * Sb b' * (2 * η * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
          (2 ^ 2 * MxSlice b' (x : ℝ) i (fun _ => True) + K4 * 2 ^ 2 * Real.exp (-2) * TT) +
          2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
      simpa only [hXeq, ← hLdef, ← hL2def, ← hTTdef] using hsu1
    linarith only [hSgt_le, hsu1', hOT_r]
  exact u4_arith h1' h2' (by simpa only [mb] using hMx) hH_id hOT2
    (Sb_nonneg b') (by positivity) hTT0 hη.le (by linarith only [hK3]) (by linarith only [hK4])

/-! #### Case (3): `p ≥ η x` and `P+(sliceM b h p) ≤ x ^ lam` -/

set_option maxHeartbeats 1200000 in
lemma slice_U3 (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ =>
          η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam)).card : ℝ) ≤
        (K * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b with hR'def
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  refine ⟨3 * K4, by linarith only [hK4], ?_⟩
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm_slice R (κ + 2) (ε * C2) hR (by positivity)
    (by have := C2_pos; positivity)
  have hpow_o := (isLittleO_log_rpow_rpow_atTop (κ + 2) hl0).bound
    (show (0 : ℝ) < ε * C2 / 2 by have := C2_pos; positivity)
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hpow_o.and (eventually_ge_atTop (1 : ℝ))))
  obtain ⟨x5, hx5⟩ := ev_log_ge ((1 / (4 * lam)) ^ 2)
  obtain ⟨x6, hx6⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  obtain ⟨x7, hx7⟩ := ev_log_le_c_rpow 1 (1 / 2) one_pos (by norm_num)
  set Xmin : ℝ := max x0_s (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 (⌈Xmin⌉₊ + 1))), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hLlam : (1 / (4 * lam)) ^ 2 ≤ Real.log (x : ℝ) := hx5 x hx5'
  obtain ⟨_, hPh_fn⟩ := hx6 x hx6'
  have hL_x12 : Real.log (x : ℝ) ≤ 1 * (x : ℝ) ^ (1 / 2 : ℝ) := hx7 x hx7'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_max_left _ _) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hb'x : (Int.natAbs b' : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hLpos : 0 < L := Real.log_pos (by linarith only [hx4r])
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith only [this]
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by nlinarith only [hηx, hη4, hxpos]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhL : (P : ℝ) ^ h ≤ L := by have h1 := hPh_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  have hPh_x12 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hPhL, hL_x12]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set X1 : ℝ := 2 * (x : ℝ) / (P : ℝ) ^ h with hX1def
  set u0 : ℝ := 1 / (4 * lam) with hu0def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    rw [hX1def, le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hPh_x12 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
    linarith only [h1, hsplit, hxpos]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    rw [hX1def]
    have : 2 * (x : ℝ) / (P : ℝ) ^ h ≤ 2 * (x : ℝ) := div_le_self (by positivity) hPh1
    linarith only [this, hxpos]
  have hX1pos : 0 < X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hX1_lo
  have hX1gt1 : 1 ≤ X1 := le_trans (Real.one_le_rpow (by linarith only [hx4r]) (by norm_num)) hX1_lo
  have hu0_lo : 2 ≤ u0 := by rw [hu0def, le_div_iff₀ (by positivity)]; linarith only [hl8]
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u0 = Real.sqrt (u0 ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLlam
  have hsu2 := (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 u0
    hX1_lo hX1_hi hu0_lo hu0_hi (fun _ => True)).2
  set S0 := (slicePset b h i x).filter (fun p : ℕ =>
    η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam) with hS0
  set SA := S0.filter (fun p : ℕ => (sliceM b h p : ℝ) ≤ X1 ^ (1 - 2 * lam)) with hSA
  set SB := S0.filter (fun p : ℕ => X1 ^ (1 - 2 * lam) < (sliceM b h p : ℝ)) with hSB
  have hcard : (S0.card : ℝ) ≤ (SA.card : ℝ) + (SB.card : ℝ) := by
    have hcov : S0 ⊆ SA ∪ SB := fun p hp => by
      by_cases h1 : (sliceM b h p : ℝ) ≤ X1 ^ (1 - 2 * lam)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, not_le.mp h1⟩)
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [h1, hηx])
  have hSA_card : (SA.card : ℝ) ≤ X1 ^ (1 - 2 * lam) := by
    have h1 : SA.card ≤ Nat.floor (X1 ^ (1 - 2 * lam)) := by
      have hcard' := Finset.card_le_card_of_injOn (s := SA)
        (t := Finset.Icc 1 (Nat.floor (X1 ^ (1 - 2 * lam)))) (sliceM b h) ?_ ?_
      · simpa using hcard'
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hndvd := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1).2.2.2.1
        have hm0 : sliceM b h p ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨Nat.one_le_iff_ne_zero.mpr hm0, Nat.le_floor hp'.2⟩
      · intro p hp q hq hpq
        have hp1 := (Finset.mem_filter.mp hp).1
        have hq1 := (Finset.mem_filter.mp hq).1
        have hmulp := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1).1).2.2.1
        have hmulq := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1).1).2.2.1
        exact shiftNat_injOn b (hS0_gt p hp1) (hS0_gt q hq1) (by rw [← hmulp, ← hmulq, hpq])
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.rpow_nonneg hX1pos.le _))
  have hSB_le : (SB.card : ℝ) ≤
      (NpairsSlice X1 h i b (fun _ => True) (fun d => X1 ^ (1 - 1 / u0) < (d : ℝ)) : ℝ) := by
    apply Nat.cast_le.mpr
    unfold NpairsSlice
    refine Finset.card_le_card_of_injOn (fun p => (sliceCofE b h p, Pplus (sliceM b h p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt := hS0_gt p hp1.1
      have hqlam : (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam := hp0.2.2
      obtain ⟨hpx, hpp, hmulPh, _, _, he1, hqp, heq, hndvd_e, hle, hΩe⟩ :=
        slice_pair_spec hb hbox.2.1 hp0.1
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hmX1 : (sliceM b h p : ℝ) ≤ X1 := by
        rw [hX1def, le_div_iff₀ hPhpos]
        have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
        have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
        linarith only [h1, h2, hpxR, hbx]
      have heqR : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) = (sliceM b h p : ℝ) := by
        exact_mod_cast heq
      have he_gt : X1 ^ (1 - 1 / u0) < (sliceCofE b h p : ℝ) := by
        have hx_le_X1sq : (x : ℝ) ^ lam ≤ X1 ^ (2 * lam) := by
          have h1 : (x : ℝ) ^ lam = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * lam) := by
            rw [← Real.rpow_mul hxpos.le]; congr 1; ring
          rw [h1]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX1_lo (by positivity)
        have hqX1 : (Pplus (sliceM b h p) : ℝ) ≤ X1 ^ (2 * lam) := hqlam.trans hx_le_X1sq
        have hu0eq : 1 - 1 / u0 = 1 - 4 * lam := by rw [hu0def]; field_simp
        have hprod : X1 ^ (1 - 4 * lam) * X1 ^ (2 * lam) = X1 ^ (1 - 2 * lam) := by
          rw [← Real.rpow_add hX1pos]; congr 1; ring
        have hmul1 : X1 ^ (1 - 1 / u0) * (Pplus (sliceM b h p) : ℝ) ≤ X1 ^ (1 - 2 * lam) := by
          rw [hu0eq]
          calc X1 ^ (1 - 4 * lam) * (Pplus (sliceM b h p) : ℝ)
              ≤ X1 ^ (1 - 4 * lam) * X1 ^ (2 * lam) :=
                mul_le_mul_of_nonneg_left hqX1 (Real.rpow_nonneg hX1pos.le _)
            _ = X1 ^ (1 - 2 * lam) := hprod
        have hqpos : (0 : ℝ) < (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.pos
        have : X1 ^ (1 - 1 / u0) * (Pplus (sliceM b h p) : ℝ) <
            (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) := by linarith only [hmul1, hp1.2, heqR]
        exact lt_of_mul_lt_mul_right this hqpos.le
      have he_le : sliceCofE b h p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith only [heqR, hmX1, hq1, Nat.cast_nonneg (α := ℝ) (sliceCofE b h p)])
      have hq_le : Pplus (sliceM b h p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (sliceCofE b h p : ℝ) := by exact_mod_cast he1
        nlinarith only [heqR, hmX1, he1R, Nat.cast_nonneg (α := ℝ) (Pplus (sliceM b h p))])
      have hz : b + ((P ^ h * sliceCofE b h p : ℕ) : ℤ) * (Pplus (sliceM b h p) : ℤ) = (p : ℤ) := by
        have h1 : (P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) = shiftNat b p := by
          rw [mul_assoc, heq, hmulPh]
        have h2 : (((P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) : ℕ) : ℤ) =
            ((shiftNat b p : ℕ) : ℤ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h2
        linarith only [h2, hsnZ]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only
      unfold PairPSlice
      refine ⟨⟨Nat.lt_succ_of_le he_le, Nat.lt_succ_of_le hq_le⟩, he1, hqp, Finset.sup_le hle,
        by linarith only [heqR, hmX1], hΩe, hndvd_e, trivial, he_gt, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, hmulp, _, _, _, _, heqp, _, _, _⟩ :=
        slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1.1).1
      obtain ⟨_, _, hmulq, _, _, _, _, heqq, _, _, _⟩ :=
        slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1.1).1
      simp only [Prod.mk.injEq] at hpq
      exact shiftNat_injOn b (hS0_gt p hp1.1) (hS0_gt q hq1.1)
        (by rw [← hmulp, ← hmulq, ← heqp, ← heqq, hpq.1, hpq.2])
  have hmain_eq : 20 * K4 * Sb b' * X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ)) =
      (5 / 2) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have hH := Hstar_eq_sieve b' x i
    have hu : u0 ^ 2 = lam⁻¹ ^ 2 / 16 := by rw [hu0def]; field_simp; ring
    have he : Real.exp (-u0) = Real.exp (-1 / (4 * lam)) := by rw [hu0def, neg_div]
    rw [← hH, hX1def, hu, he, ← hLdef, ← hL2def]; ring
  have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
    div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
  have hmain_le : (5 / 2) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) ≤
      (3 * K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have : 0 ≤ K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by
      positivity
    linarith only [this]
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hSA_err : X1 ^ (1 - 2 * lam) ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) := by
    obtain ⟨ho, _⟩ := hx4 x hx4'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at ho
    have hX1pow : X1 ^ (1 - 2 * lam) ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((x : ℝ) ^ lam)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hX1pos, Real.rpow_one, Real.rpow_neg hX1pos.le]
      have h1 : (x : ℝ) ^ lam ≤ X1 ^ (2 * lam) := by
        have : (x : ℝ) ^ lam = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * lam) := by
          rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        rw [this]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX1_lo (by positivity)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hxpos _) h1) hX1pos.le
    have hLinv : ((x : ℝ) ^ lam)⁻¹ ≤ (ε * C2 / 2) * L ^ (-(κ + 2)) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hxpos _)]
      have hLpow_pos : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
      rw [div_mul_eq_mul_div, one_le_div hLpow_pos]
      linarith only [ho]
    calc X1 ^ (1 - 2 * lam) ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((x : ℝ) ^ lam)⁻¹ := hX1pow
      _ ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((ε * C2 / 2) * L ^ (-(κ + 2))) :=
          mul_le_mul_of_nonneg_left hLinv (by positivity)
      _ = (ε / 2) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hO := hx3 x hx3' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo le_rfl
  have hO2 : 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) ≤
      (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) := by
    calc 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))
        ≤ (ε * C2) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2)) := hO
      _ = (ε / 2) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hgoal : (3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) * (Hstar b' x i / (P : ℝ) ^ h) =
      3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) +
        ε * (Hstar b' x i / (P : ℝ) ^ h) := by ring
  rw [hmain_eq] at hsu2
  linarith only [hcard, hSA_card, hSB_le, hsu2, hmain_le, hSA_err, hO2, hgoal]

/-! #### Case (2): `p ≥ η x` and `¬ GoodUSlice` (exponentially small, absorbed into `ε`) -/

set_option maxHeartbeats 1500000 in
lemma slice_U2 (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (k : ℕ) (hk : 1 ≤ k) :
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ =>
          η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice (lam0Of x) b (BOf x) k h p)).card : ℝ) ≤
        ε * (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b with hR'def
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hR'p : R' < Rp' := by have := lt_pR R'; rw [hRp'def]; linarith only [this]
  have h1m : 0 < 1 - R' / Rp' := by rw [sub_pos, div_lt_one (by linarith only [hR'0, hR'p])]; exact hR'p
  set γ : ℝ := min (1 / (40 * (k : ℝ))) (min (1 / 2) (1 - R' / Rp')) with hγdef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by norm_num) h1m)
  have hγ1 : γ ≤ 1 / (40 * (k : ℝ)) := min_le_left _ _
  have hγh : γ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ2 : γ ≤ 1 - R' / Rp' := le_trans (min_le_right _ _) (min_le_right _ _)
  set K2 : ℝ := 2880 * (k : ℝ) * (K3 + K4) with hK2def
  have hK2pos : 0 < K2 := by positivity
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := Vblk_tp_lower b' hb' k hk
  obtain ⟨x4, hx4⟩ := oterm_slice R (κ + 2) (ε * C2 / (2 * (k : ℝ))) hR (by positivity)
    (by have := C2_pos; positivity)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge (κ + 2) (8 / (ε * C2)) (by positivity)
    (by have := C2_pos; positivity)
  obtain ⟨x6, hx6⟩ := ev_log_ge ((1 / lam + 1) ^ 2)
  obtain ⟨x7, hx7⟩ := KOA2LFull.ev_log_log_le_sqrt_log R
  obtain ⟨x8, hx8⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  obtain ⟨x9, hx9⟩ := ev_log_le_c_rpow 1 (1 / 2) one_pos (by norm_num)
  obtain ⟨x10, hx10⟩ := ev_log2_ge (max 1 ((3 / γ) * Real.log (4 * K2 / ε + 1)))
  set Xmin : ℝ := max (max x0_s x0_m) (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 x8)))
    (max (max x9 x10) (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hx9' : x9 ≤ x := by omega
  have hx10' : x10 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx3 x hx3'
  obtain ⟨hL1, _, hexp_ge⟩ := hx5 x hx5'
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := hx6 x hx6'
  have hu0_bnd : R * Real.log (Real.log (x : ℝ)) + 2 ≤ Real.log (x : ℝ) ^ (1 / 2 : ℝ) := hx7 x hx7'
  obtain ⟨_, hPh_fn⟩ := hx8 x hx8'
  have hL_x12 : Real.log (x : ℝ) ≤ 1 * (x : ℝ) ^ (1 / 2 : ℝ) := hx9 x hx9'
  have hL2_g := hx10 x hx10'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hLpos : 0 < L := by linarith only [hL1]
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hb'x : (Int.natAbs b' : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith only [this]
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by nlinarith only [hηx, hη4, hxpos]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhL : (P : ℝ) ^ h ≤ L := by have h1 := hPh_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  have hPh_x12 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hPhL, hL_x12]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
    div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hxlam : (x : ℝ) ^ lam ≤ (x : ℝ) := by
    calc (x : ℝ) ^ lam ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4r]) (by linarith only [hl8])
      _ = (x : ℝ) := Real.rpow_one _
  set u0 : ℝ := 2 + γ * (i : ℝ) / 2 with hu0def
  have hu0_lo : 2 ≤ u0 := by
    have hnn : 0 ≤ γ * (i : ℝ) := by positivity
    linarith only [hu0def, hnn]
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : γ * (i : ℝ) ≤ (1 / 2) * (R * L2) :=
      mul_le_mul hγh hbox.2.2.2.2 (Nat.cast_nonneg _) (by norm_num)
    have hRL2 : 0 ≤ R * L2 := mul_nonneg hR.le (by linarith only [hL2])
    linarith only [hu0def, h1, hu0_bnd, hRL2]
  set X1 : ℝ := 2 * (x : ℝ) / (P : ℝ) ^ h with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    rw [hX1def, le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hPh_x12 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
    linarith only [h1, hsplit, hxpos]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    rw [hX1def]
    have : 2 * (x : ℝ) / (P : ℝ) ^ h ≤ 2 * (x : ℝ) := div_le_self (by positivity) hPh1
    linarith only [this, hxpos]
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' :=
    RCond_dvd_mid (RCond_mul_Pb hb hbe)
  have hMr : ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b')) →
      γ * (mb b' x + 2) ≤ ∑ p ∈ V, tpb b' p →
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (i : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i then wb false b' d / (d : ℝ) else 0) ≤
        K3 * Real.exp (-γ * (i : ℝ)) * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    intro V hV hsum
    have h1 := (hms (x : ℝ) hx_m b' hb' hb'x i
      (by simpa only [mb, KcSatheShift.sb] using hi_m)).2.2.2 hdivR'
    simpa only [hbe', ↓reduceIte, add_zero, wb, mb, KcSatheShift.sb, tpb, Bool.false_eq_true] using
      h1.2.2 γ hγ0 hγ2 V hV (by simpa only [mb, KcSatheShift.sb, tpb] using hsum)
  have hsu1 := fun S : ℕ → Prop =>
    (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 u0 hX1_lo hX1_hi hu0_lo hu0_hi S).1
  set S0 := (slicePset b h i x).filter (fun p : ℕ =>
    η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice lam0 b B k h p) with hS0
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [h1, hηx])
  set A1 := S0.filter (fun p : ℕ => ¬ Nat.Coprime (sliceCofE b h p) (Int.natAbs b'))
  set A3 := S0.filter (fun p : ℕ => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p)
  let Mi : ℕ → Finset ℕ := fun t =>
    S0.filter (fun p : ℕ => ∀ u, blkA B k t ≤ u → u ≤ blkB B k t → omegaI lam0 b' u (sliceCofE b h p) = 0)
  set A4 := (Finset.range k).biUnion Mi
  have hcover : S0 ⊆ A1 ∪ (A3 ∪ A4) := by
    intro p hp
    have hng : ¬ GoodUSlice lam0 b B k h p := (Finset.mem_filter.mp hp).2.2
    by_cases h1 : Nat.Coprime (sliceCofE b h p) (Int.natAbs b')
    · by_cases h3 : ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        have h4 : ¬ (∀ t, t < k → ∃ u, blkA B k t ≤ u ∧ u ≤ blkB B k t ∧
            1 ≤ omegaI lam0 b' u (sliceCofE b h p)) := fun h' => hng ⟨h1, h3, h'⟩
        push Not at h4
        obtain ⟨t, htk, ht⟩ := h4
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htk, Finset.mem_filter.mpr
          ⟨hp, fun u ha hc => by have := ht u ha hc; omega⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
  have hcard_split : (S0.card : ℝ) ≤ (A1.card : ℝ) + (A3.card : ℝ) +
      ∑ t ∈ Finset.range k, ((Mi t).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A3 A4
    have h3 : A4.card ≤ ∑ t ∈ Finset.range k, (Mi t).card := Finset.card_biUnion_le
    exact_mod_cast (show S0.card ≤ A1.card + A3.card + ∑ t ∈ Finset.range k, (Mi t).card by omega)
  have hA1 : (A1.card : ℝ) = 0 := by
    have hemp : A1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpgt := hS0_gt p hp'.1
      obtain ⟨_, hpp, hmulPh, _, _, _, _, heq, hndvd_e, _, _⟩ :=
        slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1
      apply hp'.2
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
      refine ⟨?_, ((Pb_spec hb).1.coprime_iff_not_dvd.mpr hndvd_e).symm⟩
      by_contra hnc
      obtain ⟨l, hl, hle, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hln : l ∣ shiftNat b p :=
        dvd_trans hle (dvd_trans ⟨Pplus (sliceM b h p), heq.symm⟩
          ⟨P ^ h, by rw [mul_comm]; exact hmulPh.symm⟩)
      have hlnZ : (l : ℤ) ∣ ((shiftNat b p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hln
      rw [(shiftNat_eq_of_gt hpgt).2.1] at hlnZ
      have hlp : l ∣ p := Int.natCast_dvd_natCast.mp (by simpa using dvd_add hlnZ (Int.natCast_dvd.mpr hlb))
      have hpeq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).mp hlp
      have hle_b : l ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hlb
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hA3_err : (A3.card : ℝ) ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have hexp2 : 2 ≤ Real.exp lam0 := by have := Real.add_one_le_exp lam0; linarith only [this, hlam4]
    have hY1 : 1 ≤ Nat.floor (Real.exp lam0) := Nat.le_floor (by push_cast; linarith only [hexp2])
    have hfl_ge : Real.exp lam0 / 2 ≤ (Nat.floor (Real.exp lam0) : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.exp lam0); linarith only [this, hexp2]
    have hc3 : (A3.card : ℝ) ≤ (Nat.floor X1 : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := by
      refine le_trans ?_ (bad_count (Nat.floor X1) _ hY1)
      apply Nat.cast_le.mpr
      refine Finset.card_le_card_of_injOn (sliceM b h) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpgt := hS0_gt p hp'.1
        obtain ⟨hpx, _, hmulPh, hndvd, _, _, _, _, _, _, _⟩ :=
          slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1
        obtain ⟨_, _, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
        have hm0 : sliceM b h p ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
        have hmX1 : (sliceM b h p : ℝ) ≤ X1 := by
          rw [hX1def, le_div_iff₀ hPhpos]
          have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
          have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
          have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
          linarith only [h1, h2, hpxR, hbx]
        obtain ⟨l, hl, hlY, hld⟩ := hp'.2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor hmX1), hm0, l, hl,
          (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
      · intro p hp q hq hpq
        have hp1 := (Finset.mem_filter.mp hp).1
        have hq1 := (Finset.mem_filter.mp hq).1
        have hmulp := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1).1).2.2.1
        have hmulq := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1).1).2.2.1
        exact shiftNat_injOn b (hS0_gt p hp1) (hS0_gt q hq1) (by rw [← hmulp, ← hmulq, hpq])
    have h1 : (A3.card : ℝ) ≤ 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp lam0 := by
      have hflX : (Nat.floor X1 : ℝ) ≤ 2 * ((x : ℝ) / (P : ℝ) ^ h) :=
        (Nat.floor_le (by positivity)).trans (by rw [hX1def]; ring_nf; exact le_rfl)
      calc (A3.card : ℝ) ≤ (Nat.floor X1 : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := hc3
        _ ≤ (2 * ((x : ℝ) / (P : ℝ) ^ h)) / (Real.exp lam0 / 2) :=
            div_le_div₀ (by positivity) hflX (by positivity) hfl_ge
        _ = 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp lam0 := by ring
    have h2 : 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp lam0 ≤
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) / (P : ℝ) ^ h) := by
      have hdiv : 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp lam0 ≤
          4 * ((x : ℝ) / (P : ℝ) ^ h) / (8 / (ε * C2) * L ^ (κ + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by have := C2_pos; positivity) hexp_ge
      have heq : 4 * ((x : ℝ) / (P : ℝ) ^ h) / (8 / (ε * C2) * L ^ (κ + 2)) =
          (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) / (P : ℝ) ^ h) := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
        have hCne : C2 ≠ 0 := C2_pos.ne'
        field_simp; ring
      linarith only [hdiv, heq]
    rw [hκe] at h2
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))
  set TT : ℝ := (L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ) with hTTdef
  have hm0 : 0 ≤ L2 - KcSatheShift.sb b' := by
    have : 0 ≤ (R / R') * L2 := by positivity
    exact this.trans (by simpa only [mb] using hm)
  have hTT0 : 0 ≤ TT := div_nonneg (pow_nonneg hm0 i) (by positivity)
  have hH_id : Sb b' * ((x : ℝ) / (P : ℝ) ^ h) / L ^ 2 * TT = Hstar b' x i / (P : ℝ) ^ h := by
    rw [hTTdef, hLdef, hL2def, ← Hstar_eq_sieve b' x i]; ring
  have hMi : ∀ t ∈ Finset.range k, ((Mi t).card : ℝ) ≤
      2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) +
        2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
    intro t ht
    have htk : t < k := Finset.mem_range.mp ht
    set V := Vblk lam0 b' B k t with hVdef
    have hV1 : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b') := by
      intro p hp
      obtain ⟨u, h1, h2, hpu⟩ := mem_Vblk lam0 b' B k t p hp
      obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith only [hlam4]) b' u p hpu
      have hu1 : 1 ≤ u := le_trans (by unfold blkA; omega) h1
      have huB : u ≤ B := le_trans h2 (blk_le B k t hk htk)
      have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ u : ℝ) * lam0) := (Finset.mem_filter.mp hpu).2.2.2.1
      exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple (hM u hu1 huB).le) hxlam, hpb⟩
    have hV2 : γ * (mb b' x + 2) ≤ ∑ p ∈ V, tpb b' p := by
      have hm2 : 0 ≤ mb b' x + 2 := by linarith only [hm0, show mb b' x = L2 - KcSatheShift.sb b' from rfl]
      exact le_trans (mul_le_mul_of_nonneg_right hγ1 hm2) (hVtp t htk)
    set Si : ℕ → Prop := fun e => ∀ p ∈ V, ¬ (p ∣ e)
    have hMrV := hMr V hV1 hV2
    have hsuV := hsu1 Si
    have hXeq : X1 = 2 * ((x : ℝ) / (P : ℝ) ^ h) := by rw [hX1def]; ring
    have hsuV' : (NpairsSlice X1 h i b Si (fun _ => True) : ℝ) ≤
        20 * Sb b' * (2 * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
          (u0 ^ 2 * MxSlice b' (x : ℝ) i Si + K4 * u0 ^ 2 * Real.exp (-u0) * TT) +
          2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
      simpa only [hXeq, ← hLdef, ← hL2def, ← hTTdef] using hsuV
    refine u2_arith ?_ hsuV' ?_ hH_id hu0def (by positivity)
      (Sb_nonneg b') (by positivity) hTT0 (by linarith only [hK3]) (by linarith only [hK4])
    · apply Nat.cast_le.mpr
      unfold NpairsSlice
      refine Finset.card_le_card_of_injOn (fun p => (sliceCofE b h p, Pplus (sliceM b h p))) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpgt := hS0_gt p hp'.1
        obtain ⟨hpx, hpp, hmulPh, _, _, he1, hqp, heq, hndvd_e, hle, hΩe⟩ :=
          slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1
        obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
        have hmX1 : (sliceM b h p : ℝ) ≤ X1 := by
          rw [hX1def, le_div_iff₀ hPhpos]
          have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
          have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
          have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
          linarith only [h1, h2, hpxR, hbx]
        have heqR : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) = (sliceM b h p : ℝ) := by
          exact_mod_cast heq
        have he_le : sliceCofE b h p ≤ Nat.floor X1 := Nat.le_floor (by
          have hq1 : (1 : ℝ) ≤ (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.one_lt.le
          nlinarith only [heqR, hmX1, hq1, Nat.cast_nonneg (α := ℝ) (sliceCofE b h p)])
        have hq_le : Pplus (sliceM b h p) ≤ Nat.floor X1 := Nat.le_floor (by
          have he1R : (1 : ℝ) ≤ (sliceCofE b h p : ℝ) := by exact_mod_cast he1
          nlinarith only [heqR, hmX1, he1R, Nat.cast_nonneg (α := ℝ) (Pplus (sliceM b h p))])
        have hz : b + ((P ^ h * sliceCofE b h p : ℕ) : ℤ) * (Pplus (sliceM b h p) : ℤ) = (p : ℤ) := by
          have h1 : (P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) = shiftNat b p := by
            rw [mul_assoc, heq, hmulPh]
          have h2 : (((P ^ h * sliceCofE b h p) * Pplus (sliceM b h p) : ℕ) : ℤ) =
              ((shiftNat b p : ℕ) : ℤ) := by exact_mod_cast h1
          rw [Nat.cast_mul] at h2
          linarith only [h2, hsnZ]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        dsimp only
        unfold PairPSlice
        refine ⟨⟨Nat.lt_succ_of_le he_le, Nat.lt_succ_of_le hq_le⟩, he1, hqp, Finset.sup_le hle,
          by linarith only [heqR, hmX1], hΩe, hndvd_e,
          not_dvd_of_miss lam0 b' B k t (sliceCofE b h p) he1 hp'.2, trivial, ?_⟩
        rw [hz, Int.toNat_natCast]; exact hpp
      · intro p hp q hq hpq
        have hp1 := (Finset.mem_filter.mp hp).1
        have hq1 := (Finset.mem_filter.mp hq).1
        obtain ⟨_, _, hmulp, _, _, _, _, heqp, _, _, _⟩ :=
          slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1).1
        obtain ⟨_, _, hmulq, _, _, _, _, heqq, _, _, _⟩ :=
          slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1).1
        simp only [Prod.mk.injEq] at hpq
        exact shiftNat_injOn b (hS0_gt p hp1) (hS0_gt q hq1)
          (by rw [← hmulp, ← hmulq, ← heqp, ← heqq, hpq.1, hpq.2])
    · refine le_trans (le_of_eq ?_)
        ((Mx_le_Mr (x : ℝ) (by linarith only [hx4r]) i (wb false b')
          (wb_nonneg false b') Si V (fun _ _ hd => hd)).trans (by simpa only [mb] using hMrV))
      unfold MxSlice
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> rfl
  have hsumMi : ∑ t ∈ Finset.range k, ((Mi t).card : ℝ) ≤
      K2 * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) +
        (k : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := by
    calc ∑ t ∈ Finset.range k, ((Mi t).card : ℝ)
        ≤ ∑ _t ∈ Finset.range k, (2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) *
            (Hstar b' x i / (P : ℝ) ^ h) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hMi
      _ = (k : ℝ) * (2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) *
            (Hstar b' x i / (P : ℝ) ^ h) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by rw [hK2def]; ring
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hO := hx4 x hx4' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo le_rfl
  have hOk : (k : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h1 := mul_le_mul_of_nonneg_left hO hkpos.le
    have heq : (k : ℝ) * ((ε * C2 / (2 * (k : ℝ))) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2))) =
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
      rw [hκe]; field_simp; ring
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))
  have hK2exp : K2 * Real.exp (-γ * (i : ℝ) / 3) ≤ ε / 4 := by
    have hL2g : (3 / γ) * Real.log (4 * K2 / ε + 1) ≤ L2 := le_trans (le_max_right _ _) hL2_g
    have hi_ge_L2 : L2 ≤ (i : ℝ) := by
      have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
      have hL20 : 0 ≤ L2 := by linarith only [le_trans (le_max_left _ _) hL2_g]
      nlinarith only [hbox.2.2.2.1, hP3R, hL20]
    have hlog_le : Real.log (4 * K2 / ε + 1) ≤ γ * (i : ℝ) / 3 := by
      have h1 : (3 / γ) * Real.log (4 * K2 / ε + 1) ≤ (i : ℝ) := hL2g.trans hi_ge_L2
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / 3 by positivity)
      have e : γ / 3 * (3 / γ * Real.log (4 * K2 / ε + 1)) = Real.log (4 * K2 / ε + 1) := by field_simp
      rw [e] at h2; linarith only [h2]
    have hexp_le : Real.exp (-γ * (i : ℝ) / 3) ≤ (4 * K2 / ε + 1)⁻¹ := by
      rw [show -γ * (i : ℝ) / 3 = -(γ * (i : ℝ) / 3) by ring, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      calc 4 * K2 / ε + 1 = Real.exp (Real.log (4 * K2 / ε + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (γ * (i : ℝ) / 3) := Real.exp_le_exp.mpr hlog_le
    have hinv_le : (4 * K2 / ε + 1)⁻¹ ≤ ε / (4 * K2) := by
      rw [show ε / (4 * K2) = (4 * K2 / ε)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith only)
    calc K2 * Real.exp (-γ * (i : ℝ) / 3)
        ≤ K2 * (ε / (4 * K2)) := mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) hK2pos.le
      _ = ε / 4 := by field_simp
  have hMi_exp : K2 * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) :=
    mul_le_mul_of_nonneg_right hK2exp hH0
  have hεH : 0 ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := mul_nonneg hε.le hH0
  linarith only [hcard_split, hA1, hA3_err, hsumMi, hOk, hMi_exp, hεH]

/-! ### 3. Prime-side upper-difference bound and uniform `slicePset_asymp` -/

set_option maxHeartbeats 1200000 in
theorem slice_U_bound (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      ((slicePset b h i x).card : ℝ) ≤
        (∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) +
        (K * η + K * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  obtain ⟨K4, hK4, H4⟩ := slice_U4 b hb hbe
  obtain ⟨K3, hK3, H3⟩ := slice_U3 b hb hbe
  refine ⟨K3 + K4, by linarith only [hK3, hK4], ?_⟩
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x2, G2⟩ := slice_U2 b hb hbe k hk Hc hHc η hη hη4 lam hl0 hl8 (ε / 3) (by positivity)
  obtain ⟨x3, G3⟩ := H3 Hc hHc η hη hη4 lam hl0 hl8 (ε / 3) (by positivity)
  obtain ⟨x4, G4⟩ := H4 Hc hHc η hη hη4 (ε / 3) (by positivity)
  obtain ⟨x5, hx5⟩ := Vblk_tp_lower b' hb' k hk
  obtain ⟨x6, hx6⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x7, hx7⟩ := Hstar_lower b' (R_of b) (R_of_pos b)
  obtain ⟨x8, hx8⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x9, hx9⟩ := KOA2LFull.ev_rpow_ge ((P : ℝ) + 1) lam hl0
  refine ⟨max (max (max x2 x3) (max x4 x5)) (max (max x6 x7) (max x8 (max x9 4))), ?_⟩
  intro x hx h i hbox
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hx9' : x9 ≤ x := by omega
  obtain ⟨hlam4, h4kB, _⟩ := hx5 x hx5'
  have hLb := hx6 x hx6'
  have c2 := G2 x hx2' h i hbox
  have c3 := G3 x hx3' h i hbox
  have c4 := G4 x hx4' h i hbox
  set H := Hstar b' x i / (P : ℝ) ^ h with hHdef
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  set L := Real.log (x : ℝ) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hkB : k ≤ B := by omega
  have hmark : Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) < (x : ℝ) ^ lam := hM B (by omega) le_rfl
  obtain ⟨_, _, hexpP⟩ := hx8 x hx8'
  have hP_lam0 : (P : ℝ) ≤ Real.exp lam0 := by rw [Real.rpow_zero, mul_one] at hexpP; linarith only [hexpP]
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith only) (hx9 x hx9')
  have hx1_lam : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) hl0.le
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h1 := hHl i hbox.2.1 hbox.2.2.2.2
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * L ^ (-(R_of b * Real.log (2 * R_of b + 1)) - 2) := by
      have := C2_pos; have := Real.rpow_nonneg (by linarith only [hL1]) (-(R_of b * Real.log (2 * R_of b + 1)) - 2)
      positivity
    exact div_nonneg (hlow.trans h1) hPhpos.le
  set Ps := slicePset b h i x with hPs
  set G1 := Ps.filter (fun p : ℕ => p ∈ primesI η x ∧ (x : ℝ) ^ lam < (Pplus (sliceM b h p) : ℝ) ∧
    GoodUSlice lam0 b B k h p) with hG1
  set b2 := Ps.filter (fun p : ℕ => η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice lam0 b B k h p)
  set b3 := Ps.filter (fun p : ℕ => η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam)
  set b4 := Ps.filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ))
  have hcover : Ps ⊆ G1 ∪ (b2 ∪ (b3 ∪ b4)) := by
    intro p hp
    by_cases h4 : (p : ℝ) < η * (x : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h4⟩)))
    · push Not at h4
      by_cases hg : GoodUSlice lam0 b B k h p
      · by_cases hq : (x : ℝ) ^ lam < (Pplus (sliceM b h p) : ℝ)
        · obtain ⟨hpx, hpp, _⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hp, Finset.mem_filter.mpr ⟨hpx, hpp, h4⟩, hq, hg⟩)
        · push Not at hq
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hq⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hg⟩))
  have hcard : (Ps.card : ℝ) ≤ G1.card + b2.card + b3.card + b4.card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le b2 (b3 ∪ b4)
    have h3 := Finset.card_union_le b3 b4
    exact_mod_cast (show Ps.card ≤ G1.card + b2.card + b3.card + b4.card by omega)
  have hW1 : ∀ p ∈ G1, WSlice lam lam0 b B k h i x (shiftNat b p) = 1 := by
    intro p hp
    obtain ⟨hpP, _, hqlam, hcop, hfl, hhit⟩ := Finset.mem_filter.mp hp
    have hex : ExactPow P h (shiftNat b p) := (Finset.mem_filter.mp hpP).2.2.1
    obtain ⟨_, _, _, _, _, he1, hqp, heq, _, hle, hΩ⟩ := slice_pair_spec hb hbox.2.1 hpP
    rw [WSlice_eq_Wfun hb (by linarith only [hlam4]) hP_lam0 hP_xlam hx1_lam,
      ite_eq_left_of_eq_true _ _ (eq_true hex)]
    change Wfun false lam lam0 b' B k i x (sliceM b h p) = 1
    rw [← heq]
    have hgap : ∀ t, t + 1 < k → blkB B k t + 3 ≤ blkA B k (t + 1) := by
      intro t _
      have hw : 3 ≤ B / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      unfold blkA blkB
      have : (t + 1) * (B / k) = t * (B / k) + B / k := by ring
      omega
    have hhit' : ∀ t, t < k → ∃ u ∈ Hn lam0 b' B (sliceCofE b h p), blkA B k t ≤ u ∧ u ≤ blkB B k t := by
      intro t ht
      obtain ⟨u, h1, h2, h3⟩ := hhit t ht
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h3⟩, h1, h2⟩
      · unfold blkA at h1; omega
      · exact le_trans h2 (blk_le B k t hk ht)
    have htyp := typical_of_blocks lam0 b' B (sliceCofE b h p) k (blkA B k) (blkB B k) hgap hhit'
    apply Wfun_eq_one false lam lam0 b' B k i x (sliceCofE b h p) (Pplus (sliceM b h p)) hb'
      (by linarith only [hlam4]) hk hkB hmark hqp hqlam (by omega) hle hΩ hcop
    · intro hf; cases hf
    · intro l ⟨u, _, _, hl⟩ hl2
      apply hfl
      have hlp : l.Prime := (Finset.mem_filter.mp hl).2.1
      have hlo : Real.exp (((2 : ℕ) ^ (u - 1) : ℝ) * lam0) < (l : ℝ) := (Finset.mem_filter.mp hl).2.2.1
      have hge : Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ (u - 1) : ℝ) * lam0) :=
        exp_le_mark lam0 (by linarith only [hlam4]) (u - 1)
      refine ⟨l, hlp, lt_of_le_of_lt hge hlo, ?_⟩
      rw [← heq]; exact Dvd.dvd.mul_right hl2 _
    · intro t ht; exact (htyp t (Finset.mem_range.mp ht)).1
  have hG1W : (G1.card : ℝ) ≤ ∑ p ∈ primesI η x, WSlice lam lam0 b B k h i x (shiftNat b p) := by
    have hsubI : G1 ⊆ primesI η x := fun p hp => (Finset.mem_filter.mp hp).2.1
    calc (G1.card : ℝ) = ∑ p ∈ G1, WSlice lam lam0 b B k h i x (shiftNat b p) := by
          rw [Finset.sum_congr rfl hW1]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubI
          (fun _ _ _ => WSlice_nonneg _ _ _ _ _ _ _ _ _)
  set d := lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) with hd
  have hd0 : 0 ≤ d := by positivity
  have e3 : K3 * d * H ≤ (K3 + K4) * d * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK4]) hd0) hH0
  have e4 : K4 * η * H ≤ (K3 + K4) * η * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK3]) hη.le) hH0
  have c3' : (b3.card : ℝ) ≤ K3 * d * H + (ε / 3) * H := by
    have : (K3 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε / 3) * H = K3 * d * H + (ε / 3) * H := by
      rw [hd]; ring
    linarith only [c3, this]
  have c4' : (b4.card : ℝ) ≤ K4 * η * H + (ε / 3) * H := by
    have : (K4 * η + ε / 3) * H = K4 * η * H + (ε / 3) * H := by ring
    linarith only [c4, this]
  have hgoal : ((K3 + K4) * η + (K3 + K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) * H =
      (K3 + K4) * η * H + (K3 + K4) * d * H + ε * H := by rw [hd]; ring
  linarith only [hcard, hG1W, c2, c3', c4', e3, e4, hgoal]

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

set_option maxHeartbeats 1000000 in
theorem slicePset_asymp (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (Hc : ℝ) (hHc : 0 ≤ Hc) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      |((slicePset b h i x).card : ℝ) -
        Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        δ * (Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨k, hk, KW, hKW, hW⟩ := slice_W_asymp b hb hbe
  obtain ⟨KU, hKU, hU⟩ := slice_U_bound b hb hbe k hk
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  set Ktot : ℝ := KW + KU + K1 with hKtot
  have hKtot_pos : 0 < Ktot := by linarith only [hKW, hKU, hK1]
  set δ' : ℝ := δ / K1 with hδ'
  have hδ'pos : 0 < δ' := by positivity
  set η : ℝ := min (1 / 4) (δ' / (5 * Ktot)) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_bd : Ktot * η ≤ δ' / 5 := by
    have h1 : η ≤ δ' / (5 * Ktot) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hKtot_pos.le
    have e : Ktot * (δ' / (5 * Ktot)) = δ' / 5 := by field_simp
    linarith only [h2, e]
  obtain ⟨lam, hl0, hl8, hlam_bd⟩ := exists_small_lam hKtot_pos (show 0 < δ' / 5 by positivity)
  set ε : ℝ := δ' / 5 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨x1, hx1⟩ := hW Hc hHc η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x2, hx2⟩ := hU Hc hHc η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x3, hx3⟩ := sb_small b' ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R; exact div_pos (by linarith only [this]) (by linarith only [hR, this]))
  obtain ⟨x4, hx4⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x6, hx6⟩ := KOA2LFull.ev_rpow_ge ((P : ℝ) + 1) lam hl0
  obtain ⟨x7, hx7⟩ := Hstar_lower b' R hR
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 4)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hWe := hx1 x hx1' h i hbox
  have hUe := hx2 x hx2' h i hbox
  obtain ⟨hL2, hsb⟩ := hx3 x hx3'
  have hLb := hx4 x hx4'
  have hL1 : 1 ≤ Real.log (x : ℝ) := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  obtain ⟨_, hlam04, hexpP⟩ := hx5 x hx5'
  have hP_lam0 : (P : ℝ) ≤ Real.exp (lam0Of x) := by
    rw [Real.rpow_zero, mul_one] at hexpP; linarith only [hexpP]
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith only) (hx6 x hx6')
  have hx1_lam : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) hl0.le
  have hM : MarksBelow lam (lam0Of x) x (BOf x) :=
    marks_below lam x hL1 hxpos (small_pow5 lam (Real.log (x : ℝ)) hl0 hL1 hLlam)
  have hloW : (∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) ≤
      ((slicePset b h i x).card : ℝ) :=
    sum_WSlice_le_slicePset hb (by linarith only [hlam04]) hk hP_lam0 hP_xlam hx1_lam hM
  obtain ⟨hm, hαR⟩ := alpha_le_Rq b' R hR false hL2 hsb hbox.2.2.2.2
  have hα0 : 0 ≤ (i : ℝ) / mb b' x := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨hEb, -⟩ := hE' false b' hb' hRC
  obtain ⟨-, hAlo, hAhi⟩ := hEb ((i : ℝ) / mb b' x) hα0 hαR
  set A := Afun false b' ((i : ℝ) / mb b' x) with hAdef
  set H := Hstar b' x i / (P : ℝ) ^ h with hHdef
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h1 := hHl i hbox.2.1 hbox.2.2.2.2
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := by
      have := C2_pos; have := Real.rpow_nonneg (by linarith only [hL1]) (-(R * Real.log (2 * R + 1)) - 2)
      positivity
    exact div_nonneg (hlow.trans h1) hPhpos.le
  have hδ'_le : δ' ≤ δ * A := by
    have h1 := mul_le_mul_of_nonneg_left hAlo hδ.le
    have e : δ * (1 / K1) = δ' := by rw [hδ']; ring
    linarith only [h1, e]
  have hlam1_le : KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤
      Ktot * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) := by
    have h1 : lam⁻¹ ≤ lam⁻¹ ^ 2 := by
      have hge1 : 1 ≤ lam⁻¹ := one_le_inv₀ hl0 |>.mpr (by linarith only [hl8])
      nlinarith only [hge1]
    have h2 : Real.exp (-1 / (3 * lam)) ≤ Real.exp (-1 / (4 * lam)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 1 / (4 * lam) ≤ 1 / (3 * lam) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hl0])
      rw [neg_div, neg_div]
      linarith only [hdiv]
    have h3 : KW ≤ Ktot := by linarith only [hKU, hK1, hKtot]
    have h4 : KW * lam⁻¹ ≤ Ktot * lam⁻¹ ^ 2 :=
      mul_le_mul h3 h1 (by positivity) hKtot_pos.le
    exact mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
  have hlam2_le : KU * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) ≤
      Ktot * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) := by
    have h3 : KU ≤ Ktot := by linarith only [hKW, hK1, hKtot]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (Real.exp_pos _).le
  have hηA_le : η * A ≤ Ktot * η := by
    have h1 : A ≤ Ktot := by linarith only [hAhi, hKW, hKU, hKtot]
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    linarith only [h2]
  have hηU_le : KU * η ≤ Ktot * η := mul_le_mul_of_nonneg_right (by linarith only [hKW, hK1, hKtot]) hη.le
  have hW_lo := (abs_le.mp hWe).1
  have hW_hi := (abs_le.mp hWe).2
  set Wsum := ∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)
  have hdiff_lo : -(δ' * H) ≤ ((slicePset b h i x).card : ℝ) - A * H := by
    have h1 : (1 - η) * A * H - (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H ≤ Wsum := by
      linarith only [hW_lo]
    have h2 : (η * A + KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H ≤ δ' * H :=
      mul_le_mul_of_nonneg_right (by linarith only [hηA_le, hη_bd, hlam1_le, hlam_bd, hεdef, hδ'pos]) hH0
    have e : (1 - η) * A * H - (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H =
        A * H - (η * A + KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H := by ring
    linarith only [hloW, h1, h2, e]
  have hdiff_hi : ((slicePset b h i x).card : ℝ) - A * H ≤ δ' * H := by
    have h1 : Wsum ≤ (1 - η) * A * H + (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H := by
      linarith only [hW_hi]
    have h2 : (1 - η) * A * H ≤ A * H := by
      have : 0 ≤ η * A * H := mul_nonneg (mul_nonneg hη.le (le_trans (by positivity) hAlo)) hH0
      linarith only [this]
    have h3 : (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε +
        (KU * η + KU * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε)) * H ≤ δ' * H :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hlam1_le, hlam2_le, hlam_bd, hηU_le, hη_bd, hεdef]) hH0
    linarith only [hUe, h1, h2, h3]
  have habs : |((slicePset b h i x).card : ℝ) - A * H| ≤ δ' * H := abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
  exact habs.trans (by
    have := mul_le_mul_of_nonneg_right hδ'_le hH0
    linarith only [this])

end

end KcBeyondPbClt.MainPeak
