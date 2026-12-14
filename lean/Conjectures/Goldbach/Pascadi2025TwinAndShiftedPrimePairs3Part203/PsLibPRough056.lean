import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispSmoothPeriodic
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPoisson040
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPOuter050
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginRough004
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough055

section PsLibPCenter041Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Center041
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of CenterExact, CenterNorm, CenterVariance, CenterBound.
section SourceCenterExact

namespace Pascal.Center

noncomputable section
open Finset SwitchSqrt TwinSwitch.Disp
open scoped Classical ComplexConjugate

theorem coprime_of_hit {a d m i : ℕ} (ha : a.Coprime d) (h : hit a d m i) :
    m.Coprime d ∧ i.Coprime d := by
  have h : m*i ≡ a [MOD d] := h
  apply Nat.coprime_mul_iff_left.mp
  show (m*i).gcd d = 1
  exact h.gcd_eq.trans ha.gcd_eq_one

def hitMass (a M d i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => hit a d m i), bumpC ((m:ℝ)/M)

def hitMean (M d i : ℕ) : ℂ :=
  if i.Coprime d then ((M : ℂ) / d) * bumpHat 0 else 0

theorem hit_gap_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a M d i : ℕ, 0 < M → 0 < d → a.Coprime d →
      ‖hitMass a M d i - hitMean M d i‖ ≤ C := by
  obtain ⟨C, hC, hprog⟩ := finite_bump_unshifted_mean
  refine ⟨C, hC, fun a M d i hM hd ha => ?_⟩
  by_cases hi : i.Coprime d
  · let : NeZero d := ⟨hd.ne'⟩
    let u : ZMod d := (a : ZMod d) * (i : ZMod d)⁻¹
    have hi' := (ZMod.isUnit_iff_coprime i d).mpr hi
    have hinv : (i : ZMod d) * (i : ZMod d)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hi'
    have heq (m : ℕ) : hit a d m i ↔ m ≡ u.val [MOD d] := by
      unfold hit
      rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_mul, ZMod.natCast_zmod_val]
      constructor
      · intro h
        change (m : ZMod d) = (a : ZMod d)*(i : ZMod d)⁻¹
        rw [← h, mul_assoc, hinv, mul_one]
      · intro h
        change (m : ZMod d) = (a : ZMod d)*(i : ZMod d)⁻¹ at h
        rw [h, mul_assoc, mul_comm (i : ZMod d)⁻¹, hinv, mul_one]
    have h := hprog d M u.val hd hM
    simpa only [hitMass, hitMean, ite_eq_left hi, heq, Int.natCast_modEq_iff,
      Complex.ofReal_div, Complex.ofReal_natCast] using h
  · have hn : ∀ m, ¬ hit a d m i := fun m h => hi (coprime_of_hit ha h).2
    simp only [hitMean, hitMass, ite_eq_right hi, hn, filter_false, sum_empty, sub_zero,
      norm_zero]
    exact hC.le

def centerGap (M q : ℕ) : ℂ :=
  (∑ m ∈ (Icc 1 (3*M)).filter (fun m => m.Coprime q), bumpC ((m:ℝ)/M)) -
    ((M:ℂ)/q * bumpHat 0) * (q.totient:ℂ)

theorem center_gap_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M q : ℕ, 0 < M → 0 < q →
      ‖centerGap M q‖ ≤ C * q.divisors.card := by
  obtain ⟨C,hC,hs⟩ := norm_bump_coprime_periodic_mean
  refine ⟨C,hC,?_⟩
  intro M q hM hq
  have h := hs q 1 (3*M) M 0 1 (fun _ => 1) hq le_rfl hM le_rfl
    (by simp) zero_le_one (by simp)
  have hφ : coprimePeriodicMean q 1 (fun _ => 1) = (q:ℂ)⁻¹*(q.totient:ℂ) := by
    rw [coprimePeriodicMean_eq_units q 1 hq zero_lt_one (one_dvd q), sum_const,
      nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]
    simp only [show (fun a => Nat.Coprime a q) = (fun a => Nat.Coprime q a) from
      funext fun _ => propext Nat.coprime_comm]
  simp only [hφ, sub_zero, Nat.cast_one, mul_one] at h
  unfold centerGap
  rw [show ((M:ℂ)/q * bumpHat 0) * (q.totient:ℂ) =
      M * bumpHat 0 * ((q:ℂ)⁻¹*(q.totient:ℂ)) by rw [div_eq_mul_inv]; ring]
  exact h

theorem center_difference (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℝ) (q : ℕ) :
    smooth M (center N T β F q) (center N T β F q) - mean M N T β F q =
      centerGap M q * (expected N T β F q * conj (expected N T β F q)) := by
  rw [centerGap, sub_mul, sum_mul, sum_filter]
  unfold smooth mean
  congr 1
  refine sum_congr rfl fun m _ => ?_
  unfold center
  split_ifs <;> simp_all only [map_zero, mul_zero]

private theorem count_center_apply {a N q m : ℕ} (hq : a.Coprime q) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) :
    count a N T β F q m * conj (center N T β F q m) =
      count a N T β F q m * conj (expected N T β F q) := by
  by_cases hm : m.Coprime q
  · rw [center, ite_eq_left hm]
  · have hcount : count a N T β F q m = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro t _
      have hh : ¬ hit a (q*t) m i := by
        intro h
        have h' : m*i ≡ a [MOD q*t] := h
        exact hm (coprime_of_hit hq (h'.of_dvd (dvd_mul_right q t))).1
      simp [hh]
    rw [hcount, zero_mul, zero_mul]

theorem mixed_actual (a M N q : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (hq : a.Coprime q) :
    smooth M (count a N T β F q) (center N T β F q) =
      (∑ i ∈ Ioc N (2*N), ∑ t ∈ T, (F i:ℂ)*β t * hitMass a M (q*t) i) *
        conj (expected N T β F q) := by
  unfold smooth
  simp_rw [count_center_apply hq, ← mul_assoc, ← sum_mul]
  congr 1
  unfold count
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold hitMass
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp [mul_comm]

theorem mixed_main (M N q : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (hq : 0 < q) :
    mean M N T β F q =
      (∑ i ∈ Ioc N (2*N), ∑ t ∈ T, (F i:ℂ)*β t * hitMean M (q*t) i) *
        conj (expected N T β F q) := by
  let c := (M:ℂ)/q * bumpHat 0
  have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  change c * (q.totient:ℂ) * (expected N T β F q * _) = _
  rw [← mul_assoc]
  congr 1
  unfold expected link
  rw [mul_assoc, mul_comm (q.totient:ℂ), div_mul_cancel₀ _ hφ]
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Coprime q
  · rw [ite_eq_left hi, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold hitMean
    by_cases ht : i.Coprime t
    · rw [ite_eq_left ht, ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hi, ht⟩)]
      unfold c
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    · have ht' : ¬ i.Coprime (q*t) := fun h => ht (Nat.coprime_mul_iff_right.mp h).2
      rw [ite_eq_right ht, ite_eq_right ht', mul_zero, mul_zero, mul_zero]
  · have he (t : ℕ) : ¬ i.Coprime (q*t) := fun h => hi (Nat.coprime_mul_iff_right.mp h).1
    simp [hitMean, he, hi]

theorem mixed_difference (a M N q : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (ha : a.Coprime q) (hq : 0 < q) :
    smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q =
      (∑ i ∈ Ioc N (2*N), ∑ t ∈ T, (F i:ℂ)*β t * (hitMass a M (q*t) i - hitMean M (q*t) i)) *
        conj (expected N T β F q) := by
  rw [mixed_actual _ _ _ _ _ _ _ ha, mixed_main _ _ _ _ _ _ hq, ← sub_mul, ← sum_sub_distrib]
  refine congrArg (· * _) (sum_congr rfl fun i _ => ?_)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun t _ => (mul_sub ..).symm

end

end Pascal.Center

end SourceCenterExact

section SourceCenterNorm

namespace Pascal.Center

noncomputable section
open Finset SwitchSqrt TwinSwitch.Disp
open scoped Classical ComplexConjugate

theorem card_col_le {R S : ℕ} {T : Finset ℕ} (hT : T ⊆ bulkT R S)
    (hRS : 0 < R*S) : (T.card : ℝ) ≤ 4 * ((R*S : ℕ) : ℝ) := by
  have hc : T.card ≤ 4*(R*S) := by
    apply (card_le_card (hT.trans (filter_subset ..))).trans
    rw [Nat.card_Icc]
    omega
  exact_mod_cast hc

theorem col_lower {R S : ℕ} {T : Finset ℕ} (hT : T ⊆ bulkT R S)
    {t : ℕ} (ht : t ∈ T) : R*S ≤ t :=
  (mem_Icc.mp (mem_filter.mp (hT ht)).1).1

private theorem totient_lower (q : ℕ) (hq : 0 < q) :
    (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  exact_mod_cast h

theorem expected_bound {N Q R S q : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    {K L D : ℝ} (hRS : 0 < R*S) (hT : T ⊆ bulkT R S)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hβ : ∀ t ∈ T, ‖β t‖ ≤ K)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ L) (hQ : 0 < Q) (hq : Q ≤ q)
    (hD : (q.divisors.card : ℝ) ≤ D) :
    ‖expected N T β F q‖ ≤ 4*(N:ℝ)*K*L*D/Q := by
  let P := (Ioc N (2*N)).filter (fun i => i.Coprime q)
  let W := ((R*S : ℕ) : ℝ)
  have hW : 0 < W := Nat.cast_pos.mpr hRS
  have hi : (P.card : ℝ) ≤ N := by
    have h : P.card ≤ N := (card_filter_le ..).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast h
  have hlink (i : ℕ) (hip : i ∈ P) : ‖link T β F i‖ ≤ 4*K*L := by
    unfold link
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _t ∈ T, K / W * L := by
        refine sum_le_sum fun t ht => ?_
        have ht' : W ≤ t := Nat.cast_le.mpr (col_lower hT ht)
        rw [norm_mul, norm_div, Complex.norm_natCast]
        apply mul_le_mul
        · exact div_le_div₀ hK (hβ t ht) hW ht'
        · split
          · simpa only [Complex.norm_real, Real.norm_eq_abs] using hF i (mem_filter.mp hip).1
          · simpa using hL
        · exact norm_nonneg _
        · exact div_nonneg hK hW.le
      _ = (T.card : ℝ)*(K/W*L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4*W*(K/W*L) := mul_le_mul_of_nonneg_right (card_col_le hT hRS) (by positivity)
      _ = _ := by field_simp
  have hq0 := hQ.trans_le hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hDφ : (Q : ℝ) ≤ D*q.totient :=
    (Nat.cast_le.mpr hq).trans ((totient_lower q hq0).trans
      (mul_le_mul_of_nonneg_right hD hφ.le))
  have hsum : ‖∑ i ∈ P, link T β F i‖ ≤ 4*(N:ℝ)*K*L := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ P, 4*K*L := sum_le_sum hlink
      _ = (P.card:ℝ)*(4*K*L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N:ℝ)*(4*K*L) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by ring
  rw [expected, norm_div, Complex.norm_natCast]
  change ‖∑ i ∈ P, link T β F i‖ / (q.totient:ℝ) ≤ _
  refine (div_le_div_of_nonneg_right hsum hφ.le).trans ?_
  rw [div_le_div_iff₀ hφ (Nat.cast_pos.mpr hQ)]
  have h := mul_le_mul_of_nonneg_left hDφ (show 0 ≤ 4*(N:ℝ)*K*L by positivity)
  linarith only [h]

theorem mixed_norm {a M N R S q : ℕ} {T : Finset ℕ}
    {β : ℕ → ℂ} {F : ℕ → ℝ} {C K L : ℝ}
    (hRS : 0 < R*S) (hT : T ⊆ bulkT R S)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ K) (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ L)
    (hβa : ∀ t ∈ T, β t ≠ 0 → a.Coprime t) (ha : a.Coprime q)
    (hM : 0 < M) (hq : 0 < q)
    (hgap : ∀ a M d i : ℕ, 0 < M → 0 < d → a.Coprime d →
      ‖hitMass a M d i - hitMean M d i‖ ≤ C) :
    ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      4*C*((R*S : ℕ):ℝ)*N*K*L * ‖expected N T β F q‖ := by
  rw [mixed_difference _ _ _ _ _ _ _ ha hq, norm_mul, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hpoint (i : ℕ) (hi : i ∈ Ioc N (2*N)) (t : ℕ) (ht : t ∈ T) :
      ‖(F i:ℂ)*β t*(hitMass a M (q*t) i-hitMean M (q*t) i)‖ ≤ L*K*C := by
    by_cases h0 : β t = 0
    · simp only [h0, mul_zero, zero_mul, norm_zero]
      positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul (hF i hi) (hβ t ht) (norm_nonneg _) hL)
        (hgap a M (q*t) i hM (Nat.mul_pos hq (hRS.trans_le (col_lower hT ht)))
          (ha.mul_right (hβa t ht h0))) (norm_nonneg _) (mul_nonneg hL hK)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Ioc N (2*N), ∑ _t ∈ T, L*K*C :=
      sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun t ht => hpoint i hi t ht)
    _ = (N:ℝ)*(T.card:ℝ)*(L*K*C) := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*N-N = N by omega]
      ring
    _ ≤ (N:ℝ)*(4*((R*S:ℕ):ℝ))*(L*K*C) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_col_le hT hRS)
        (Nat.cast_nonneg N)) (by positivity)
    _ = _ := by ring

theorem center_norm {M N q : ℕ} (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) {C : ℝ}
    (hgap : ‖centerGap M q‖ ≤ C * q.divisors.card) :
    ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      C*(q.divisors.card:ℝ)*‖expected N T β F q‖^2 := by
  rw [center_difference, norm_mul, norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right hgap (by positivity)

end

end Pascal.Center

end SourceCenterNorm

section SourceCenterVariance

namespace Pascal

noncomputable section
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

theorem variance_expand (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    variance a M N T β F q =
      (smooth M (count a N T β F q) (count a N T β F q)).re -
      2 * (smooth M (count a N T β F q) (center N T β F q)).re +
      (smooth M (center N T β F q) (center N T β F q)).re := by
  have hb (x : ℝ) (z : ℂ) : (bumpC x*z).re = bumpFun x*z.re := by
    rw [bumpC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [variance, smooth, Complex.re_sum, hb, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

 
theorem variance_le_decomposition (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (actual zero nonzero : ℂ) :
    variance a M N T β F q ≤
      ‖smooth M (count a N T β F q) (count a N T β F q) - actual‖ +
      ‖actual - zero - nonzero‖ + ‖nonzero‖ + ‖zero - fullZero M N T β F q‖ +
      (fullZero M N T β F q - mean M N T β F q).re +
      2 * ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ +
      ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ := by
  rw [variance_expand]
  have hA := Complex.re_le_norm
    (smooth M (count a N T β F q) (count a N T β F q) - actual)
  have hR := Complex.re_le_norm (actual - zero - nonzero)
  have hN := Complex.re_le_norm nonzero
  have hZ := Complex.re_le_norm (zero - fullZero M N T β F q)
  have hB := Complex.re_le_norm (-(smooth M (count a N T β F q) (center N T β F q) -
    mean M N T β F q))
  have hC := Complex.re_le_norm (smooth M (center N T β F q) (center N T β F q) -
    mean M N T β F q)
  simp only [Complex.sub_re, Complex.neg_re, norm_neg] at *
  linarith only [hA, hR, hN, hZ, hB, hC]

theorem variance_le_of_center_error (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (actual zero nonzero : ℂ) (E : ℝ)
    (hcenter :
      ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ +
      ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤ E) :
    variance a M N T β F q ≤
      ‖smooth M (count a N T β F q) (count a N T β F q) - actual‖ +
      ‖actual - zero - nonzero‖ + ‖nonzero‖ + ‖zero - fullZero M N T β F q‖ +
      (fullZero M N T β F q - mean M N T β F q).re + 2 * E := by
  have h := variance_le_decomposition a M N T β F q actual zero nonzero
  have hnn := norm_nonneg (smooth M (center N T β F q) (center N T β F q) - mean M N T β F q)
  linarith only [h, hcenter, hnn]

theorem variance_nonneg (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    0 ≤ variance a M N T β F q :=
  sum_nonneg fun _ _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _)

end

end Pascal

end SourceCenterVariance

section SourceCenterBound

namespace Pascal.Center

noncomputable section
open Finset Filter Real TwinSwitch.ETwo TwinSwitch.Disp
open scoped Classical ComplexConjugate

theorem divisor_cap (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, n ≤ 4*H →
      (n.divisors.card : ℝ)^j ≤ (H : ℝ)^(δ/2) := by
  have hm : 0 < 2500*δ := by positivity
  have hq : 0 < δ/4 := by positivity
  have hp := (tendsto_rpow_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_divisor_power_divK (j := j) hm hm),
    hp.eventually_ge_atTop (2 : ℝ)] with H hH hD hP
  intro n hn
  change 2 ≤ (H : ℝ)^(δ/4) at hP
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hpos : (0 : ℝ) < H := by positivity
  have h10 : n ≤ H^10 := by
    calc
      n ≤ 4*H := hn
      _ ≤ H*H := Nat.mul_le_mul_right H hH
      _ = H^2 := by ring
      _ ≤ H^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have hcap := hD n (by exact_mod_cast h10)
  have he : dispDelta (2500*δ) (2500*δ) = δ/4 := by
    simp [dispDelta]
    ring
  unfold dispK at hcap
  rw [he] at hcap
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (H:ℝ)^(δ/4) by positivity)
  calc
    _ ≤ (⌈(H:ℝ)^(δ/4)⌉₊ : ℝ) := by exact_mod_cast hcap
    _ ≤ 2 * (H:ℝ)^(δ/4) := by linarith
    _ ≤ (H:ℝ)^(δ/4) * (H:ℝ)^(δ/4) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [← Real.rpow_add hpos]; congr 1; ring

theorem log_cap (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, (Real.log H)^6 ≤ (H : ℝ)^(δ/2) := by
  have hd : 0 < δ/2 := by positivity
  have h := eventually_power_log_le 1 (6 : ℝ) 0 hd
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually h] with H hH hpow
  have hH' : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hpos : 0 < (H : ℝ)^(δ/2) := Real.rpow_pos_of_pos (by exact_mod_cast hH) _
  apply (div_le_one hpos).mp
  simpa only [Real.rpow_ofNat, neg_zero, Real.rpow_zero, Real.rpow_neg hH', one_mul, div_eq_mul_inv] using hpow

 
theorem center_errors (J K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q R S : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (a q : ℕ),
      0 < Q → 0 < N → 0 < R → 0 < S → M*N ≤ H →
      (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M →
      T ⊆ bulkT R S → ColumnWeight H R S J K β → ShortWeight H N K F →
      (∀ t ∈ T, β t ≠ 0 → t.Coprime a) →
      q ∈ Icc Q (2*Q) → q.Coprime a →
      ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ +
      ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
        (M:ℝ)*N^2 / ((Q:ℝ)^2*(H:ℝ)^δ) := by
  obtain ⟨C₁, hC₁, hgap₁⟩ := hit_gap_bound
  obtain ⟨C₂, hC₂, hgap₂⟩ := center_gap_bound
  have hp := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (4:ℕ), divisor_cap δ hδ 1, divisor_cap δ hδ 6,
    divisor_cap δ hδ J, log_cap δ hδ, hp.eventually_ge_atTop (16*(C₁+C₂))] with
      H hH hτ hτ6 hτJ hlog hconst
  intro M N Q R S T β F a q hQ hN hR hS hMN hsep hT hβ hF hβa hq ha
  let x : ℝ := H
  let W := x^δ
  let D : ℝ := ((R*S : ℕ) : ℝ)
  change 16*(C₁+C₂) ≤ W at hconst
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ H by omega)
  have hx0 : 0 < x := by linarith
  have hW : 1 ≤ W := Real.one_le_rpow hx hδ.le
  have hW0 : 0 < W := by linarith
  have hW10 : W^10 = x^(10*δ) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  have hRs : 0 < R*S := Nat.mul_pos hR hS
  have hD : 1 ≤ D := Nat.cast_le.mpr hRs
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQD : 1 ≤ (Q:ℝ)*D := by
    exact (by norm_num : (1 : ℝ) ≤ 1*1).trans
      (mul_le_mul hQ' hD zero_le_one (by linarith))
  have hsep' : (Q:ℝ)*D*W^10 ≤ M := by
    rw [hW10]
    simpa only [D, x, Nat.cast_mul, mul_assoc] using hsep
  have hMD : D ≤ M := by
    calc
      _ ≤ (Q:ℝ)*D := le_mul_of_one_le_left (by linarith) hQ'
      _ ≤ (Q:ℝ)*D*W^10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hW)
      _ ≤ _ := hsep'
  have hMQ : (Q:ℝ) ≤ M := by
    calc
      _ ≤ (Q:ℝ)*D := le_mul_of_one_le_right (Nat.cast_nonneg _) hD
      _ ≤ (Q:ℝ)*D*W^10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hW)
      _ ≤ _ := hsep'
  have hM : 0 < M := by
    exact Nat.cast_pos.mp (hQpos.trans_le hMQ)
  have hMH : M ≤ H := (Nat.le_mul_of_pos_right _ hN).trans hMN
  have hNH : N ≤ H := (Nat.le_mul_of_pos_left _ hM).trans hMN
  have hQH : Q ≤ H := (Nat.cast_le.mp hMQ).trans hMH
  have hDH : R*S ≤ H := (Nat.cast_le.mp hMD).trans hMH
  obtain ⟨hql,hqu⟩ := mem_Icc.mp hq
  have hqpos := hQ.trans_le hql
  have hhalf : (H:ℝ)^(δ/2) ≤ W := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hqτ : (q.divisors.card:ℝ) ≤ W := by
    simpa only [pow_one] using (hτ q (by omega)).trans hhalf
  have hβW (t : ℕ) (ht : t ∈ T) : ‖β t‖ ≤ W := by
    have ht' := (mem_Icc.mp (mem_filter.mp (hT ht)).1).2
    exact ((hβ.size _ (hT ht)).trans (hτJ t (ht'.trans (by omega)))).trans hhalf
  have hFW (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ W := by
    have hi' := (mem_Ioc.mp hi).2
    refine (hF.size _ hi).trans ?_
    rw [mul_pow]
    calc
      _ ≤ (H:ℝ)^(δ/2) * (H:ℝ)^(δ/2) :=
        mul_le_mul hlog (hτ6 i (by omega)) (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  have hE := expected_bound hRs hT hW0.le hW0.le hβW hFW hQ hql hqτ
  have h1 := mixed_norm hRs hT hW0.le hW0.le hC₁.le hβW hFW
    (fun t ht h => (hβa t ht h).symm) ha.symm hM hqpos hgap₁
  have h2 := center_norm (N := N) T β F (hgap₂ M q hM hqpos)
  let Y : ℝ := (N:ℝ)^2/(Q:ℝ)^2
  have hY : 0 ≤ Y := by positivity
  have h1' : ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      16*C₁*Y*((Q:ℝ)*D)*W^5 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_)
    unfold Y
    field_simp
    ring
  have h2' : ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      16*C₂*Y*W^7 := by
    refine h2.trans ?_
    have he := pow_le_pow_left₀ (norm_nonneg _) hE 2
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hqτ hC₂.le) he (by positivity)
      (by positivity)
    refine hh.trans_eq ?_
    unfold Y
    field_simp
    ring
  have h1'' := h1'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hW (by decide : 5 ≤ 7)) (show 0 ≤ 16*C₁*Y*((Q:ℝ)*D) by positivity))
  have h2'' : ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      16*C₂*Y*((Q:ℝ)*D)*W^7 := by
    refine h2'.trans ?_
    rw [mul_right_comm (16*C₂*Y) _ (W^7)]
    exact le_mul_of_one_le_right (by positivity) hQD
  have hpow7 : W^7 ≤ W^8 := pow_le_pow_right₀ hW (by decide)
  change _ ≤ (M:ℝ)*N^2 / ((Q:ℝ)^2*W)
  calc
    _ ≤ 16*(C₁+C₂)*Y*((Q:ℝ)*D)*W^7 := by
      have h := add_le_add h1'' h2''
      linarith only [h]
    _ ≤ W*Y*((Q:ℝ)*D)*W^8 := by
      have h := mul_le_mul_of_nonneg_right hconst
        (show 0 ≤ Y*((Q:ℝ)*D) by positivity)
      refine mul_le_mul ?_ hpow7 (by positivity) (by positivity)
      simpa only [mul_assoc] using h
    _ = Y*((Q:ℝ)*D*W^10)/W := by field_simp
    _ ≤ Y*(M:ℝ)/W :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsep' hY) hW0.le
    _ = _ := by unfold Y; ring

end

end Pascal.Center

end SourceCenterBound

end PsLibPCenter041Scope

section PsLibPPoisson042Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson042
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PoissonBudget, PoissonReduce.
section SourcePoissonBudget

namespace Pascal.Poisson

noncomputable section
open Filter Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

private theorem scale_mono {Q D M : ℝ} (hQ : 1 ≤ Q) (hD : 1 ≤ D) {W : ℝ} (hW : 1 ≤ W)
    (hsep : Q*D*W^10 ≤ M) : Q ≤ M ∧ D ≤ M := by
  have hQD : Q*D ≤ M := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hW)).trans hsep
  exact ⟨(le_mul_of_one_le_right (by linarith) hD).trans hQD,
    (le_mul_of_one_le_left (by linarith) hQ).trans hQD⟩

private theorem small_budget {Q D M N W : ℝ} (hQ : 1 ≤ Q) (hD : 1 ≤ D) (hM : 0 < M)
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hsep : Q*D*W^10 ≤ M) :
    D^2*W^4/(M*N) ≤ (M/Q)/W^16 := by
  have hw0 : 0 < W := by linarith
  have hq0 : 0 < Q := by linarith
  have hm : 0 < M*N := mul_pos hM (by linarith)
  have hd : 0 ≤ D*W^10 := by positivity
  have hDM : D*W^10 ≤ M := by
    refine (le_mul_of_one_le_left hd hQ).trans ?_
    simpa only [mul_assoc] using hsep
  have h2 := mul_le_mul hsep hDM hd (by positivity : 0 ≤ M)
  have h3 : Q*D^2*W^20 ≤ M^2 := by
    convert h2 using 1 <;> ring
  have h4 : M^2 ≤ M^2*N := le_mul_of_one_le_right (sq_nonneg M) hN
  rw [div_div, div_le_div_iff₀ hm (by positivity)]
  have hp : W^20 = W^4*W^16 := by ring
  rw [hp] at h3
  calc
    _ = Q*D^2*(W^4*W^16) := by ring
    _ ≤ M^2 := h3
    _ ≤ M^2*N := h4
    _ = _ := by ring

private theorem long_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ x : ℝ, 1 ≤ x → x^6 ≤ (x^δ)^L := by
  obtain ⟨L, hL⟩ := exists_nat_gt (6/δ)
  refine ⟨L, fun x hx => ?_⟩
  have hh := (div_lt_iff₀ hδ).mp hL
  rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith only [hh]

 
theorem oriented_error (J K a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (M N Q R S H : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ),
      0 < Q → Q ≤ N → 0 < R → 0 < S → M*N ≤ X →
      (Q:ℝ)*R*S*(X:ℝ)^(10*δ) ≤ M →
      32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^δ ≤ (H:ℝ)*M →
      T ⊆ bulkT R S → ColumnWeight X R S J K β → ShortWeight X N K F →
      q ∈ Icc Q (2*Q) →
      ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q -
        (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q))‖ ≤
        (M:ℝ)*(N:ℝ)^2/((Q:ℝ)^2*(X:ℝ)^δ) := by
  obtain ⟨L, hL⟩ := long_power δ hδ
  let P := L+8
  obtain ⟨C, hC, hCpt⟩ := residual_bound P
  have hp := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (32:ℕ), Pascal.Center.divisor_cap δ hδ 6,
    Pascal.Center.divisor_cap δ hδ J, Pascal.Center.log_cap δ hδ,
    hp.eventually_ge_atTop (1000*C*(1+(a:ℝ))), hp.eventually_ge_atTop (2:ℝ)] with X hX hτ6 hτJ hLog hCabs hTwo
  intro M N Q R S H T β F q hQ hQN hR hS hMN hSep hCut hT hβ hF hq
  let x : ℝ := X
  let W := x^δ
  let D : ℝ := ((R*S : ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x := by linarith
  have hx32 : 32 ≤ x := by unfold x; exact_mod_cast hX
  have hW : 1 ≤ W := Real.one_le_rpow hx hδ.le
  have hW0 : 0 < W := by linarith
  change 1000*C*(1+(a:ℝ)) ≤ W at hCabs
  change 2 ≤ W at hTwo
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQN' : (Q:ℝ) ≤ N := by exact_mod_cast hQN
  have hN : 0 < N := hQ.trans_le hQN
  have hN1 : (1:ℝ) ≤ N := hQ1.trans hQN'
  have hD1 : 1 ≤ D := by unfold D; exact_mod_cast Nat.mul_pos hR hS
  have hD0 : 0 < D := by linarith
  have hQ0 : 0 < (Q:ℝ) := by positivity
  have hW10 : W^10 = x^(10*δ) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  have hsep : (Q:ℝ)*D*W^10 ≤ M := by
    rw [hW10]
    simpa only [D, x, Nat.cast_mul, mul_assoc] using hSep
  obtain ⟨hQM,hDM⟩ := scale_mono hQ1 hD1 hW hsep
  have hM : 0 < M := Nat.cast_pos.mp (hQ0.trans_le hQM)
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ) ≤ M := hQ1.trans hQM
  have hMH : M ≤ X := (Nat.le_mul_of_pos_right _ hN).trans hMN
  have hNH : N ≤ X := (Nat.le_mul_of_pos_left _ hM).trans hMN
  have hQX : Q ≤ X := (Nat.cast_le.mp hQM).trans hMH
  have hDX : R*S ≤ X := (Nat.cast_le.mp hDM).trans hMH
  have hDx : D ≤ x := by unfold D x; exact_mod_cast hDX
  have hQx : (Q:ℝ) ≤ x := by unfold x; exact_mod_cast hQX
  have hc : 32*(Q:ℝ)*D^2*W ≤ (H:ℝ)*M := by
    simpa only [D, W, x, Nat.cast_mul] using hCut
  have hH : 0 < H := by
    by_contra! h
    have h := Nat.eq_zero_of_le_zero h
    rw [h] at hc
    push_cast at hc
    have hp : 0 < 32*(Q:ℝ)*D^2*W := by positivity
    linarith
  have hH0 : (0:ℝ) < H := Nat.cast_pos.mpr hH
  obtain ⟨hql,hqu⟩ := mem_Icc.mp hq
  have hq0 := hQ.trans_le hql
  have hQ2 : (q:ℝ) ≤ 2*Q := by exact_mod_cast hqu
  have hhalf : (X:ℝ)^(δ/2) ≤ W := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hβW (t : ℕ) (ht : t ∈ T) : ‖β t‖ ≤ W := by
    have ht' := (mem_Icc.mp (mem_filter.mp (hT ht)).1).2
    exact ((hβ.size _ (hT ht)).trans (hτJ t (ht'.trans (by omega)))).trans hhalf
  have hFW (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ W := by
    have hi' := (mem_Ioc.mp hi).2
    refine (hF.size _ hi).trans ?_
    rw [mul_pow]
    calc
      _ ≤ (X:ℝ)^(δ/2)*(X:ℝ)^(δ/2) :=
        mul_le_mul hLog (hτ6 i (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  let E := C*(2*x^4/W^P + (a:ℝ)/((M:ℝ)*N))
  have hE : 0 ≤ E := by unfold E; positivity
  have hPt (i : ℕ) (hi : i ∈ Ioc N (2*N)) (j : ℕ) (hj : j ∈ Ioc N (2*N))
      (t : ℕ) (ht : t ∈ T) (u : ℕ) (hu : u ∈ T)
      (hp : pairCond q i j) (hm : modCond i j t u) : ‖residual a M H q t u i j‖ ≤ E := by
    let d : ℝ := (q:ℝ)*t*u
    have hti := mem_Icc.mp (mem_filter.mp (hT ht)).1
    have hui := mem_Icc.mp (mem_filter.mp (hT hu)).1
    have ht0 : 0 < t := (Nat.mul_pos hR hS).trans_le hti.1
    have hu0 : 0 < u := (Nat.mul_pos hR hS).trans_le hui.1
    have hi0 : 0 < i := hN.trans (mem_Ioc.mp hi).1
    have hj0 : 0 < j := hN.trans (mem_Ioc.mp hj).1
    have hd0 : 0 ≤ d := by unfold d; positivity
    have htd : (t:ℝ) ≤ 4*D := by unfold D; exact_mod_cast hti.2
    have hud : (u:ℝ) ≤ 4*D := by unfold D; exact_mod_cast hui.2
    have hd : d ≤ 32*(Q:ℝ)*D^2 := by
      calc
        _ ≤ (2*(Q:ℝ))*(4*D)*(4*D) := mul_le_mul
          (mul_le_mul hQ2 htd (by positivity) (by positivity)) hud (by positivity) (by positivity)
        _ = _ := by ring
    have hdx : d ≤ x^4 := by
      calc
        _ ≤ 32*(Q:ℝ)*D^2 := hd
        _ ≤ x*x*x^2 := by gcongr
        _ = _ := by ring
    have hMd : 1+d/(M:ℝ) ≤ 2*x^4 := by
      have hdiv : d/(M:ℝ) ≤ d := (div_le_iff₀ hM0).mpr (le_mul_of_one_le_right hd0 hM1)
      linarith only [hdiv, hdx, (one_le_pow₀ hx : 1 ≤ x^4)]
    have hr : d/((H:ℝ)*M) ≤ W⁻¹ := by
      apply (div_le_iff₀ (mul_pos hH0 hM0)).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hW0).mpr
      exact (mul_le_mul_of_nonneg_right hd hW0.le).trans hc
    have hNi : (N:ℝ) ≤ i := by exact_mod_cast (mem_Ioc.mp hi).1.le
    refine (hCpt a M H q t u i j hH hM hq0 ht0 hu0 hi0 hj0 hp hm).trans ?_
    unfold E
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hNi hM0.le))
    rw [div_eq_mul_inv (2*x^4), ← inv_pow]
    exact mul_le_mul hMd (pow_le_pow_left₀ (by positivity) hr P) (by positivity) (by positivity)
  have hNorm := orientedPairs_norm_bound β F (residual a M H) hQ hql hQN hW0.le hW0.le hE
    hFW hβW hPt
  have hCard : (T.card:ℝ) ≤ 4*D := Pascal.Center.card_col_le hT (Nat.mul_pos hR hS)
  have hbound : ‖orientedPairs N T β F q (residual a M H)‖ ≤
      ((3*(N:ℝ)^2/Q) * (4*D)^2*W^2*W^2*E) := by
    refine hNorm.trans ?_
    gcongr
  have hCL : 192*C ≤ W := by
    have h : 0 ≤ C*(a:ℝ) := by positivity
    nlinarith only [hCabs,hC,h]
  have hCA : 96*C*(a:ℝ) ≤ W := by
    have h : 0 ≤ C*(a:ℝ) := by positivity
    nlinarith only [hCabs,hC,h]
  have hLarge : x^6 ≤ W^L := hL x hx
  have hHard : (192*C)*(D^2*x^4)*W^4/W^P ≤ (M:ℝ)/Q/W / 2 := by
    calc
      _ ≤ W*(x^6)*W^4/W^P := by
        have hdx : D^2*x^4 ≤ x^6 := by
          rw [show x^6 = x^2*x^4 by ring]
          gcongr
        gcongr
      _ ≤ W*W^L*W^4/W^P := by gcongr
      _ = 1/W^3 := by unfold P; rw [pow_add]; field_simp
      _ ≤ (M:ℝ)/Q/W / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hT : 2 ≤ W^2 := by
          
          nlinarith only [hW,hTwo,sq_nonneg (W-2)]
        have hW3 : 2*W ≤ W^3 := by
          have h := mul_le_mul_of_nonneg_right hT hW0.le
          simpa only [pow_succ W 2] using h
        have h := mul_le_mul hQM hW3 (by positivity) (by positivity)
        linarith only [h]
  have hSmall : (96*C*(a:ℝ))*(D^2*W^4/((M:ℝ)*N)) ≤ (M:ℝ)/Q/W / 2 := by
    have hh := small_budget hQ1 hD1 hM0 hN1 hW hsep
    calc
      _ ≤ W*((M:ℝ)/Q/W^16) := mul_le_mul hCA hh (by positivity) hW0.le
      _ = (M:ℝ)/Q/W^15 := by field_simp
      _ ≤ _ := by
        rw [div_div ((M:ℝ)/Q), div_le_div_iff₀ (by positivity) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := pow_le_pow_right₀ hW (show 2 ≤ 15 by decide)
        have h' : 2*W ≤ W^2 := by
          have hW2 : 2 ≤ W := by linarith
          simpa only [sq] using mul_le_mul_of_nonneg_right hW2 hW0.le
        simpa only [mul_comm (2:ℝ)] using h'.trans h
  apply (oriented_error_of_bound a M H N T β F q hbound).trans
  have hsum := add_le_add hHard hSmall
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (N:ℝ)^2/Q by positivity)
  change _ ≤ (M:ℝ)*(N:ℝ)^2/((Q:ℝ)^2*W)
  convert h using 1 <;> try unfold E; ring_nf
  field_simp
  ring

end

end Pascal.Poisson

end SourcePoissonBudget

section SourcePoissonReduce

namespace Pascal.Poisson

noncomputable section
open Filter Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

theorem sum_reduce (a M H N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (U : Finset ℕ) (hQ : 0 < Q) (hU : U ⊆ Icc Q (2*Q)) {E : ℝ} (hE : 0 ≤ E)
    (hErr : ∀ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q -
      (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q))‖ ≤ E) :
    (∑ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q‖) ≤
      2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖)+2*(Q:ℝ)*E := by
  have hc : (U.card:ℝ) ≤ 2*(Q:ℝ) := by
    have hh := card_le_card hU
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show U.card ≤ 2*Q by omega)
  calc
    _ ≤ ∑ q ∈ U, (2*(M:ℝ)*‖orientedRaw a M H N T β F q‖ + E) := by
      refine sum_le_sum fun q hq => ?_
      let L := weightedPairs N T β F q (pairCount a M)-Pascal.Zero.goodZero M N T β F q
      let R := orientedRaw a M H N T β F q
      have hT := norm_add_le ((M:ℂ)*(R+conj R)) (L-(M:ℂ)*(R+conj R))
      rw [show (M:ℂ)*(R+conj R) + (L-(M:ℂ)*(R+conj R)) = L by ring] at hT
      have hN : ‖(M:ℂ)*(R+conj R)‖ ≤ 2*(M:ℝ)*‖R‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have h := norm_add_le R (conj R)
        rw [Complex.norm_conj] at h
        exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
      exact hT.trans (add_le_add hN (hErr q hq))
    _ = 2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖)+(U.card:ℝ)*E := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc hE) _

theorem oriented_sum_reduction (J K a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (M N Q R S H : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
      (U : Finset ℕ),
      0 < Q → Q ≤ N → 0 < R → 0 < S → M*N ≤ X →
      (Q:ℝ)*R*S*(X:ℝ)^(10*δ) ≤ M →
      32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^δ ≤ (H:ℝ)*M →
      T ⊆ bulkT R S → ColumnWeight X R S J K β → ShortWeight X N K F →
      U ⊆ Icc Q (2*Q) →
      (∑ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q‖) ≤
        2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖) +
          2*(M:ℝ)*(N:ℝ)^2/((Q:ℝ)*(X:ℝ)^δ) := by
  filter_upwards [oriented_error J K a δ hδ] with X hx
  intro M N Q R S H T β F U hQ hQN hR hS hMN hSep hCut hT hβ hF hU
  refine (sum_reduce a M H N Q T β F U hQ hU (by positivity)
    (fun q hq => hx M N Q R S H T β F q hQ hQN hR hS hMN hSep hCut hT hβ hF (hU hq))).trans_eq ?_
  have hz : (Q:ℝ) ≠ 0 := by positivity
  ring_nf
  field_simp

end

end Pascal.Poisson

end SourcePoissonReduce

end PsLibPPoisson042Scope

section PsLibPRough047Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough047
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughHighInput.
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

 
def ColumnFactor (a X : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ n, |f n| ≤ 1) ∧ (∀ n, f n ≠ 0 → n ∈ Icc X (2*X) ∧ Odd n ∧ n.Coprime a)

 
def HighDyadic (a : ℕ) (η ε δ : ℝ) (P : ℕ) : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N i j k : ℕ,
      let Q : ℕ := 2^i
      let R : ℕ := 2^j
      let S : ℕ := 2^k
      let n := log (N:ℝ)/log (H:ℝ)
      0 < M → 0 < N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      (Q:ℝ) ≤ (H:ℝ)^(n-η/4) → (R:ℝ) ≤ (H:ℝ)^(3/8-n) →
      (S:ℝ) ≤ (H:ℝ)^(1/4-η/2) → (H:ℝ)^(1/2-ε) ≤ ((8*Q*R*S:ℕ):ℝ) →
      4*(R*S) ≤ H → ∀ mods : Finset ℕ, mods ⊆ Icc Q (2*Q) →
      (∀ q ∈ mods, q.Coprime a) →
      ∀ ρ σ F : ℕ → ℝ, ColumnFactor a R ρ → ColumnFactor a S σ →
      let β := splitWeight R S (fun r s => (ρ r:ℂ)*(σ s:ℂ))
      ColumnWeight H R S 1 K β → (∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a) →
      ShortWeight H N K F →
      (∑ q ∈ mods, ‖weightedPairs N (bulkT R S) β F q (pairCount a M) -
        Zero.goodZero M N (bulkT R S) β F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)

end

end Pascal.Rough

end PsLibPRough047Scope

section PsLibPOuter048Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer048
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of OuterDyadic.
noncomputable section
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open DistributionSwitch (baseModulus cutoffWeight)
open scoped Classical
namespace Pascal.Outer

lemma dyadic_combine {X M N Q : ℕ} {η : ℝ} (hη : 0 < η)
    (hX : 1 < (X:ℝ)) (hQ : 0 < Q)
    (h₄ : 4*(X:ℝ)^(η/10^8) ≤ (X:ℝ)^(η/10^6)) :
    2*(M:ℝ)*((N:ℝ)^2/(Q*(X:ℝ)^(η/4000))) + 2*(M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^6)) ≤
      (M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^8)) := by
  have hx := zero_lt_one.trans hX
  have hn : (X:ℝ)^(η/10^6) ≤ (X:ℝ)^(η/4000) :=
    rpow_le_rpow_of_exponent_le hX.le (by linarith)
  calc
    _ ≤ 2*(M:ℝ)*((N:ℝ)^2/(Q*(X:ℝ)^(η/10^6))) + 2*(M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^6)) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) (by positivity)) _
    _ = 4*((M:ℝ)*N^2)/(Q*(X:ℝ)^(η/10^6)) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₄
        (by positivity : 0 ≤ (M:ℝ)*N^2*Q)]

theorem high_of_wordRaw {a P : ℕ} {η : ℝ} (hη : 0 < η)
    (hw : ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S K j : ℕ}, Scales η P X M N Q R S →
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ {ρ σ : ℕ → ℂ} {F : ℕ → ℝ},
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) → ShortWeight X N K F →
      ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤
        (N:ℝ)^2/(Q*(X:ℝ)^(η/4000))) :
    Rough.HighDyadic a η (η/10^8) (η/10^8) P := by
  refine ⟨1,?_⟩
  intro K hK
  have hd : 0 < η/10^6 := by positivity
  filter_upwards [hw,eventual_cut_room η hη,log_le_power P (η/10^6) hd,
    Poisson.oriented_sum_reduction 1 K a (η/10^6) hd,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (2:ℝ))]
      with X hword hroom hlog hpoisson hL
  change 2 < log X at hL
  rw [Real.rpow_natCast] at hlog
  obtain ⟨hx,h₂,h₃,h₄⟩ := hroom
  intro M N i j k Q R S n hM hN hlo hhi hmn hclose hQ hR hS hhigh hbulk U hU _ ρ σ F
    hρ hσ β hβ _ hF
  have g : Scales η P X M N Q R S :=
    ⟨hM,hN,Nat.two_pow_pos i,Nat.two_pow_pos j,Nat.two_pow_pos k,hlo,hhi,hmn,hclose,
      hQ,hR,hS,hhigh,hbulk⟩
  obtain ⟨l,hcut,hcap⟩ := choose_frequency hη hx h₂ h₃ g
  have hp := hpoisson M N Q R S (2^l) (bulkT R S) β F U g.Qpos
    (q_le_n hη hx g) g.Rpos g.Spos g.product (scale_separation hη hx hlog g)
    hcut Subset.rfl hβ hF hU
  have odd_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), (f r:ℂ) ≠ 0 → Odd r := by
    intro r _ hr
    exact (hf.2 r (fun he => hr (by rw [he,Complex.ofReal_zero]))).2.1
  have norm_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), ‖(f r:ℂ)‖ ≤ 1 := fun r _ => by simpa using hf.1 r
  have hodd := odd_of_shortWeight hF (hL.trans_le (le_self_pow₀ (by linarith : 1 ≤ log X)
    (by omega : K ≠ 0)))
  have hs := orientedRaw_norm_le hN g.Qpos (odd_of_factor hρ) (odd_of_factor hσ) hodd hU a M (2^l)
    (hword g hcap (norm_of_factor hρ) (norm_of_factor hσ) (odd_of_factor hσ) hF)
  exact hp.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _).trans
    (dyadic_combine hη hx g.Qpos h₄))

end Pascal.Outer
end

end PsLibPOuter048Scope

section PsLibPRough056Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough056
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughGroupReduction, RoughGroupSupport, RoughGroupWindows.
section SourceRoughGroupReduction

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem eventually_rectangles_from_groups (a A K : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, 2 ≤ Z → (Z:ℝ) ≤ (log H)^(K+1) →
      ∀ M N : ℕ, M*N ≤ H → ∀ B F : ℕ → ℝ,
        (∀ m ∈ Ioc M (2*M), |B m| ≤ (log H*tau m)^6) →
        (∀ n ∈ Ioc N (2*N), |F n| ≤ (log H*tau n)^6) →
      ∀ Q R S T : ℝ, Q ≤ (H:ℝ)^(5/8:ℝ) → 1 ≤ R → 1 ≤ S → 1 ≤ T → R*S*T = Q →
      ∀ lam : ℕ → ℝ, Pascal.Prime.TriplyFactorable Q lam →
      (∀ β γ : ℕ → ℝ, (∀ n, |β n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
        ∀ p ∈ groupIndices H Z δ (Pascal.Prime.sourceModuli a R)
          (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T),
          groupError H Z δ (Pascal.Prime.sourceModuli a R)
            (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T) β γ
            (fun d => Pascal.Prime.rectangle a d M N B F) p ≤ (H:ℝ)/(log H)^(A+5)) →
      |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q * Pascal.Prime.rectangle a q M N B F| ≤
        (H:ℝ)/(log H)^A := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_removed_rectangles a (A+1) (K+1) hδ, eventually_group_cost,
    eventually_ge_atTop 1,
    hl.eventually_ge_atTop 2] with H hBad hGroup hH hL
  change 2 ≤ log (H:ℝ) at hL
  intro Z hZ₂ hZ M N hMN B F hB hF Q R S T hQ hR hS hT he lam hlam hblock
  let Q₀ := Pascal.Prime.sourceModuli a R
  let R₀ := Pascal.Prime.sourceModuli a S
  let S₀ := Pascal.Prime.sourceModuli a T
  let V := Q₀ ×ˢ (R₀ ×ˢ S₀)
  let G := fun d => Pascal.Prime.rectangle a d M N B F
  have hp : (1:ℝ) ≤ H := Nat.cast_le.mpr hH
  have hlog : 0 < log (H:ℝ) := by linarith
  have hQ' : Q ≤ H := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hp
    (by norm_num : (5:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _))
  have hR' : R ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_right (zero_le_one.trans hR) hS).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hS' : S ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_left (zero_le_one.trans hS) hR).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hT' : T ≤ Q := by
    rw [← he]
    exact le_mul_of_one_le_left (zero_le_one.trans hT)
      (one_le_mul_of_one_le_of_one_le hR hS)
  have cap {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      (n:ℝ) ≤ x :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (zero_le_one.trans hx))
  have capH {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      n ≤ H := by exact_mod_cast (cap hx₁ hn).trans (hx.trans hQ')
  have hvp (p : ℕ×ℕ×ℕ) (hp' : p ∈ V) :
      1 ≤ tripleModulus p ∧ (tripleModulus p:ℝ) ≤ (H:ℝ)^(5/8:ℝ) := by
    have h := column_product_mem he hp'
    exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(cap (hR.trans hR') h).trans hQ⟩
  have hR₀ (r : ℕ) (hr : r ∈ R₀) : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hS₀ (s : ℕ) (hs : s ∈ S₀) : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
  obtain ⟨α,β,γ,hα,hβ,hγ,heLam⟩ := hlam.2 R S T hR hS hT he
  let f (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2
  have hf (p : ℕ×ℕ×ℕ) (_hp : p ∈ V) : |f p| ≤ 1 := by
    unfold f
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (hα _).1 (hβ _).1 (abs_nonneg _) zero_le_one)
      (hγ _).1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have heWhole := triply_factorable_regroup a he (fun n hn => (hα n).2 (Or.inr hn))
    (fun n hn => (hβ n).2 (Or.inr hn)) (fun n hn => (hγ n).2 (Or.inr hn)) heLam G
  change |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q*G q| ≤ _
  rw [heWhole,← sum_sdiff (filter_subset _ _ : retained H Z δ V ⊆ V)]
  have hbad := hBad Z hZ V hvp f hf M N hMN B F hB hF
  have hGood : |∑ p ∈ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    rw [retained_block_sum H Z δ Q₀ R₀ S₀ hR₀ hS₀ α β γ G]
    have hqU (uv : ℕ×ℕ) (huv : uv ∈ smoothPairs H δ)
        (q : ℕ) (hq : q ∈ outerColumn uv.1 uv.2 Q₀) : q ≤ H*H := by
      have hqa := outerColumn_bound (fun q hq => Nat.cast_le.mpr (capH hR' hR hq)) hq
      have hUV := (small_parts_product_le hH huv).trans ((Real.rpow_le_rpow_of_exponent_le hp hδ₁).trans_eq
        (Real.rpow_one _))
      have hqb : (q:ℝ) ≤ (H:ℝ)*H := hqa.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUV (Nat.cast_nonneg _))
      exact_mod_cast hqb
    have hSec {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {u r : ℕ} (hu : 0 < u)
        (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a x)) : r ≤ H*H := by
      have hn := (roughColumn_mem (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) hr).1
      exact ((Nat.le_mul_of_pos_left r hu).trans (capH hx hx₁ hn)).trans (Nat.le_mul_of_pos_left H hH)
    have hb := grouped_blocks_bound (H := H) (δ := δ) (D := H*H) hZ₂ hR₀ hS₀ hqU
      (fun uv huv r hr => hSec hS' hS (mem_Icc.mp (mem_product.mp huv).1).1 hr)
      (fun uv huv s hs => hSec hT' hT (mem_Icc.mp (mem_product.mp huv).2).1 hs)
      (α := α) (β := β) (γ := γ) (G := G) (fun n => (hα n).1)
      (show 0 ≤ (H:ℝ)/(log H)^(A+5) by positivity)
      (hblock β γ (fun n => (hβ n).1) (fun n => (hγ n).1))
    refine hb.trans ?_
    let L := ((Nat.log 2 (H*H)+1:ℕ):ℝ)
    change L^3 * ((H:ℝ)/(log H)^(A+5)) ≤ _
    have hhalf : L^3/(log H)^5 ≤ (1:ℝ)/2 := by
      apply (div_le_iff₀ (pow_pos hlog _)).2
      change 2*L^3 ≤ (log H)^5 at hGroup
      linarith
    calc
      _ = ((H:ℝ)/(log H)^A)*(L^3/(log H)^5) := by rw [pow_add]; ring
      _ ≤ ((H:ℝ)/(log H)^A)*(1/2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  have hbad' : |∑ p ∈ V \ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    exact hbad.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by norm_num) (pow_pos hlog _)) (by
        rw [pow_succ,mul_comm 2]
        exact mul_le_mul_of_nonneg_left hL (by positivity)))
  refine (abs_add_le _ _).trans ((add_le_add hbad' hGood).trans_eq ?_)
  ring

end
end Pascal.Rough

end SourceRoughGroupReduction

section SourceRoughGroupSupport

open Finset Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem source_pos {a q : ℕ} {Y : ℝ} (hq : q ∈ Pascal.Prime.sourceModuli a Y) :
    0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

theorem roughColumn_coprime {a Z u r : ℕ} {Y : ℝ}
    (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a Y)) :
    (u*r).Coprime a :=
  (mem_filter.mp (roughColumn_mem (fun _ hn => source_pos hn) hr).1).2

theorem groupPairs_coprime {a H Z : ℕ} {δ : ℝ} {Q R S : ℝ} {p : ℕ×ℕ×ℕ} {uv : ℕ×ℕ}
    (h : uv ∈ groupPairs H Z δ (Pascal.Prime.sourceModuli a Q)
      (Pascal.Prime.sourceModuli a R) (Pascal.Prime.sourceModuli a S) p) :
    uv.1.Coprime a ∧ uv.2.Coprime a := by
  obtain ⟨_,_,hj,hk⟩ := columnBlock_mem (mem_filter.mp h).2
  obtain ⟨r,hr,_⟩ := mem_image.mp hj
  obtain ⟨s,hs,_⟩ := mem_image.mp hk
  exact ⟨(roughColumn_coprime hr).coprime_dvd_left (dvd_mul_right _ _),
    (roughColumn_coprime hs).coprime_dvd_left (dvd_mul_right _ _)⟩

theorem rowMods_coprime {a i q : ℕ} {Y : ℝ} {uv : ℕ×ℕ}
    (hu : uv.1.Coprime a) (hv : uv.2.Coprime a)
    (hq : q ∈ rowMods (Pascal.Prime.sourceModuli a Y) i uv) : q.Coprime a := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
  exact ((mem_filter.mp hk).2.mul_left hu).mul_left hv

theorem rowCoeff_coprime {a Z j k t : ℕ} {Y W : ℝ} {uv : ℕ×ℕ} {β γ : ℕ → ℝ}
    (ht : rowCoeff Z uv j k (Pascal.Prime.sourceModuli a Y)
      (Pascal.Prime.sourceModuli a W) β γ t ≠ 0) : t.Coprime a := by
  obtain ⟨r,hr,s,hs,rfl⟩ := rowCoeff_support ht
  exact ((roughColumn_coprime (mem_filter.mp hr).1).coprime_dvd_left (dvd_mul_left _ _)).mul_left
    ((roughColumn_coprime (mem_filter.mp hs).1).coprime_dvd_left (dvd_mul_left _ _))

def rowFactor (Z u j : ℕ) (R : Finset ℕ) (β : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r ∈ dyadicPiece (roughColumn Z u R) j then β (u*r) else 0

theorem rowFactor_column {a Z u j : ℕ} {Y : ℝ} {β : ℕ → ℝ} (hZ : 2 ≤ Z)
    (hβ : ∀ n, |β n| ≤ 1) :
    ColumnFactor a (2^j) (rowFactor Z u j (Pascal.Prime.sourceModuli a Y) β) := by
  let V := dyadicPiece (roughColumn Z u (Pascal.Prime.sourceModuli a Y)) j
  constructor
  · intro n
    change |if n ∈ V then β (u*n) else 0| ≤ 1
    split
    · exact hβ _
    · simp
  · intro n h
    have hn : n ∈ V := by
      by_contra hh
      apply h
      change (if n ∈ V then β (u*n) else 0) = 0
      rw [ite_eq_right hh]
    have hn' := (mem_filter.mp hn).1
    have hrough := (roughColumn_mem (fun _ hn => source_pos hn) hn').2
    obtain ⟨_,hnwin⟩ := dyadicPiece_mem hn (fun _ h => (roughColumn_mem (fun _ hn => source_pos hn) h).2.1)
    have hOdd : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (not_lt_of_ge hZ) (hrough.2 2 Nat.prime_two (even_iff_two_dvd.mp he))
    exact ⟨Ico_subset_Icc_self hnwin,hOdd,(roughColumn_coprime hn').coprime_dvd_left
      (dvd_mul_left _ _)⟩

theorem rowCoeff_eq_splitFactors {Z j k : ℕ} {uv : ℕ×ℕ} {R S : Finset ℕ} {β γ : ℕ → ℝ} :
    rowCoeff Z uv j k R S β γ =
      splitWeight (2^j) (2^k) (fun r s => (rowFactor Z uv.1 j R β r:ℂ)*
        (rowFactor Z uv.2 k S γ s:ℂ)) := by
  have h (u b : ℕ) (V : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
      (rowFactor Z u b V w n:ℂ) = restrictedColumn Z u b V w n := by
    by_cases h : n ∈ dyadicPiece (roughColumn Z u V) b <;> simp [rowFactor,restrictedColumn,h]
  simp only [rowCoeff,h]

end

end Pascal.Rough

end SourceRoughGroupSupport

section SourceRoughGroupWindows

open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Rough

theorem SW_mono {H N U V J L : ℕ} {F : ℕ → ℝ} (hH : 1 ≤ log (H:ℝ))
    (hUV : U ≤ V) (hJL : J ≤ L) (h : Pascal.Prime.SW H N V 2 L F) :
    Pascal.Prime.SW H N U 2 J F := by
  intro q inst χ hχ hq d a b hd hdH
  exact (h q χ hχ (hq.trans (pow_le_pow_right₀ hH hUV)) d a b hd hdH).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans_le hH) _)
      (pow_le_pow_right₀ hH hJL))

theorem eventually_group_windows (P : ℕ) {η δ σ : ℝ}
    (hη : 0 < η) (hδ : δ ≤ η/40) (hσ : σ ≤ η/12) :
    ∀ᶠ H : ℕ in atTop, ∀ (a Z M N : ℕ) (D U V W : ℝ),
      0 < N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      D ≤ (H:ℝ)^(5/8-η) → U*V*W = D →
      U ≤ (H:ℝ)^(log N/log H-η/3) → V ≤ (H:ℝ)^(3/8-log N/log H) →
      W ≤ (H:ℝ)^(1/4-η/2) →
      ∀ p ∈ groupIndices H Z σ (Pascal.Prime.sourceModuli a U)
        (Pascal.Prime.sourceModuli a V) (Pascal.Prime.sourceModuli a W),
      ((2^p.1:ℕ):ℝ) ≤ (H:ℝ)^(log N/log H-η/4) ∧
      ((2^p.2.1:ℕ):ℝ) ≤ (H:ℝ)^(3/8-log N/log H) ∧
      ((2^p.2.2:ℕ):ℝ) ≤ (H:ℝ)^(1/4-η/2) ∧
      4*((2^p.2.1)*(2^p.2.2):ℕ) ≤ H ∧
      ((2^p.1:ℕ):ℝ)*(H:ℝ)^(η/4) ≤ N ∧
      ((2^p.1:ℕ):ℝ)*((2^p.2.1:ℕ):ℝ)*((2^p.2.2:ℕ):ℝ)*(H:ℝ)^(10*δ) ≤ M := by
  have hsmall := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),hsmall.eventually_ge_atTop (4:ℝ),
    log_le_power (P:ℝ) (η/2) (by positivity)] with H hH hAbs hLog
  change 4 ≤ (H:ℝ)^(1/4:ℝ) at hAbs
  rw [Real.rpow_natCast] at hLog
  intro a Z M N D U V W hN hNhi hNM hD he hU hV hW p hp
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  have hx0 := zero_lt_one.trans hx
  let n := log (N:ℝ)/log (H:ℝ)
  let Q : ℕ := 2^p.1
  let R : ℕ := 2^p.2.1
  let S : ℕ := 2^p.2.2
  obtain ⟨hQ,hR,hS,hProd⟩ := group_scales hH.le he hp
  change (Q:ℝ) ≤ U*(H:ℝ)^σ at hQ
  change (R:ℝ) ≤ V at hR
  change (S:ℝ) ≤ W at hS
  change ((Q*R*S:ℕ):ℝ) ≤ D at hProd
  push_cast at hProd
  have hn : (H:ℝ)^n = N := short_exponent hH hN
  have hn0 : 0 ≤ n := (Real.rpow_le_rpow_left_iff hx).mp
    (by simpa only [Real.rpow_zero,hn] using (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N))
  have hQ' : (Q:ℝ) ≤ (H:ℝ)^(n-η/4) := by
    refine hQ.trans ((mul_le_mul_of_nonneg_right hU (by positivity)).trans ?_)
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hR' := hR.trans hV
  have hS' := hS.trans hW
  change (Q:ℝ) ≤ (H:ℝ)^(n-η/4) ∧ (R:ℝ) ≤ (H:ℝ)^(3/8-n) ∧ (S:ℝ) ≤ (H:ℝ)^(1/4-η/2) ∧
    4*(R*S) ≤ H ∧ (Q:ℝ)*(H:ℝ)^(η/4) ≤ N ∧
    (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M
  refine ⟨hQ',hR',hS',?_,?_,?_⟩
  · have hrs : (R:ℝ)*S ≤ (H:ℝ)^(3/4:ℝ) := by
      refine (mul_le_mul hR' hS' (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have hrsh : 4*((R:ℝ)*S) ≤ H := by
      refine (mul_le_mul hAbs hrs (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx0,show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one]
    exact_mod_cast hrsh
  · refine (mul_le_mul_of_nonneg_right hQ' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx0,show n-η/4+η/4 = n by ring]
    exact hn
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN)
    calc
      ((Q:ℝ)*R*S*(H:ℝ)^(10*δ))*N
          ≤ ((H:ℝ)^(5/8-η)*(H:ℝ)^(10*δ))*(H:ℝ)^(3/8:ℝ) := by
            gcongr
            exact hProd.trans hD
      _ ≤ (H:ℝ)^(1-η/2) := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ ≤ (H:ℝ)/log H^P := by
        apply (le_div_iff₀ (pow_pos (Real.log_pos hx) _)).2
        refine (mul_le_mul_of_nonneg_left hLog (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hx0,show 1-η/2+η/2 = 1 by ring,Real.rpow_one]
      _ ≤ (M:ℝ)*N := hNM

end Pascal.Rough

end SourceRoughGroupWindows

end PsLibPRough056Scope
