import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmoothPeriodic
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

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
  sum_nonneg fun m _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _)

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
    <;> ring
  have h2' : ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤
      16*C₂*Y*W^7 := by
    refine h2.trans ?_
    have he := pow_le_pow_left₀ (norm_nonneg _) hE 2
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hqτ hC₂.le) he (by positivity)
      (by positivity)
    refine hh.trans_eq ?_
    unfold Y
    field_simp
    <;> ring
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
