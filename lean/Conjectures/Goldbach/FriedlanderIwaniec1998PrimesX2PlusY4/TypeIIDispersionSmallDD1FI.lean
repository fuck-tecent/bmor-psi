import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDTruncFI

/-!
# Type II Dispersion Small-Modulus Main-Term Difference: The `d = 1` Term

Proves `bonf_main_diff_d1_bound`: the `d = 1` main-term difference
`∏_{p ≤ P₀} localF2NonJac - ∏_{p ≤ P₀} localF0` summed over `superGoodOffPos` is at most
`(1 / 16) * (D₁ * √x / (576 * (Real.log x) ^ 42))`.

Method:
1. Telescope `∏_{p ∈ S} f p - ∏_{p ∈ S} g p` over `p* ∈ oddPrimesLe P₀`.
2. Pick `e* = d1Exp P₀ p* ≥ 4` minimal with `P₀^3 < p*^{e*}` (`p*^{e*} ≤ P₀^4`), so
   `¬ (p*^{e*} ∣ gCross z₁ z₂)` holds identically on `superGoodOffPos` (zero tail!).
3. Replace the complementary product `∏_{p < p*} localF2NonJac * ∏_{p > p*} localF0` by
   `baseC0_ex * B_U(z₁) * B_U(z₂) * truncBaseGNEx * prodTruncRatio` with `M₁ = ⌊L^800⌋₊`,
   `M₂ = P₀^4`, `H_gn = ⌊L^600⌋₊`.
4. Extend from `superGoodOffPos` to `gBoxAll ×ˢ gBoxAll` using the `gCross = 0` diagonal bound
   (at most `32 * D₁` primitive pairs) and `sum_off_superGood_tau_sq_le` (since `d1DiffModVal = 0`
   whenever `p* ∤ gCross`, at most `ω(Δ) ≤ 4 * L` primes are active).
5. Close every modular block `(Q₁, Q₂) = (a₀ * a₁^2 * a₂ * natRad a₂, p*^{e*})` via
   `norm_sum_gBoxAll_arch_fejer_zero_mean_le`, `sum_gMod_units_localS2Mod_sub_S0_eq_zero`, and
   `sum_gMod_units_jacobi_eq_zero`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Product Telescoping, `d1Exp`, and `d1DiffModVal` -/

/-- Exact telescoping identity for the difference of two finite products over `S : Finset ℕ`. -/
lemma finset_prod_sub_prod_eq_sum (S : Finset ℕ) (f g : ℕ → ℝ) :
    (∏ p ∈ S, f p) - (∏ p ∈ S, g p) =
      ∑ p ∈ S, (f p - g p) * (∏ q ∈ S.filter (· < p), f q) * (∏ q ∈ S.filter (p < ·), g q) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hnot : m ∉ s := fun h => lt_irrefl m (hm m h)
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.sum_insert hnot]
    have hlt_m : (insert m s).filter (· < m) = s := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hq, hlt⟩; exact absurd hlt (lt_irrefl _); exact hq
      · intro hq; exact ⟨Or.inr hq, hm q hq⟩
    have hgt_m : (insert m s).filter (m < ·) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hq) hgt; exact lt_irrefl _ hgt
      exact lt_asymm hgt (hm q hq)
    have hlt_s : ∀ p ∈ s, (insert m s).filter (· < p) = s.filter (· < p) := fun p hp => by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hq, hlt⟩; exact absurd hlt (not_lt.mpr (hm p hp).le); exact ⟨hq, hlt⟩
      · rintro ⟨hq, hlt⟩; exact ⟨Or.inr hq, hlt⟩
    have hgt_s : ∀ p ∈ s, (insert m s).filter (p < ·) = insert m (s.filter (p < ·)) := fun p hp => by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hq, hgt⟩; exact Or.inl rfl; exact Or.inr ⟨hq, hgt⟩
      · rintro (rfl | ⟨hq, hgt⟩); exact ⟨Or.inl rfl, hm p hp⟩; exact ⟨Or.inr hq, hgt⟩
    rw [hlt_m, hgt_m, Finset.prod_empty, mul_one]
    have hsum_s :
        ∑ p ∈ s, (f p - g p) * (∏ q ∈ (insert m s).filter (· < p), f q) *
            (∏ q ∈ (insert m s).filter (p < ·), g q) =
        g m * ∑ p ∈ s, (f p - g p) * (∏ q ∈ s.filter (· < p), f q) * (∏ q ∈ s.filter (p < ·), g q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hlt_s p hp, hgt_s p hp, Finset.prod_insert (by simp only [Finset.mem_filter]; exact fun h => hnot h.1)]
      ring
    rw [hsum_s, ← ih]; ring

/-- Minimal exponent `e ≥ 4` with `P₀^3 < p^e` for a prime `p` (defaults to `4` if `p < 2`). -/
noncomputable def d1Exp (P₀ p : ℕ) : ℕ :=
  if h : 2 ≤ p then
    Nat.find (⟨max 4 (P₀ ^ 3 + 1), le_max_left _ _, by
      calc P₀ ^ 3 < P₀ ^ 3 + 1 := Nat.lt_succ_self _
        _ ≤ max 4 (P₀ ^ 3 + 1) := le_max_right _ _
        _ < 2 ^ max 4 (P₀ ^ 3 + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ max 4 (P₀ ^ 3 + 1) := Nat.pow_le_pow_left h _⟩ : ∃ e, 4 ≤ e ∧ P₀ ^ 3 < p ^ e)
  else 4

lemma d1Exp_spec {P₀ p : ℕ} (hp : p.Prime) :
    4 ≤ d1Exp P₀ p ∧ P₀ ^ 3 < p ^ d1Exp P₀ p := by
  unfold d1Exp; rw [dif_pos hp.two_le]
  exact Nat.find_spec (⟨max 4 (P₀ ^ 3 + 1), le_max_left _ _, by
    calc P₀ ^ 3 < P₀ ^ 3 + 1 := Nat.lt_succ_self _
      _ ≤ max 4 (P₀ ^ 3 + 1) := le_max_right _ _
      _ < 2 ^ max 4 (P₀ ^ 3 + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ max 4 (P₀ ^ 3 + 1) := Nat.pow_le_pow_left hp.two_le _⟩ : ∃ e, 4 ≤ e ∧ P₀ ^ 3 < p ^ e)

lemma pow_d1Exp_le {P₀ p : ℕ} (hp : p.Prime) (hle : p ≤ P₀) :
    p ^ d1Exp P₀ p ≤ P₀ ^ 4 := by
  have hspec := d1Exp_spec (P₀ := P₀) hp
  by_cases h4 : d1Exp P₀ p = 4
  · rw [h4]; exact Nat.pow_le_pow_left hle 4
  · have hgt : 4 < d1Exp P₀ p := by omega
    have hprev : p ^ (d1Exp P₀ p - 1) ≤ P₀ ^ 3 := by
      have hEx : ∃ e, 4 ≤ e ∧ P₀ ^ 3 < p ^ e := ⟨max 4 (P₀ ^ 3 + 1), le_max_left _ _, by
        calc P₀ ^ 3 < P₀ ^ 3 + 1 := Nat.lt_succ_self _
          _ ≤ max 4 (P₀ ^ 3 + 1) := le_max_right _ _
          _ < 2 ^ max 4 (P₀ ^ 3 + 1) := Nat.lt_two_pow_self
          _ ≤ p ^ max 4 (P₀ ^ 3 + 1) := Nat.pow_le_pow_left hp.two_le _⟩
      have hgt' : 4 < Nat.find hEx := by simpa [d1Exp, dif_pos hp.two_le] using hgt
      have hmin : ¬ (4 ≤ Nat.find hEx - 1 ∧ P₀ ^ 3 < p ^ (Nat.find hEx - 1)) :=
        Nat.find_min hEx (by omega)
      have hle' : p ^ (Nat.find hEx - 1) ≤ P₀ ^ 3 := by
        by_contra hbig; push Not at hbig; exact hmin ⟨by omega, hbig⟩
      simpa [d1Exp, dif_pos hp.two_le] using hle'
    have hsplit : p ^ d1Exp P₀ p = p * p ^ (d1Exp P₀ p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    calc p * p ^ (d1Exp P₀ p - 1) ≤ P₀ * P₀ ^ 3 := Nat.mul_le_mul hle hprev
      _ = P₀ ^ 4 := by ring

lemma d1Exp_le_real {P₀ p : ℕ} (hp : p.Prime) (hP₀ : 2 ≤ P₀) :
    (d1Exp P₀ p : ℝ) ≤ 5 * Real.log (P₀ : ℝ) + 4 := by
  have hspec := d1Exp_spec (P₀ := P₀) hp
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
  have hlogP0_nn : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀))
  by_cases h4 : d1Exp P₀ p = 4
  · rw [h4]; push_cast; linarith
  · have hgt : 4 < d1Exp P₀ p := by omega
    have hprev : p ^ (d1Exp P₀ p - 1) ≤ P₀ ^ 3 := by
      have hEx : ∃ e, 4 ≤ e ∧ P₀ ^ 3 < p ^ e := ⟨max 4 (P₀ ^ 3 + 1), le_max_left _ _, by
        calc P₀ ^ 3 < P₀ ^ 3 + 1 := Nat.lt_succ_self _
          _ ≤ max 4 (P₀ ^ 3 + 1) := le_max_right _ _
          _ < 2 ^ max 4 (P₀ ^ 3 + 1) := Nat.lt_two_pow_self
          _ ≤ p ^ max 4 (P₀ ^ 3 + 1) := Nat.pow_le_pow_left hp.two_le _⟩
      have hgt' : 4 < Nat.find hEx := by simpa [d1Exp, dif_pos hp.two_le] using hgt
      have hmin : ¬ (4 ≤ Nat.find hEx - 1 ∧ P₀ ^ 3 < p ^ (Nat.find hEx - 1)) :=
        Nat.find_min hEx (by omega)
      have hle' : p ^ (Nat.find hEx - 1) ≤ P₀ ^ 3 := by
        by_contra hbig; push Not at hbig; exact hmin ⟨by omega, hbig⟩
      simpa [d1Exp, dif_pos hp.two_le] using hle'
    have h2pow : (2 : ℝ) ^ (d1Exp P₀ p - 1) ≤ (P₀ : ℝ) ^ 3 := by
      have hN : 2 ^ (d1Exp P₀ p - 1) ≤ P₀ ^ 3 := (Nat.pow_le_pow_left hp.two_le _).trans hprev
      exact_mod_cast hN
    have hlog_le : ((d1Exp P₀ p - 1 : ℕ) : ℝ) * Real.log 2 ≤ 3 * Real.log (P₀ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsub_cast : ((d1Exp P₀ p - 1 : ℕ) : ℝ) = (d1Exp P₀ p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hlog_le
    have hge4 : (4 : ℝ) ≤ (d1Exp P₀ p : ℝ) := by exact_mod_cast hspec.1
    nlinarith only [hlog_le, hlog2, hlogP0_nn, hge4]

lemma not_pow_d1Exp_dvd_of_hsq {P₀ p : ℕ} (hp : p.Prime) (hle : p ≤ P₀) {Δ : ℤ}
    (hsq : ∀ s : ℕ, P₀ < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ Δ) :
    ¬ ((p ^ d1Exp P₀ p : ℕ) : ℤ) ∣ Δ := by
  intro hdvd
  have hspec := d1Exp_spec (P₀ := P₀) hp
  set e := d1Exp P₀ p
  set s := p ^ (e / 2)
  have hs_dvd : s ^ 2 ∣ p ^ e := by
    dsimp only [s]; rw [← pow_mul]; exact Nat.pow_dvd_pow p (by omega)
  have hs_gt : P₀ < s := by
    have hmul : P₀ ^ 2 * p < s ^ 2 * p := by
      calc P₀ ^ 2 * p ≤ P₀ ^ 2 * P₀ := Nat.mul_le_mul_left _ hle
        _ = P₀ ^ 3 := by ring
        _ < p ^ e := hspec.2
        _ ≤ p ^ (2 * (e / 2) + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        _ = s ^ 2 * p := by dsimp only [s]; rw [pow_succ, mul_comm 2 (e / 2), pow_mul]
    have hsq_lt : P₀ ^ 2 < s ^ 2 := Nat.lt_of_mul_lt_mul_right hmul
    nlinarith
  exact hsq s hs_gt (dvd_trans (Int.natCast_dvd_natCast.mpr hs_dvd) hdvd)

/-- Modular value of `localF2NonJac - localF0` at prime `p` modulo `p^e`. -/
noncomputable def d1DiffModVal (p e : ℕ) [NeZero (p ^ e)] (z₁ : GaussianInt)
    (u₂ : ZMod (p ^ e) × ZMod (p ^ e)) : ℝ :=
  let Δm : ZMod (p ^ e) := (z₁.re : ZMod (p ^ e)) * u₂.2 - (z₁.im : ZMod (p ^ e)) * u₂.1
  ((localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) - (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ)) /
    ((p ^ e : ℝ) ^ 2) -
  (if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val ∧ ¬ (p : ℤ) ∣ z₁.re then
    (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * (u₂.1.val : ℤ)) p : ℝ)
  else 0)

/-- Exact evaluation of `d1DiffModVal` at `zToModPair p e z₂` whenever `¬ (p^e ∣ gCross z₁ z₂)`. -/
lemma d1DiffModVal_eq_local_diff {P₀ p e : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ P₀) (he : 2 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hnd : ¬ ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂) :
    d1DiffModVal p e z₁ (zToModPair p e z₂) =
      localF2NonJac P₀ z₁ z₂ p - localF0 P₀ z₁ z₂ p := by
  have he1 : 1 ≤ e := by omega
  have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hp2_pe : p ^ 2 ∣ p ^ e := Nat.pow_dvd_pow p he
  set Δm : ZMod (p ^ e) :=
    (z₁.re : ZMod (p ^ e)) * (zToModPair p e z₂).2 - (z₁.im : ZMod (p ^ e)) * (zToModPair p e z₂).1
  have hΔm_eq : Δm = (gCross z₁ z₂ : ZMod (p ^ e)) := by
    dsimp only [Δm, zToModPair, gCross]; push_cast; ring
  have hdvd_p_iff : p ∣ Δm.val ↔ (p : ℤ) ∣ gCross z₁ z₂ := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hp_pe (ZMod p)),
        ZMod.natCast_zmod_val, hΔm_eq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdvd_p2_iff : p ^ 2 ∣ Δm.val ↔ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hp2_pe (ZMod (p ^ 2))),
        ZMod.natCast_zmod_val, hΔm_eq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcross_ne : gCross z₁ z₂ ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
  have hΔ_ne : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcross_ne
  have hval1_iff : padicValNat p (gCross z₁ z₂).natAbs = 1 ↔
      (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : (p : ℤ) ∣ gCross z₁ z₂ ↔ 1 ≤ padicValNat p (gCross z₁ z₂).natAbs := by
      rw [Int.natCast_dvd]
      conv_lhs => rw [← pow_one p]
      rw [hp.pow_dvd_iff_le_factorization hΔ_ne, Nat.factorization_def _ hp, Nat.padicValNat_def]
    have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ↔ 2 ≤ padicValNat p (gCross z₁ z₂).natAbs := by
      rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization hΔ_ne, Nat.factorization_def _ hp, Nat.padicValNat_def]
    rw [h1, h2]; omega
  have hjac_eq : jacobiSym (z₁.re * ((zToModPair p e z₂).1.val : ℤ)) p =
      jacobiSym (z₁.re * z₂.re) p := by
    have hcongr : (((zToModPair p e z₂).1.val : ℤ) : ZMod p) = (z₂.re : ZMod p) := by
      rw [show (((zToModPair p e z₂).1.val : ℤ) : ZMod p) = (((zToModPair p e z₂).1.val : ℕ) : ZMod p) by push_cast; rfl]
      rw [← map_natCast (ZMod.castHom hp_pe (ZMod p)), ZMod.natCast_zmod_val]
      simp [zToModPair]
    have hmul : ((z₁.re * ((zToModPair p e z₂).1.val : ℤ) : ℤ) : ZMod p) = ((z₁.re * z₂.re : ℤ) : ZMod p) := by
      rw [Int.cast_mul, Int.cast_mul, hcongr]
    exact jacobiSym.mod_left' (by
      have hdiv : (p : ℤ) ∣ z₁.re * ((zToModPair p e z₂).1.val : ℤ) - z₁.re * z₂.re := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmul, sub_self]
      exact (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hdiv)).symm)
  unfold d1DiffModVal; dsimp only
  rw [sub_div, ← localF2_eq_localS2Mod_div hp hodd hle he1 hz₁ hz₂ hnd,
      ← localF0_eq_localS0Mod_div hp hle he1 z₁ z₂]
  have hcond_iff : (p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val ∧ ¬ (p : ℤ) ∣ z₁.re) ↔
      (padicValNat p (gCross z₁ z₂).natAbs = 1 ∧ ¬ (p : ℤ) ∣ z₁.re) := by
    rw [hdvd_p_iff, hdvd_p2_iff, hval1_iff]; tauto
  change localF2 P₀ z₁ z₂ p - localF0 P₀ z₁ z₂ p -
      (if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val ∧ ¬ (p : ℤ) ∣ z₁.re then
        (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * ((zToModPair p e z₂).1.val : ℤ)) p : ℝ) else 0) = _
  by_cases hcond : padicValNat p (gCross z₁ z₂).natAbs = 1 ∧ ¬ (p : ℤ) ∣ z₁.re
  · rw [if_pos (hcond_iff.mpr hcond), hjac_eq,
        localF2_le_P0_of_exact_dvd hp hodd hle hz₂ hcond.1 hcond.2]
    unfold localF2NonJac; rw [if_pos hcond]; ring
  · rw [if_neg (fun h => hcond (hcond_iff.mp h)), sub_zero]
    unfold localF2NonJac; rw [if_neg hcond]

/-- `d1DiffModVal` vanishes whenever `¬ (p : ℤ) ∣ gCross z₁ z₂`. -/
lemma d1DiffModVal_eq_zero_of_not_dvd {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hndp : ¬ (p : ℤ) ∣ gCross z₁ z₂) :
    d1DiffModVal p e z₁ (zToModPair p e z₂) = 0 := by
  have hnd : ¬ ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂ := fun h =>
    hndp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) h)
  rw [d1DiffModVal_eq_local_diff (P₀ := p) hp hodd le_rfl he hz₁ hz₂ hnd,
      localF2NonJac_eq_baseFactor_of_not_dvd hp le_rfl hndp,
      localF0_eq_baseFactor_of_not_dvd hp le_rfl hndp, sub_self]

/-- Universal uniform bound `|d1DiffModVal p e z₁ u₂| ≤ 2 * e + 3` for ALL `u₂` and primitive `z₁`. -/
lemma abs_d1DiffModVal_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    [NeZero (p ^ e)] {z₁ : GaussianInt} (hz₁ : IsPrimitive z₁)
    (u₂ : ZMod (p ^ e) × ZMod (p ^ e)) :
    |d1DiffModVal p e z₁ u₂| ≤ 2 * (e : ℝ) + 3 := by
  have he1 : 1 ≤ e := by omega
  have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hiff0 : ∀ x : ZMod (p ^ e), p ∣ x.val ↔ ZMod.castHom hp_pe (ZMod p) x = 0 := fun x => by
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have hu₁ : isPrimModP p e (zToModPair p e z₁) := by
    rintro ⟨h1, h2⟩
    have h1' : (p : ℤ) ∣ z₁.re := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := (hiff0 _).mp h1; simpa [zToModPair] using this
    have h2' : (p : ℤ) ∣ z₁.im := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := (hiff0 _).mp h2; simpa [zToModPair] using this
    have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp h1') (Int.natCast_dvd.mp h2')
    rw [hz₁] at hg; exact hp.not_dvd_one hg
  have hs2_bd : 0 ≤ (localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ∧
      (localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ≤ 2 * (e : ℝ) + 1 := by
    by_cases hu₂ : isPrimModP p e u₂
    · exact localS2Mod_div_le hp hodd he1 _ _ hu₁ hu₂
    · have hemp : validWModPair p e (zToModPair p e z₁) u₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        have h3 := (Finset.mem_filter.mp hw).2.2.2
        have hnot2 : p ∣ u₂.1.val ∧ p ∣ u₂.2.val := by by_contra h; exact hu₂ h
        apply h3
        simp only [gMulModPair, hiff0, map_sub, map_add, map_mul,
          (hiff0 _).mp hnot2.1, (hiff0 _).mp hnot2.2, mul_zero, sub_self, add_zero, and_self]
      unfold localS2Mod
      rw [hemp, Finset.sum_empty, Int.cast_zero, zero_div]
      exact ⟨le_rfl, by positivity⟩
  have hs0_bd : 0 ≤ (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ∧
      (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ≤ 1 := by
    unfold localS0Mod
    have hcard_le : (validWModPair p e (zToModPair p e z₁) u₂).card ≤ (p ^ e) ^ 2 := by
      calc (validWModPair p e (zToModPair p e z₁) u₂).card
          ≤ (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = (p ^ e) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    have hcardR : ((validWModPair p e (zToModPair p e z₁) u₂).card : ℝ) ≤ ((p ^ e : ℝ) ^ 2) := by
      exact_mod_cast hcard_le
    refine ⟨div_nonneg (by positivity) (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos (pow_pos (by exact_mod_cast hp.pos) e))]
    simpa only [Int.cast_natCast] using hcardR
  have hif_bd : |if p ∣ ((z₁.re : ZMod (p ^ e)) * u₂.2 - (z₁.im : ZMod (p ^ e)) * u₂.1).val ∧
      ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ e)) * u₂.2 - (z₁.im : ZMod (p ^ e)) * u₂.1).val ∧ ¬ (p : ℤ) ∣ z₁.re
      then (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * (u₂.1.val : ℤ)) p : ℝ) else 0| ≤ 1 := by
    split_ifs
    · rw [abs_mul]
      have h1 : |1 - 1 / (p : ℝ)| ≤ 1 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        have hd : 0 ≤ 1 / (p : ℝ) := by positivity
        have hd1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hp1
        rw [abs_of_nonneg (by linarith)]; linarith
      have h2 : |(jacobiSym (z₁.re * (u₂.1.val : ℤ)) p : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy (z₁.re * (u₂.1.val : ℤ)) p with h | h | h <;> rw [h] <;> norm_num
      have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one; linarith
    · rw [abs_zero]; norm_num
  unfold d1DiffModVal
  rw [sub_div]
  have hdiff_le : |(localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) -
      (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2)| ≤ 2 * (e : ℝ) + 2 := by
    rw [abs_le]; constructor <;> linarith [hs2_bd.1, hs2_bd.2, hs0_bd.1, hs0_bd.2, show (0 : ℝ) ≤ (e : ℝ) by positivity]
  calc |(localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) -
        (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) - _|
      ≤ |(localS2Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) -
          (localS0Mod p e (zToModPair p e z₁) u₂ : ℝ) / ((p ^ e : ℝ) ^ 2)| + |_| := abs_sub _ _
    _ ≤ (2 * (e : ℝ) + 2) + 1 := add_le_add hdiff_le hif_bd
    _ = 2 * (e : ℝ) + 3 := by ring

/-- Exact vanishing of the unit-group average of `d1DiffModVal` over `GMod (p^e)ˣ`. -/
lemma sum_gMod_units_d1DiffModVal_eq_zero {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    [NeZero (p ^ e)] [Fintype (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))]
    {z₁ γ : GaussianInt} (hz₁ : IsPrimitive z₁) (hγ : IsPrimitive γ) :
    (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
      (d1DiffModVal p e z₁
        (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℂ)) = 0 := by
  have he1 : 1 ≤ e := by omega
  unfold d1DiffModVal
  simp only [Complex.ofReal_sub, Finset.sum_sub_distrib]
  have h1 : (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
      ((((localS2Mod p e (zToModPair p e z₁)
          (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℝ) -
        (localS0Mod p e (zToModPair p e z₁)
          (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℝ)) /
        ((p ^ e : ℝ) ^ 2) : ℝ) : ℂ)) = 0 := by
    have hZ := sum_gMod_units_localS2Mod_sub_S0_eq_zero hp hodd he1 hz₁ hγ
    have hC : (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
        (((localS2Mod p e (zToModPair p e z₁)
            (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) -
          localS0Mod p e (zToModPair p e z₁)
            (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℤ) : ℂ))) = 0 := by
      exact_mod_cast hZ
    have hrew : ∀ r, ((((localS2Mod p e (zToModPair p e z₁)
          (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℝ) -
        (localS0Mod p e (zToModPair p e z₁)
          (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℝ)) /
        ((p ^ e : ℝ) ^ 2) : ℝ) : ℂ) =
        (((localS2Mod p e (zToModPair p e z₁)
            (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) -
          localS0Mod p e (zToModPair p e z₁)
            (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) : ℤ) : ℂ)) /
        ((((p ^ e : ℝ) ^ 2) : ℝ) : ℂ) := fun r => by push_cast; rfl
    simp_rw [hrew, ← Finset.sum_div, hC, zero_div]
  have h2 : (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
      ((if p ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
          (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
        ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
          (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
        ¬ (p : ℤ) ∣ z₁.re
        then (1 - 1 / (p : ℝ)) *
          (jacobiSym (z₁.re * ((gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1.val : ℤ)) p : ℝ)
        else 0 : ℝ) : ℂ)) = 0 := by
    by_cases hre : ¬ (p : ℤ) ∣ z₁.re
    · have hj := sum_gMod_units_jacobi_eq_zero hp hodd he z₁ γ
      have hrew : ∀ r,
          ((if p ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
              (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
            ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
              (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
            ¬ (p : ℤ) ∣ z₁.re
            then (1 - 1 / (p : ℝ)) *
              (jacobiSym (z₁.re * ((gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1.val : ℤ)) p : ℝ)
            else 0 : ℝ) : ℂ) =
          (((1 - 1 / (p : ℝ)) : ℝ) : ℂ) *
            (if p ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
                (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
              ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
                (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val
              then (jacobiSym (z₁.re * ((gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1.val : ℤ)) p : ℂ)
              else 0) := fun r => by
        by_cases hc : p ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
            (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val ∧
            ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).2 -
            (z₁.im : ZMod (p ^ e)) * (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)).1).val
        · rw [if_pos ⟨hc.1, hc.2, hre⟩, if_pos hc]; push_cast; rfl
        · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]; simp
      simp_rw [hrew, ← Finset.mul_sum]; rw [hj, mul_zero]
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (fun h => hre h.2.2), Complex.ofReal_zero]
  rw [h1, h2, sub_zero]

/-! ### Section 2: Elementary `archMain` and `gCross = 0` Diagonal Bounds -/

/-- Pointwise bound on `|archMain|` for `z₁, z₂ ∈ gBoxAll D₀ D₁`. -/
lemma abs_archMain_le_of_mem_gBoxAll {D₀ D₁ M₀ M₁ k : ℕ} {δ_ang : ℝ}
    (hδ0 : 0 < δ_ang) (hδ2 : δ_ang ≤ 1 / 2)
    (hD₀ : 1 ≤ D₀) (hD₁₂ : D₁ ≤ 2 * D₀) {z₁ z₂ : GaussianInt}
    (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    |archMain k δ_ang M₀ M₁ z₁ z₂| ≤
      2 * Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) / Real.sqrt (D₁ : ℝ) := by
  rw [abs_of_nonneg (archMain_nonneg k δ_ang M₀ M₁ z₁ z₂)]
  have hle := archMain_le (k := k) (M₀ := M₀) (M₁ := M₁) hδ0 hδ2 hD₀ hz₁ hz₂
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ (by
    have h1 := (mem_gBoxAll_iff.mp hz₁).2.2.1; have h2 := (mem_gBoxAll_iff.mp hz₁).2.2.2; omega)
  have hlog_nn : 0 ≤ Real.log (2 / δ_ang) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsq : Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt (D₀ : ℝ) := by
    have h1 : (D₁ : ℝ) ≤ 4 * (D₀ : ℝ) := by
      have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
      linarith [show (0 : ℝ) ≤ (D₀ : ℝ) by positivity]
    calc Real.sqrt (D₁ : ℝ) ≤ Real.sqrt (4 * (D₀ : ℝ)) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (D₀ : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  refine hle.trans ?_
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hD₀)) (Real.sqrt_pos.mpr (by exact_mod_cast hD₁))]
  have hnum_nn : 0 ≤ Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) := by positivity
  calc Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) * Real.sqrt (D₁ : ℝ)
      ≤ Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) * (2 * Real.sqrt (D₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq hnum_nn
    _ = 2 * Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) * Real.sqrt (D₀ : ℝ) := by ring

/-- Primitive pairs `(z₁, z₂) ∈ gBoxAll ×ˢ gBoxAll` with `gCross z₁ z₂ = 0` satisfy `z₂ = ± z₁`,
so there are at most `32 * D₁` such diagonal pairs. -/
lemma card_gBoxAll_gCross_zero_le {D₀ D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0)).card : ℝ) ≤
      32 * (D₁ : ℝ) := by
  have hsub : (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0) ⊆
      (gBoxAll D₀ D₁).biUnion (fun z₁ => ({(z₁, z₁), (z₁, -z₁)} : Finset (GaussianInt × GaussianInt))) := by
    intro ⟨z₁, z₂⟩ hzz
    rcases Finset.mem_filter.mp hzz with ⟨hprod, hcr⟩
    rcases Finset.mem_product.mp hprod with ⟨hz₁, hz₂⟩
    have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
    have hmul_eq : z₁.re * z₂.im = z₁.im * z₂.re := by unfold gCross at hcr; linarith
    have hcop₁ : Nat.Coprime z₁.re.natAbs z₁.im.natAbs := hp₁
    have hcop₂ : Nat.Coprime z₂.re.natAbs z₂.im.natAbs := hp₂
    have hd1 : z₁.re.natAbs ∣ z₂.re.natAbs := by
      have h1 : z₁.re.natAbs ∣ z₁.im.natAbs * z₂.re.natAbs := by
        refine ⟨z₂.im.natAbs, ?_⟩
        have := congrArg Int.natAbs hmul_eq
        simpa [Int.natAbs_mul] using this.symm
      exact hcop₁.dvd_of_dvd_mul_left h1
    have hd2 : z₂.re.natAbs ∣ z₁.re.natAbs := by
      have h1 : z₂.re.natAbs ∣ z₂.im.natAbs * z₁.re.natAbs := by
        refine ⟨z₁.im.natAbs, ?_⟩
        have := congrArg Int.natAbs hmul_eq
        simpa [Int.natAbs_mul, mul_comm] using this
      exact hcop₂.dvd_of_dvd_mul_left h1
    have hre_abs : z₁.re.natAbs = z₂.re.natAbs := Nat.dvd_antisymm hd1 hd2
    have hdi1 : z₁.im.natAbs ∣ z₂.im.natAbs := by
      have h1 : z₁.im.natAbs ∣ z₁.re.natAbs * z₂.im.natAbs := by
        refine ⟨z₂.re.natAbs, ?_⟩
        have := congrArg Int.natAbs hmul_eq
        simpa [Int.natAbs_mul] using this
      exact hcop₁.symm.dvd_of_dvd_mul_left h1
    have hdi2 : z₂.im.natAbs ∣ z₁.im.natAbs := by
      have h1 : z₂.im.natAbs ∣ z₂.re.natAbs * z₁.im.natAbs := by
        refine ⟨z₁.re.natAbs, ?_⟩
        have := congrArg Int.natAbs hmul_eq
        simpa [Int.natAbs_mul, mul_comm] using this.symm
      exact hcop₂.symm.dvd_of_dvd_mul_left h1
    have him_abs : z₁.im.natAbs = z₂.im.natAbs := Nat.dvd_antisymm hdi1 hdi2
    have hor : z₂ = z₁ ∨ z₂ = -z₁ := by
      rcases Int.natAbs_eq_natAbs_iff.mp hre_abs with hre_eq | hre_neg <;>
      rcases Int.natAbs_eq_natAbs_iff.mp him_abs with him_eq | him_neg
      · left; exact Zsqrtd.ext hre_eq.symm him_eq.symm
      · by_cases hr0 : z₁.re = 0
        · right; apply Zsqrtd.ext; simp [hr0, hre_eq.symm]; simp only [Zsqrtd.im_neg]; omega
        · by_cases hi0 : z₁.im = 0
          · left; apply Zsqrtd.ext; exact hre_eq.symm; simp [hi0, him_neg] at *; omega
          · exfalso; rw [hre_eq, him_neg] at hmul_eq
            have : 2 * (z₂.re * z₂.im) = 0 := by linarith
            have : z₂.re = 0 ∨ z₂.im = 0 := by
              rcases mul_eq_zero.mp (by linarith : z₂.re * z₂.im = 0) with h | h <;> simp [h]
            rcases this with h | h <;> simp [h] at hre_eq him_neg <;> contradiction
      · by_cases hr0 : z₁.re = 0
        · left; apply Zsqrtd.ext; simp [hr0] at hre_neg; omega; exact him_eq.symm
        · by_cases hi0 : z₁.im = 0
          · right; apply Zsqrtd.ext; simp only [Zsqrtd.re_neg]; omega; simp [hi0, him_eq.symm]
          · exfalso; rw [hre_neg, him_eq] at hmul_eq
            rcases mul_eq_zero.mp (by linarith : z₂.re * z₂.im = 0) with h | h <;>
              simp [h] at hre_neg him_eq <;> contradiction
      · right; apply Zsqrtd.ext <;> simp only [Zsqrtd.re_neg, Zsqrtd.im_neg] <;> omega
    refine Finset.mem_biUnion.mpr ⟨z₁, hz₁, ?_⟩
    rcases hor with rfl | rfl <;> simp
  have hcard : ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0)).card ≤
      2 * (gBoxAll D₀ D₁).card := by
    calc _ ≤ ((gBoxAll D₀ D₁).biUnion (fun z₁ => ({(z₁, z₁), (z₁, -z₁)} : Finset (GaussianInt × GaussianInt)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ({(z₁, z₁), (z₁, -z₁)} : Finset (GaussianInt × GaussianInt)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * (gBoxAll D₀ D₁).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbox := card_gBoxAll_le (D₀ := D₀) hD₁
  have h32 : ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0)).card ≤ 32 * D₁ := by omega
  exact_mod_cast h32

/-! ### Section 3: Main `d = 1` Theorem `bonf_main_diff_d1_bound` -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- **Main `d = 1` Main-Term Difference Bound**:
on `superGoodOffPos`, the `d = 1` difference `∏ localF2NonJac - ∏ localF0` contributes at most
`(1 / 16) * (D₁ * √x / (576 * (Real.log x) ^ 42))`. -/
theorem bonf_main_diff_d1_bound :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ((∏ p ∈ oddPrimesLe (P0Clean x), localF2NonJac (P0Clean x) zz.1 zz.2 p) -
                 (∏ p ∈ oddPrimesLe (P0Clean x), localF0 (P0Clean x) zz.1 zz.2 p))| ≤
            (1 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  intro δ hδ0 hδ40
  obtain ⟨C_bad, hCbad_pos, hptr_le⟩ := abs_prodTruncRatio_le
  obtain ⟨X_off, hXoff16, hoff_bd⟩ := sum_off_superGood_tau_sq_le δ hδ0 hδ40
  obtain ⟨X_mod, hXmod16, hmod_bd⟩ := norm_sum_gBoxAll_arch_fejer_zero_mean_le
    (4000 : ℝ) (600 : ℝ) (3500 : ℝ) (by norm_num) (by norm_num) (by norm_num) δ hδ0 hδ40
  -- Collect all asymptotic thresholds in `x`!
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      X_off ≤ x ∧
      X_mod ≤ x ∧
      (10 ^ 6 : ℝ) ≤ Real.log x ∧
      2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ∧
      (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ∧
      (10 ^ 16 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 5 ≤ (Real.log x) ^ ((1 : ℝ) / 2) ∧
      (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ 50 ∧
      (10 ^ 15 : ℝ) * (Real.log x) ^ 3000 ≤ x ^ ((1 : ℝ) / 4) := by
    have hlog := Real.tendsto_log_atTop
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, X_off ≤ x := Filter.eventually_ge_atTop X_off
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, X_mod ≤ x := Filter.eventually_ge_atTop X_mod
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, (10 ^ 6 : ℝ) ≤ Real.log x :=
      hlog.eventually (Filter.eventually_ge_atTop (10 ^ 6))
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 + δ)).eventually
        (Filter.eventually_ge_atTop (2 : ℝ))] with x hx
      exact Nat.le_floor hx
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
        (tendsto_rpow_atTop (show (0 : ℝ) < δ by linarith)).eventually (Filter.eventually_ge_atTop (4 : ℝ))] with x hx16 hxd
      have hx1 : (1 : ℝ) ≤ x := by linarith
      have hx14 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
      have hmul : x ^ ((1 : ℝ) / 4 + δ) = x ^ ((1 : ℝ) / 4) * x ^ δ := Real.rpow_add (by linarith) _ _
      have hgt : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) + 1 ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        rw [hmul]; nlinarith
      linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]
    have h7 : ∀ᶠ x : ℝ in Filter.atTop,
        (10 ^ 16 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 5 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 10 by norm_num)
      let c0 : ℝ := min 1 (1 / ((10 ^ 18 : ℝ) * C_bad + 1))
      have hc0_pos : 0 < c0 := lt_min zero_lt_one (by positivity)
      have ht := hlog.eventually (ho.bound hc0_pos)
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop (Real.exp 1)), ht] with x hl hbd
      have hL_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hl
      have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hl
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at hbd
      have h5 : (Real.log (Real.log x) + 1) ^ 5 ≤ 32 * (Real.log (Real.log x)) ^ 5 := by
        calc (Real.log (Real.log x) + 1) ^ 5 ≤ (2 * Real.log (Real.log x)) ^ 5 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 5
          _ = 32 * (Real.log (Real.log x)) ^ 5 := by ring
      have hpow5 : (Real.log (Real.log x)) ^ 5 ≤ c0 ^ 5 * (Real.log x) ^ ((1 : ℝ) / 2) := by
        have h1' := pow_le_pow_left₀ (by linarith) hbd 5
        rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 10)) 5, ← Real.rpow_mul hL_pos.le] at h1'
        have hexp : (1 : ℝ) / 10 * ((5 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
        rw [hexp] at h1'; exact h1'
      have hc_le : c0 ^ 5 ≤ 1 / ((10 ^ 18 : ℝ) * C_bad + 1) :=
        (pow_le_of_le_one hc0_pos.le (min_le_left _ _) (by norm_num)).trans (min_le_right _ _)
      have hcoef : (10 ^ 16 : ℝ) * C_bad * 32 * c0 ^ 5 ≤ 1 := by
        calc (10 ^ 16 : ℝ) * C_bad * 32 * c0 ^ 5
            ≤ (10 ^ 16 : ℝ) * C_bad * 32 * (1 / ((10 ^ 18 : ℝ) * C_bad + 1)) :=
              mul_le_mul_of_nonneg_left hc_le (by positivity)
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc (10 ^ 16 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 5
          ≤ (10 ^ 16 : ℝ) * C_bad * (32 * (c0 ^ 5 * (Real.log x) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left hpow5 (by norm_num))) (by positivity)
        _ = ((10 ^ 16 : ℝ) * C_bad * 32 * c0 ^ 5) * (Real.log x) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ 1 * (Real.log x) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (Real.log x) ^ ((1 : ℝ) / 2) := one_mul _
    have h8 : ∀ᶠ x : ℝ in Filter.atTop,
        (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ 50 := by
      filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 50 by norm_num)).comp hlog).eventually
        (Filter.eventually_ge_atTop ((10 ^ 15 : ℝ) * (1 + C_bad)))] with x h50
      change (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ (50 : ℝ) at h50
      rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h50
      exact h50
    have h9 : ∀ᶠ x : ℝ in Filter.atTop,
        (10 ^ 15 : ℝ) * (Real.log x) ^ 3000 ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 12000 by norm_num)
      let c0 : ℝ := 1 / (10 ^ 16 : ℝ)
      have hc0_pos : 0 < c0 := by positivity
      filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), ho.bound hc0_pos] with x hx16 hbd
      have hx_pos : 0 < x := by linarith
      have hL_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hbd
      have hp := pow_le_pow_left₀ hL_nn hbd 3000
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 12000)) 3000, ← Real.rpow_mul hx_pos.le,
          show (1 : ℝ) / 12000 * (3000 : ℕ) = 1 / 4 by norm_num] at hp
      have hc_le : c0 ^ 3000 ≤ c0 := pow_le_of_le_one hc0_pos.le (by dsimp only [c0]; norm_num) (by norm_num)
      have hc_prod : (10 ^ 15 : ℝ) * c0 ^ 3000 ≤ 1 := by
        calc (10 ^ 15 : ℝ) * c0 ^ 3000 ≤ (10 ^ 15 : ℝ) * c0 := mul_le_mul_of_nonneg_left hc_le (by positivity)
          _ ≤ 1 := by dsimp only [c0]; norm_num
      calc (10 ^ 15 : ℝ) * (Real.log x) ^ 3000
          ≤ (10 ^ 15 : ℝ) * (c0 ^ 3000 * x ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ((10 ^ 15 : ℝ) * c0 ^ 3000) * x ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 1 * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hc_prod (by positivity)
        _ = x ^ ((1 : ℝ) / 4) := one_mul _
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  obtain ⟨X₁, hX₁⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X₁, le_max_left _ _, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hDM_lo hk hα
  obtain ⟨hx16, hx_off, hx_mod, hL_ge, hfl_ge2, hxD0_lb, hll_bd, hC_L50, hC_x14⟩ :=
    hX₁ x (le_trans (le_max_right 16 X₁) hx)
  set L : ℝ := Real.log x
  set P₀ : ℕ := P0Clean x
  set S : Finset ℕ := oddPrimesLe P₀
  set M₁t : ℕ := ⌊L ^ 800⌋₊
  set M₂t : ℕ := P₀ ^ 4
  set H_gn : ℕ := ⌊L ^ 600⌋₊
  set Budget : ℝ := (D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)
  have hx_pos : 0 < x := by linarith only [hx16]
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith only [hL_ge]
  have hD₀_ge2 : 2 ≤ D₀ := le_trans hfl_ge2 hD₀_lo
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    have h2 := h1.trans (Nat.floor_le hx_pos.le)
    push_cast at h2; exact h2
  have hBudget_nn : 0 ≤ Budget := by positivity
  -- Scale bounds on `P₀, M₁t, M₂t, H_gn`
  have hP0_le_L100 : (P₀ : ℝ) ≤ L ^ 100 := by
    dsimp only [P₀, P0Clean]
    calc (⌊((L ^ 10) ^ 10)⌋₊ : ℝ) ≤ (L ^ 10) ^ 10 := Nat.floor_le (by positivity)
      _ = L ^ 100 := by ring
  have hP0_ge2 : 2 ≤ P₀ := by
    dsimp only [P₀, P0Clean]
    apply Nat.le_floor
    calc (2 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 100 := by norm_num
      _ ≤ L ^ 100 := pow_le_pow_left₀ (by positivity) hL_ge 100
      _ = (L ^ 10) ^ 10 := by ring
  have hM1t_ge1 : 1 ≤ M₁t := Nat.le_floor (one_le_pow₀ hL_ge1)
  have hM1t_le : (M₁t : ℝ) ≤ L ^ 800 := Nat.floor_le (by positivity)
  have hM1t_ge : L ^ 800 / 2 ≤ (M₁t : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 800 := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 800 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ L ^ 800 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL_ge]) 800
    linarith [Nat.lt_floor_add_one (L ^ 800)]
  have hM2t_ge1 : 1 ≤ M₂t := by dsimp only [M₂t]; exact Nat.one_le_pow 4 P₀ (by omega)
  have hM2t_le : (M₂t : ℝ) ≤ L ^ 400 := by
    dsimp only [M₂t]; push_cast
    calc (P₀ : ℝ) ^ 4 ≤ (L ^ 100) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP0_le_L100 4
      _ = L ^ 400 := by ring
  have hH_ge1 : 1 ≤ H_gn := Nat.le_floor (one_le_pow₀ hL_ge1)
  have hH_le : (H_gn : ℝ) ≤ L ^ 600 := Nat.floor_le (by positivity)
  have hH_ge : L ^ 600 / 2 ≤ (H_gn : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 600 := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ L ^ 600 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL_ge]) 600
    linarith [Nat.lt_floor_add_one (L ^ 600)]
  have hS_card : (S.card : ℝ) ≤ L ^ 100 := by
    have hsub : S ⊆ Finset.Icc 1 P₀ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(mem_oddPrimesLe_iff.mp hp).1.pos, (mem_oddPrimesLe_iff.mp hp).2.2⟩
    have hc : S.card ≤ P₀ := (Finset.card_le_card hsub).trans (by simp)
    exact (show (S.card : ℝ) ≤ (P₀ : ℝ) by exact_mod_cast hc).trans hP0_le_L100
  have hlogM1_le : Real.log (M₁t : ℝ) + 1 ≤ 800 * (Real.log L + 1) := by
    have h1 : Real.log (M₁t : ℝ) ≤ Real.log (L ^ 800) :=
      Real.log_le_log (by exact_mod_cast hM1t_ge1) hM1t_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hM2_rpow : (M₂t : ℝ) ^ ((1 : ℝ) / 1000) ≤ L ^ ((2 : ℝ) / 5) := by
    calc (M₂t : ℝ) ^ ((1 : ℝ) / 1000)
        ≤ (L ^ 400) ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (Nat.cast_nonneg _) hM2t_le (by norm_num)
      _ = (L ^ (400 : ℝ)) ^ ((1 : ℝ) / 1000) := by
          rw [show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = L ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
  have hlog_L_le : Real.log L + 1 ≤ L := by
    have := Real.log_le_sub_one_of_pos hL_pos; linarith
  have hlogM1_le_L : Real.log (M₁t : ℝ) + 1 ≤ 800 * L := by linarith only [hlogM1_le, hlog_L_le]
  -- Define `S₂ p*`, `S₀ p*`, `C0_ex p*`, `approxTerm p* z₁ z₂`, `W_raw`, `W_d1`
  let S₂ (p : ℕ) : Finset ℕ := S.filter (· < p)
  let S₀ (p : ℕ) : Finset ℕ := S.filter (p < ·)
  let C0_ex (p : ℕ) : ℝ := ∏ q ∈ S \ {p}, (1 - 1 / (q : ℝ) ^ 2)
  have hC0_bd : ∀ p : ℕ, 0 ≤ C0_ex p ∧ C0_ex p ≤ 1 := fun p => by
    have hq_bd : ∀ q ∈ S \ {p}, 0 ≤ (1 - 1 / (q : ℝ) ^ 2) ∧ (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := fun q hq => by
      have hqm := mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hq).1
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have hp2 := hqm.1.two_le; rcases hqm.2.1 with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ q)
      have h1q : 1 / (q : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hq3]
      exact ⟨by linarith only [h1q], by linarith only [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity]⟩
    exact ⟨Finset.prod_nonneg fun q hq => (hq_bd q hq).1,
      (Finset.prod_le_prod₀ (fun q hq => (hq_bd q hq).1) (fun q hq => (hq_bd q hq).2)).trans_eq Finset.prod_const_one⟩
  have hS20_disj : ∀ p : ℕ, Disjoint (S₂ p) (S₀ p) := fun p => by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hS20_union : ∀ p : ℕ, S₂ p ∪ S₀ p = S \ {p} := fun p => by
    ext q; simp only [S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hS, hlt⟩ | ⟨hS, hgt⟩) <;> exact ⟨hS, by omega⟩
    · rintro ⟨hS, hne⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inl ⟨hS, h⟩; exact Or.inr ⟨hS, h⟩
  have hbase_factor_prod : ∀ p : ℕ, ∀ z₁ z₂ : GaussianInt,
      ∏ q ∈ S \ {p}, baseFactor q z₁ z₂ =
        C0_ex p * (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
          (∏ q ∈ S \ {p}, baseGN q z₁ z₂) := fun p z₁ z₂ => by
    dsimp only [C0_ex]
    have h1 : ∀ q, baseFactor q z₁ z₂ = (1 - 1 / (q : ℝ) ^ 2) * baseU q z₁ * baseU q z₂ * baseGN q z₁ z₂ := fun _ => rfl
    simp_rw [h1, Finset.prod_mul_distrib]
  -- Pointwise `archMain` bound at `δ_ang = 1 / L^44`: `≤ 100 * L * √(2 M₁) / √D₁`
  have harch_bd : ∀ z₁ ∈ gBoxAll D₀ D₁, ∀ z₂ ∈ gBoxAll D₀ D₁,
      |archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂| ≤ 100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ) := by
    intro z₁ hz₁ z₂ hz₂
    have hδ_le2 : 1 / L ^ 44 ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (2 : ℝ) ≤ L ^ 44 := by
        calc (2 : ℝ) ≤ L := by linarith only [hL_ge]
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 44 := pow_le_pow_right₀ hL_ge1 (by norm_num)
      linarith
    have h1 := abs_archMain_le_of_mem_gBoxAll (M₀ := M₀) (M₁ := M₁) (k := k) (by positivity) hδ_le2 (by omega) hD₁₂ hz₁ hz₂
    have hlog_le : Real.log (2 / (1 / L ^ 44)) ≤ 50 * L := by
      rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (pow_pos hL_pos 44).ne', Real.log_pow]
      push_cast
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [hlog2, hlog_L_le, hL_ge]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    calc 2 * Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / (1 / L ^ 44))
        ≤ 2 * Real.sqrt (2 * (M₁ : ℝ)) * (50 * L) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 100 * L * Real.sqrt (2 * (M₁ : ℝ)) := by ring
  -- Pointwise approximated term for each `p* ∈ S`
  let approxTerm (p : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
    if hp : p.Prime then
      letI : NeZero (p ^ d1Exp P₀ p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      d1DiffModVal p (d1Exp P₀ p) z₁ (zToModPair p (d1Exp P₀ p) z₂) *
        C0_ex p * (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
        truncBaseGNEx P₀ H_gn {p} z₁ z₂ * prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t z₁ z₂
    else 0
  let W_raw (zz : GaussianInt × GaussianInt) : ℝ := ∑ p ∈ S, approxTerm p zz.1 zz.2
  let W_d1 (zz : GaussianInt × GaussianInt) : ℝ := if gCross zz.1 zz.2 = 0 then 0 else W_raw zz
  -- Helper: bound on `d1Exp` in terms of `log L`
  have hd1Exp_bd : ∀ p ∈ S, 2 * (d1Exp P₀ p : ℝ) + 3 ≤ 1020 * (Real.log L + 1) := fun p hp => by
    have hpm := mem_oddPrimesLe_iff.mp hp
    have h1 := d1Exp_le_real (P₀ := P₀) hpm.1 hP0_ge2
    have h2 : Real.log (P₀ : ℝ) ≤ 100 * Real.log L := by
      calc Real.log (P₀ : ℝ) ≤ Real.log (L ^ 100) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < P₀)) hP0_le_L100
        _ = 100 * Real.log L := by rw [Real.log_pow]; push_cast; rfl
    linarith [Real.log_nonneg hL_ge1]
  -- Helper: total `∑_{a₀, a₁, a₂}` modular amplitude bound (used for BOTH diagonal and main modular sum!)
  have hM1_sum_bd : ∀ p ∈ S,
      (∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
        ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
          ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
          ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) ≤
      (800 * L) ^ 4 * L ^ 2400 := by
    intro p _
    have h2_le_tau : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := fun n hn => by
      have hN : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
        rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
        exact Finset.prod_le_prod' fun q hq => by
          have hqp := Nat.prime_of_mem_primeFactors hq
          have h1 : 1 ≤ n.factorization q :=
            (hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using Nat.dvd_of_mem_primeFactors hq)
          omega
      exact_mod_cast hN
    have hsum_sqf : ∀ T : Finset ℕ, ∑ a ∈ sqfSupportSet T M₁t, ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ)) ≤
        (800 * L) ^ 2 := fun T => by
      calc ∑ a ∈ sqfSupportSet T M₁t, ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ))
          ≤ ∑ a ∈ sqfSupportSet T M₁t, ((a.divisors.card : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum fun a ha =>
              div_le_div_of_nonneg_right (h2_le_tau a (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1) (Nat.cast_nonneg _)
        _ ≤ ∑ a ∈ Finset.Icc 1 M₁t, ((a.divisors.card : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (Real.log (M₁t : ℝ) + 1) ^ 2 := sum_divisors_div_le_sq hM1t_ge1
        _ ≤ (800 * L) ^ 2 := pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M₁t : ℝ) by exact_mod_cast hM1t_ge1); linarith) hlogM1_le_L 2
    have hsum_a2 : ∀ a₁ : ℕ,
        ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)) ≤ L ^ 2400 := fun a₁ => by
      have hterm : ∀ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) ≤ (M₂t : ℝ) ^ 5 := fun a₂ ha₂ => by
        have ha2I := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
        have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
        have ha2_le : a₂ ≤ M₂t := (Finset.mem_Icc.mp ha2I).2
        have h2p : 2 ^ a₂.primeFactors.card ≤ a₂ := by
          have h1 : 2 ^ a₂.primeFactors.card ≤ ∏ q ∈ a₂.primeFactors, q := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
          have h2 : (∏ q ∈ a₂.primeFactors, q) ∣ a₂ := natRad_dvd (by omega)
          exact h1.trans (Nat.le_of_dvd (by omega) h2)
        have h9 : (9 : ℝ) ^ a₂.primeFactors.card ≤ (M₂t : ℝ) ^ 4 := by
          have hN : 9 ^ a₂.primeFactors.card ≤ a₂ ^ 4 := by
            calc 9 ^ a₂.primeFactors.card ≤ (2 ^ 4) ^ a₂.primeFactors.card := Nat.pow_le_pow_left (by norm_num) _
              _ = (2 ^ a₂.primeFactors.card) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ a₂ ^ 4 := Nat.pow_le_pow_left h2p 4
          exact (show (9 : ℝ) ^ a₂.primeFactors.card ≤ (a₂ : ℝ) ^ 4 by exact_mod_cast hN).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha2_le) 4)
        have htau : (a₂.divisors.card : ℝ) ≤ (M₂t : ℝ) := by
          have hsub : a₂.divisors ⊆ Finset.Icc 1 a₂ := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
              Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
          have hc : a₂.divisors.card ≤ a₂ := (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hc.trans ha2_le
        calc (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)
            ≤ (M₂t : ℝ) ^ 4 * (M₂t : ℝ) := mul_le_mul h9 htau (Nat.cast_nonneg _) (by positivity)
          _ = (M₂t : ℝ) ^ 5 := by ring
      have hcard : (((fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂)).card : ℝ) ≤ (M₂t : ℝ) := by
        have hsub : (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂) ⊆ Finset.Icc 1 M₂t :=
          Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      calc ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
              ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))
          ≤ ∑ _a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂), (M₂t : ℝ) ^ 5 :=
            Finset.sum_le_sum hterm
        _ = (((fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂)).card : ℝ) * (M₂t : ℝ) ^ 5 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₂t : ℝ) * (M₂t : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (M₂t : ℝ) ^ 6 := by ring
        _ ≤ (L ^ 400) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM2t_le 6
        _ = L ^ 2400 := by ring
    calc ∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
          ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
            ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
            ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
            ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))
        ≤ ∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
            ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
            ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) * L ^ 2400 := by
          refine Finset.sum_le_sum fun a₀ _ => Finset.sum_le_sum fun a₁ _ => ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum_a2 a₁) (by positivity)
      _ = (∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ))) *
          (∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t, ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ))) * L ^ 2400 := by
          have h1 : ∀ a₀ : ℕ, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
              ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) * ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) * L ^ 2400 =
              ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
              ((∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t, ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ))) * L ^ 2400) := fun a₀ => by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1, ← Finset.sum_mul]; ring
      _ ≤ (800 * L) ^ 2 * (800 * L) ^ 2 * L ^ 2400 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hsum_sqf (S₀ p)) (hsum_sqf (S₂ p)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
            (by positivity)
      _ = (800 * L) ^ 4 * L ^ 2400 := by ring
  -- STEP 1: Truncation error on `superGoodOffPos`: `|(∏ localF2NonJac - ∏ localF0) - W_raw|`
  have hstep1 :
      |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
            (((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz)| ≤
      (1 / 64 : ℝ) * Budget := by
    have hpt_err : ∀ zz ∈ superGoodOffPos x δ D₀ D₁,
        |((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz| ≤
        (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370 := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨hzz_pre, htau_le, hsq, hre, _, _⟩
      rcases Finset.mem_filter.mp hzz_pre with ⟨hprod, hcr_gt, _⟩
      rcases Finset.mem_product.mp hprod with ⟨hz₁, hz₂⟩
      have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
      have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
      have hcr_ne : gCross zz.1 zz.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hcr_gt; omega
      have hbBad_le : bBad zz.1 zz.2 ≤ M₂t := bBad_le_pow_four (by omega) hp₁ hcr_ne hsq hre
      have htauR : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ L ^ 40 :=
        (show ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ (⌊L ^ 40⌋₊ : ℝ) by exact_mod_cast htau_le).trans
          (Nat.floor_le (by positivity))
      rw [finset_prod_sub_prod_eq_sum S (localF2NonJac P₀ zz.1 zz.2) (localF0 P₀ zz.1 zz.2)]
      dsimp only [W_raw]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_p : ∀ p ∈ S,
          |(localF2NonJac P₀ zz.1 zz.2 p - localF0 P₀ zz.1 zz.2 p) *
            (∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q) -
            approxTerm p zz.1 zz.2| ≤
          (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470 := by
        intro p hp
        have hpm := mem_oddPrimesLe_iff.mp hp
        letI : NeZero (p ^ d1Exp P₀ p) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
        have hnd : ¬ ((p ^ d1Exp P₀ p : ℕ) : ℤ) ∣ gCross zz.1 zz.2 :=
          not_pow_d1Exp_dvd_of_hsq hpm.1 hpm.2.2 hsq
        have hspec := d1Exp_spec (P₀ := P₀) hpm.1
        have hdiff_eq := d1DiffModVal_eq_local_diff hpm.1 hpm.2.1 hpm.2.2 (by omega) hp₁ hp₂ hnd
        have hrew : (localF2NonJac P₀ zz.1 zz.2 p - localF0 P₀ zz.1 zz.2 p) *
            (∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q) -
            approxTerm p zz.1 zz.2 =
          d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2) *
            (((∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q)) -
             C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2) *
               truncBaseGNEx P₀ H_gn {p} zz.1 zz.2 * prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2) := by
          dsimp only [approxTerm]; rw [dif_pos hpm.1, ← hdiff_eq]; ring
        rw [hrew, abs_mul]
        have hd_le : |d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| ≤ 1020 * L :=
          (abs_d1DiffModVal_le hpm.1 hpm.2.1 (by omega) hp₁ _).trans
            ((hd1Exp_bd p hp).trans (by nlinarith only [hlog_L_le]))
        have herr1 := abs_prod_local_sub_prodTruncRatio_le hM1t_ge1
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hS20_disj p) hp₁ hp₂ hcr_ne hbBad_le
        rw [hS20_union p, hbase_factor_prod p zz.1 zz.2] at herr1
        have herr2 := abs_prod_baseGN_ex_sub_trunc_le P₀ H_gn hH_ge1 {p} zz.1 zz.2
        have hptr := hptr_le hM1t_ge1 hM2t_ge1 (Finset.filter_subset _ _ : S₂ p ⊆ S) (Finset.filter_subset _ _ : S₀ p ⊆ S) hp₁ hp₂ hcr_ne
        have hbu1 := baseUNat_bounds P₀ {p} zz.1.norm.toNat
        have hbu2 := baseUNat_bounds P₀ {p} zz.2.norm.toNat
        rw [baseUNat_eq_prod_baseU] at hbu1 hbu2
        have hpre_le : |C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hC0_bd p).1 hbu1.1) hbu2.1)]
          have h1 := mul_le_mul (hC0_bd p).2 hbu1.2 hbu1.1 zero_le_one
          have h2 := mul_le_mul h1 hbu2.2 hbu2.1 (by linarith)
          linarith
        have htri : |((∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q)) -
            C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2) *
              truncBaseGNEx P₀ H_gn {p} zz.1 zz.2 * prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2| ≤
            2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 8 / (M₁t : ℝ) +
            (2 / (H_gn : ℝ)) * ((Real.log (M₁t : ℝ) + 1) ^ 4 * (C_bad * (M₂t : ℝ) ^ ((1 : ℝ) / 1000)) *
              ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) := by
          have hsplit : ((∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q)) -
              C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2) *
                truncBaseGNEx P₀ H_gn {p} zz.1 zz.2 * prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2 =
              (((∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q)) -
                C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2) *
                  (∏ q ∈ S \ {p}, baseGN q zz.1 zz.2) * prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2) +
              (C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2)) *
                ((∏ q ∈ S \ {p}, baseGN q zz.1 zz.2) - truncBaseGNEx P₀ H_gn {p} zz.1 zz.2) *
                prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2 := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add herr1 ?_)
          rw [abs_mul, abs_mul]
          have h1 : |C0_ex p * (∏ q ∈ S \ {p}, baseU q zz.1) * (∏ q ∈ S \ {p}, baseU q zz.2)| *
              |(∏ q ∈ S \ {p}, baseGN q zz.1 zz.2) - truncBaseGNEx P₀ H_gn {p} zz.1 zz.2| ≤ 2 / (H_gn : ℝ) := by
            have ha := mul_le_mul hpre_le herr2 (abs_nonneg _) zero_le_one
            rw [one_mul] at ha
            exact ha.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg _))
          exact mul_le_mul h1 hptr (abs_nonneg _) (by positivity)
        have ht1 : 2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 8 / (M₁t : ℝ) ≤ 4 / L ^ 480 := by
          have hnum : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 8 ≤ L ^ 320 := by
            calc _ ≤ (L ^ 40) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) htauR 8
              _ = L ^ 320 := by ring
          rw [div_le_div_iff₀ (by exact_mod_cast hM1t_ge1) (by positivity)]
          calc 2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 8 * L ^ 480
              ≤ 2 * L ^ 320 * L ^ 480 := by gcongr
            _ = 4 * (L ^ 800 / 2) := by ring
            _ ≤ 4 * (M₁t : ℝ) := mul_le_mul_of_nonneg_left hM1t_ge (by norm_num)
        have ht2 : (2 / (H_gn : ℝ)) * ((Real.log (M₁t : ℝ) + 1) ^ 4 * (C_bad * (M₂t : ℝ) ^ ((1 : ℝ) / 1000)) *
            ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) ≤ (4 * 800 ^ 4 * C_bad) / L ^ 515 := by
          have h2H : 2 / (H_gn : ℝ) ≤ 4 / L ^ 600 := by
            rw [div_le_div_iff₀ (by exact_mod_cast hH_ge1) (by positivity)]; linarith only [hH_ge]
          have hl4 : (Real.log (M₁t : ℝ) + 1) ^ 4 ≤ 800 ^ 4 * L ^ 4 := by
            calc _ ≤ (800 * L) ^ 4 := pow_le_pow_left₀
                  (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M₁t : ℝ) by exact_mod_cast hM1t_ge1); linarith) hlogM1_le_L 4
              _ = 800 ^ 4 * L ^ 4 := by ring
          have hm2 : (M₂t : ℝ) ^ ((1 : ℝ) / 1000) ≤ L :=
            hM2_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (2 : ℝ) / 5 ≤ 1)).trans_eq (Real.rpow_one L))
          have ht2' : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤ L ^ 80 := by
            calc _ ≤ (L ^ 40) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htauR 2
              _ = L ^ 80 := by ring
          calc _ ≤ (4 / L ^ 600) * ((800 ^ 4 * L ^ 4) * (C_bad * L) * L ^ 80) := by gcongr
            _ = (4 * 800 ^ 4 * C_bad) / L ^ 515 := by field_simp [hL_pos.ne']
        have hsum_t : 4 / L ^ 480 + (4 * 800 ^ 4 * C_bad) / L ^ 515 ≤ (4 + 4 * 800 ^ 4 * C_bad) / L ^ 480 := by
          have hL35 : (1 : ℝ) ≤ L ^ 35 := one_le_pow₀ hL_ge1
          have h2' : (4 * 800 ^ 4 * C_bad) / L ^ 515 ≤ (4 * 800 ^ 4 * C_bad) / L ^ 480 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (4 * 800 ^ 4 * C_bad) * L ^ 480 = (4 * 800 ^ 4 * C_bad) * L ^ 480 * 1 := by ring
              _ ≤ (4 * 800 ^ 4 * C_bad) * L ^ 480 * L ^ 35 := by gcongr
              _ = (4 * 800 ^ 4 * C_bad) * L ^ 515 := by ring
          rw [add_div]; linarith only [h2']
        calc |d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |_|
            ≤ (1020 * L) * ((4 + 4 * 800 ^ 4 * C_bad) / L ^ 480) :=
              mul_le_mul hd_le (htri.trans ((add_le_add ht1 ht2).trans hsum_t)) (abs_nonneg _) (by positivity)
          _ ≤ (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470 := by
              have hL9 : (1020 * (4 + 4 * 800 ^ 4 * C_bad)) ≤ (10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 9 := by
                have hL9_ge : (10 ^ 18 : ℝ) ≤ L ^ 9 := by
                  calc (10 ^ 18 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 9 := by norm_num
                    _ ≤ L ^ 9 := pow_le_pow_left₀ (by positivity) hL_ge 9
                nlinarith only [hL9_ge, hCbad_pos]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              calc 1020 * L * (4 + 4 * 800 ^ 4 * C_bad) * L ^ 470
                  = (1020 * (4 + 4 * 800 ^ 4 * C_bad)) * L ^ 471 := by ring
                _ ≤ ((10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 9) * L ^ 471 := mul_le_mul_of_nonneg_right hL9 (by positivity)
                _ = (10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 480 := by ring
      calc ∑ p ∈ S, |(localF2NonJac P₀ zz.1 zz.2 p - localF0 P₀ zz.1 zz.2 p) *
              (∏ q ∈ S₂ p, localF2NonJac P₀ zz.1 zz.2 q) * (∏ q ∈ S₀ p, localF0 P₀ zz.1 zz.2 q) -
              approxTerm p zz.1 zz.2|
          ≤ ∑ _p ∈ S, ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := Finset.sum_le_sum hper_p
        _ = (S.card : ℝ) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ L ^ 100 * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := mul_le_mul_of_nonneg_right hS_card (by positivity)
        _ = (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370 := by field_simp [hL_pos.ne']
    have hsub_sg : superGoodOffPos x δ D₀ D₁ ⊆ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sg : ((superGoodOffPos x δ D₀ D₁).card : ℝ) ≤ 256 * (D₁ : ℝ) ^ 2 := by
      have h1 : (superGoodOffPos x δ D₀ D₁).card ≤ (gBoxAll D₀ D₁).card * (gBoxAll D₀ D₁).card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub_sg
      have h2 := card_gBoxAll_le (D₀ := D₀) hD₁_ge1
      have h3 : (superGoodOffPos x δ D₀ D₁).card ≤ (16 * D₁) * (16 * D₁) := h1.trans (Nat.mul_le_mul h2 h2)
      have h4 : ((superGoodOffPos x δ D₀ D₁).card : ℝ) ≤ (16 * (D₁ : ℝ)) * (16 * (D₁ : ℝ)) := by exact_mod_cast h3
      linarith
    have hD1M1 : Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith only [hDM_le_x, hx_pos])
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    calc |∑ zz ∈ superGoodOffPos x δ D₀ D₁, _|
        ≤ ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
            |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
              (((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _zz ∈ superGoodOffPos x δ D₀ D₁,
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370)) := by
          refine Finset.sum_le_sum fun zz hzz => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have h12 : |α zz.1.norm.toNat| * |α zz.2.norm.toNat| ≤ 1 := by
            have := mul_le_mul (hα.bound zz.1.norm.toNat) (hα.bound zz.2.norm.toNat) (abs_nonneg _) zero_le_one; linarith
          rcases Finset.mem_product.mp (hsub_sg hzz) with ⟨hz₁, hz₂⟩
          have ha := harch_bd zz.1 hz₁ zz.2 hz₂
          have h123 := mul_le_mul h12 ha (abs_nonneg _) zero_le_one; rw [one_mul] at h123
          exact mul_le_mul h123 (hpt_err zz hzz) (abs_nonneg _) (by positivity)
      _ = ((superGoodOffPos x δ D₀ D₁).card : ℝ) *
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (256 * (D₁ : ℝ) ^ 2) *
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370)) :=
          mul_le_mul_of_nonneg_right hcard_sg (by positivity)
      _ = 25600 * L * (D₁ : ℝ) * (Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370) := by
          have hsqD : (D₁ : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ) = (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hD1_pos).ne']
            nlinarith only [Real.mul_self_sqrt hD1_pos.le]
          have hrew : 256 * (D₁ : ℝ) ^ 2 * (100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) =
              25600 * L * Real.sqrt (2 * (M₁ : ℝ)) * ((D₁ : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) := by ring
          rw [← mul_assoc, hrew, hsqD]; ring
      _ ≤ 25600 * L * (D₁ : ℝ) * (2 * Real.sqrt x) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370) := by gcongr
      _ ≤ (1 / 64 : ℝ) * Budget := by
          dsimp only [Budget]
          have hnum : 51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576) ≤ L ^ 327 := by
            have hL277 : (10 ^ 12 : ℝ) ≤ L ^ 277 := by
              calc (10 ^ 12 : ℝ) = (10 ^ 6 : ℝ) ^ 2 := by norm_num
                _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
                _ ≤ L ^ 277 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            have h1 : 51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576) ≤
                ((10 ^ 15 : ℝ) * (1 + C_bad)) * (10 ^ 12 : ℝ) := by nlinarith only [hCbad_pos]
            calc _ ≤ ((10 ^ 15 : ℝ) * (1 + C_bad)) * (10 ^ 12 : ℝ) := h1
              _ ≤ L ^ 50 * L ^ 277 := mul_le_mul hC_L50 hL277 (by positivity) (by positivity)
              _ = L ^ 327 := by ring
          have hfrac : 51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370) ≤ (1 / 64 : ℝ) / (576 * L ^ 42) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc 51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad)) * (576 * L ^ 42)
                = (51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576)) * (L ^ 43 / 64) := by ring
              _ ≤ L ^ 327 * (L ^ 43 / 64) := mul_le_mul_of_nonneg_right hnum (by positivity)
              _ = (1 / 64 : ℝ) * L ^ 370 := by ring
          calc 25600 * L * (D₁ : ℝ) * (2 * Real.sqrt x) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370)
              = (51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 370)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
            _ ≤ ((1 / 64 : ℝ) / (576 * L ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- STEP 2: Off-`superGoodOffPos` with `gCross ≠ 0` bounded via `sum_off_superGood_tau_sq_le`!
  have hstep2 :
      ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_d1 zz| ≤
      (1 / 128 : ℝ) * Budget := by
    let W_eff (zz : GaussianInt × GaussianInt) : ℝ :=
      if zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ then W_d1 zz else 0
    have heq_sum :
        (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_d1 zz|) =
        (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_eff zz|) :=
      Finset.sum_congr rfl fun zz hzz => by dsimp only [W_eff]; rw [if_pos (Finset.mem_sdiff.mp hzz).1]
    rw [heq_sum]
    refine hoff_bd x hx_off D₀ D₁ M₀ M₁ k α W_eff hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hDM_lo hk
      hα.bound (fun zz h0 => by dsimp only [W_eff, W_d1]; split_ifs <;> simp [h0]) ?_
    intro zz hcr_ne
    dsimp only [W_eff]
    split_ifs with hmem
    · dsimp only [W_d1]; rw [if_neg hcr_ne]
      rcases Finset.mem_product.mp hmem with ⟨hz₁, hz₂⟩
      have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
      have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
      set Δ := (gCross zz.1 zz.2).natAbs
      have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hcr_ne
      have hΔ_le : (Δ : ℝ) ≤ 2 * x := by
        have h1 := (mem_gBoxAll_iff.mp hz₁).2.2.2
        have h2 := (mem_gBoxAll_iff.mp hz₂).2.2.2
        have hcs : gCross zz.1 zz.2 ^ 2 ≤ zz.1.norm * zz.2.norm := by
          unfold gCross; rw [gnorm_eq, gnorm_eq]
          nlinarith only [sq_nonneg (zz.1.re * zz.2.re + zz.1.im * zz.2.im)]
        have hD1_le_x : (D₁ : ℝ) ≤ x := by
          have hhi : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
            (show (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ) by exact_mod_cast hD₁_hi).trans (Nat.floor_le (by positivity))
          exact hhi.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hδ0])).trans_eq (Real.rpow_one x))
        have hsq_le : (Δ : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by
          have hZ : (gCross zz.1 zz.2 : ℝ) ^ 2 ≤ (zz.1.norm : ℝ) * (zz.2.norm : ℝ) := by exact_mod_cast hcs
          have hΔsq : (Δ : ℝ) ^ 2 = (gCross zz.1 zz.2 : ℝ) ^ 2 := by
            have hZ : ((Δ : ℤ) : ℝ) ^ 2 = (gCross zz.1 zz.2 : ℝ) ^ 2 := by
              dsimp only [Δ]; exact_mod_cast Int.natAbs_sq (gCross zz.1 zz.2)
            simpa only [Int.cast_natCast] using hZ
          rw [hΔsq]
          have h1R : (zz.1.norm : ℝ) ≤ x := (show (zz.1.norm : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast h1).trans hD1_le_x
          have h2R : (zz.2.norm : ℝ) ≤ x := (show (zz.2.norm : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast h2).trans hD1_le_x
          have h1nn : (0 : ℝ) ≤ (zz.1.norm : ℝ) := by have := (mem_gBoxAll_iff.mp hz₁).2.2.1; exact_mod_cast (by omega : (0 : ℤ) ≤ zz.1.norm)
          have h2nn : (0 : ℝ) ≤ (zz.2.norm : ℝ) := by have := (mem_gBoxAll_iff.mp hz₂).2.2.1; exact_mod_cast (by omega : (0 : ℤ) ≤ zz.2.norm)
          nlinarith only [hZ, h1R, h2R, h1nn, h2nn, hx_pos]
        nlinarith only [hsq_le, show (0 : ℝ) ≤ (Δ : ℝ) by positivity, hx_pos]
      have hcard_pf : (Δ.primeFactors.card : ℝ) ≤ 4 * L := by
        have h2p : (2 : ℝ) ^ Δ.primeFactors.card ≤ (Δ : ℝ) := by
          have h1 : 2 ^ Δ.primeFactors.card ≤ ∏ q ∈ Δ.primeFactors, q := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
          exact_mod_cast h1.trans (Nat.le_of_dvd hΔ_pos (natRad_dvd hΔ_pos.ne'))
        have hlog := Real.log_le_log (by positivity) (h2p.trans hΔ_le)
        rw [Real.log_pow, Real.log_mul (by norm_num) hx_pos.ne'] at hlog
        have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hlog2_le : Real.log 2 ≤ L := by linarith only [Real.log_two_lt_d9, hL_ge]
        nlinarith only [hlog, hlog2, hlog2_le, show (0 : ℝ) ≤ (Δ.primeFactors.card : ℝ) by positivity]
      -- Only primes `p ∈ S.filter (· ∣ Δ)` have `approxTerm p zz.1 zz.2 ≠ 0`!
      have hact_eq : W_raw zz = ∑ p ∈ S.filter (fun p => p ∣ Δ), approxTerm p zz.1 zz.2 := by
        dsimp only [W_raw]; rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ Δ)]
        have hzero : ∑ p ∈ S.filter (fun p => ¬ p ∣ Δ), approxTerm p zz.1 zz.2 = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hpS, hndp⟩
          have hpm := mem_oddPrimesLe_iff.mp hpS
          have hspec := d1Exp_spec (P₀ := P₀) hpm.1
          dsimp only [approxTerm]; rw [dif_pos hpm.1]
          letI : NeZero (p ^ d1Exp P₀ p) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
          have hndZ : ¬ (p : ℤ) ∣ gCross zz.1 zz.2 := fun h => hndp (Int.natCast_dvd.mp h)
          rw [d1DiffModVal_eq_zero_of_not_dvd hpm.1 hpm.2.1 (by omega) hp₁ hp₂ hndZ]
          ring
        rw [hzero, add_zero]
      rw [hact_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper : ∀ p ∈ S.filter (fun p => p ∣ Δ),
          |approxTerm p zz.1 zz.2| ≤
          (10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hpm := mem_oddPrimesLe_iff.mp hpS
        have hspec := d1Exp_spec (P₀ := P₀) hpm.1
        dsimp only [approxTerm]; rw [dif_pos hpm.1]
        letI : NeZero (p ^ d1Exp P₀ p) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        have hd_le := (abs_d1DiffModVal_le hpm.1 hpm.2.1 (by omega) hp₁ (zToModPair p (d1Exp P₀ p) zz.2)).trans (hd1Exp_bd p hpS)
        have hbu1 := baseUNat_bounds P₀ {p} zz.1.norm.toNat
        have hbu2 := baseUNat_bounds P₀ {p} zz.2.norm.toNat
        rw [baseUNat_eq_prod_baseU] at hbu1 hbu2
        have htr := abs_truncBaseGNEx_le P₀ H_gn hH_ge1 {p} zz.1 zz.2
        have hptr := hptr_le hM1t_ge1 hM2t_ge1 (Finset.filter_subset _ _ : S₂ p ⊆ S) (Finset.filter_subset _ _ : S₀ p ⊆ S) hp₁ hp₂ hcr_ne
        have hl4 : (Real.log (M₁t : ℝ) + 1) ^ 4 ≤ 800 ^ 4 * (Real.log L + 1) ^ 4 := by
          calc _ ≤ (800 * (Real.log L + 1)) ^ 4 := pow_le_pow_left₀
                (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M₁t : ℝ) by exact_mod_cast hM1t_ge1); linarith) hlogM1_le 4
            _ = 800 ^ 4 * (Real.log L + 1) ^ 4 := by ring
        have hptr' : |prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2| ≤
            800 ^ 4 * C_bad * (Real.log L + 1) ^ 4 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by
          calc _ ≤ (Real.log (M₁t : ℝ) + 1) ^ 4 * (C_bad * (M₂t : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2 := hptr
            _ ≤ (800 ^ 4 * (Real.log L + 1) ^ 4) * (C_bad * L ^ ((2 : ℝ) / 5)) * (Δ.divisors.card : ℝ) ^ 2 := by gcongr
            _ = 800 ^ 4 * C_bad * (Real.log L + 1) ^ 4 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by ring
        have hc0 : |C0_ex p| ≤ 1 := by rw [abs_of_nonneg (hC0_bd p).1]; exact (hC0_bd p).2
        have hb1 : |∏ q ∈ S \ {p}, baseU q zz.1| ≤ 1 := by rw [abs_of_nonneg hbu1.1]; exact hbu1.2
        have hb2 : |∏ q ∈ S \ {p}, baseU q zz.2| ≤ 1 := by rw [abs_of_nonneg hbu2.1]; exact hbu2.2
        have hlogL1_nn : 0 ≤ Real.log L + 1 := by have := Real.log_nonneg hL_ge1; linarith
        have h12 : |d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p| ≤
            1020 * (Real.log L + 1) := by
          have := mul_le_mul hd_le hc0 (abs_nonneg _) (mul_nonneg (by norm_num) hlogL1_nn); linarith
        have h123 : (|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1| ≤ 1020 * (Real.log L + 1) := by
          have := mul_le_mul h12 hb1 (abs_nonneg _) (mul_nonneg (by norm_num) hlogL1_nn); linarith
        have h1234 : ((|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1|) * |∏ q ∈ S \ {p}, baseU q zz.2| ≤ 1020 * (Real.log L + 1) := by
          have := mul_le_mul h123 hb2 (abs_nonneg _) (mul_nonneg (by norm_num) hlogL1_nn); linarith
        have h12345 : (((|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1|) * |∏ q ∈ S \ {p}, baseU q zz.2|) *
            |truncBaseGNEx P₀ H_gn {p} zz.1 zz.2| ≤ 2040 * (Real.log L + 1) := by
          have := mul_le_mul h1234 htr (abs_nonneg _) (mul_nonneg (by norm_num) hlogL1_nn); linarith
        have hfin := mul_le_mul h12345 hptr' (abs_nonneg _) (mul_nonneg (by norm_num) hlogL1_nn)
        have hconst : 2040 * 800 ^ 4 ≤ (10 ^ 15 : ℝ) := by norm_num
        calc _ ≤ (2040 * (Real.log L + 1)) * (800 ^ 4 * C_bad * (Real.log L + 1) ^ 4 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2) := hfin
          _ = (2040 * 800 ^ 4) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by ring
          _ ≤ (10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by gcongr
      have hcard_act : ((S.filter (fun p => p ∣ Δ)).card : ℝ) ≤ 4 * L := by
        have hsub : S.filter (fun p => p ∣ Δ) ⊆ Δ.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨(mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp hp).1).1,
            (Finset.mem_filter.mp hp).2, hΔ_pos.ne'⟩
        exact (show ((S.filter (fun p => p ∣ Δ)).card : ℝ) ≤ (Δ.primeFactors.card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans hcard_pf
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      calc ∑ p ∈ S.filter (fun p => p ∣ Δ), |approxTerm p zz.1 zz.2|
          ≤ ∑ _p ∈ S.filter (fun p => p ∣ Δ),
              ((10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2) :=
            Finset.sum_le_sum hper
        _ = ((S.filter (fun p => p ∣ Δ)).card : ℝ) *
              ((10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * L) * ((10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_act (by positivity)
        _ = (4 * (10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5) * (L * L ^ ((2 : ℝ) / 5)) * (Δ.divisors.card : ℝ) ^ 2 := by ring
        _ ≤ L ^ ((1 : ℝ) / 2) * (L * L ^ ((2 : ℝ) / 5)) * (Δ.divisors.card : ℝ) ^ 2 := by
            have h4 : 4 * (10 ^ 15 : ℝ) * C_bad * (Real.log L + 1) ^ 5 ≤ L ^ ((1 : ℝ) / 2) := by
              have hnn : 0 ≤ C_bad * (Real.log L + 1) ^ 5 := by
                have := Real.log_nonneg hL_ge1; positivity
              linarith only [hll_bd, hnn]
            gcongr
        _ ≤ 2 * L ^ 2 * (Δ.divisors.card : ℝ) ^ 2 := by
            have hpow : L ^ ((1 : ℝ) / 2) * (L * L ^ ((2 : ℝ) / 5)) ≤ L ^ 2 := by
              calc L ^ ((1 : ℝ) / 2) * (L * L ^ ((2 : ℝ) / 5))
                  = L ^ ((1 : ℝ) / 2) * (L ^ (1 : ℝ) * L ^ ((2 : ℝ) / 5)) := by rw [Real.rpow_one]
                _ = L ^ ((1 : ℝ) / 2 + 1 + 2 / 5) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; ring_nf
                _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
                _ = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            nlinarith only [hpow, sq_nonneg (Δ.divisors.card : ℝ), sq_nonneg L]
    · rw [abs_zero]; positivity
  -- STEP 3: Diagonal `gCross = 0` inside `gBoxAll ×ˢ gBoxAll`!
  have hstep3 :
      ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0),
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| ≤
      (1 / 128 : ℝ) * Budget := by
    have hW_triv : ∀ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁, |W_raw zz| ≤ (10 ^ 16 : ℝ) * L ^ 2505 := by
      intro zz hzz
      rcases Finset.mem_product.mp hzz with ⟨hz₁, _⟩
      have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
      dsimp only [W_raw]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper : ∀ p ∈ S, |approxTerm p zz.1 zz.2| ≤ (10 ^ 16 : ℝ) * L ^ 2405 := by
        intro p hp
        have hpm := mem_oddPrimesLe_iff.mp hp
        have hspec := d1Exp_spec (P₀ := P₀) hpm.1
        dsimp only [approxTerm]; rw [dif_pos hpm.1]
        letI : NeZero (p ^ d1Exp P₀ p) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        have hd_le : |d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| ≤ 1020 * L :=
          (abs_d1DiffModVal_le hpm.1 hpm.2.1 (by omega) hp₁ _).trans
            ((hd1Exp_bd p hp).trans (by nlinarith only [hlog_L_le]))
        have hbu1 := baseUNat_bounds P₀ {p} zz.1.norm.toNat
        have hbu2 := baseUNat_bounds P₀ {p} zz.2.norm.toNat
        rw [baseUNat_eq_prod_baseU] at hbu1 hbu2
        have htr := abs_truncBaseGNEx_le P₀ H_gn hH_ge1 {p} zz.1 zz.2
        have hptr_triv : |prodTruncRatio (S₂ p) (S₀ p) M₁t M₂t zz.1 zz.2| ≤ (800 * L) ^ 4 * L ^ 2400 := by
          unfold prodTruncRatio
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₀ ha₀ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ ha₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ ha₂ => ?_)))).trans (hM1_sum_bd p hp)
          have ha₀' : a₀ ∈ sqfSupportSet (S₀ p) a₀ := by
            rcases Finset.mem_filter.mp ha₀ with ⟨hI, hsqf, hpf⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_rfl⟩, hsqf, hpf⟩
          have ha₁' : a₁ ∈ sqfSupportSet (S₂ p) a₁ := by
            rcases Finset.mem_filter.mp ha₁ with ⟨hI, hsqf, hpf⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_rfl⟩, hsqf, hpf⟩
          have ha₂' : a₂ ∈ fullSupportSet (S₂ p) a₂ := by
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1 with ⟨hI, hpf⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_rfl⟩, hpf⟩
          obtain ⟨g, hgeq, hgbd⟩ := exists_modular_tripleLocalWeight
            (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha₀' ha₁' ha₂'
          have hnorm := hgbd zz.1 hp₁ (GaussianChen.gModMk _ zz.2)
          rw [hgeq zz.1 zz.2, Complex.norm_real, Real.norm_eq_abs] at hnorm
          exact hnorm
        have hc0 : |C0_ex p| ≤ 1 := by rw [abs_of_nonneg (hC0_bd p).1]; exact (hC0_bd p).2
        have hb1 : |∏ q ∈ S \ {p}, baseU q zz.1| ≤ 1 := by rw [abs_of_nonneg hbu1.1]; exact hbu1.2
        have hb2 : |∏ q ∈ S \ {p}, baseU q zz.2| ≤ 1 := by rw [abs_of_nonneg hbu2.1]; exact hbu2.2
        have h12 : |d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p| ≤ 1020 * L := by
          have := mul_le_mul hd_le hc0 (abs_nonneg _) (by positivity); linarith
        have h123 : (|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1| ≤ 1020 * L := by
          have := mul_le_mul h12 hb1 (abs_nonneg _) (by positivity); linarith
        have h1234 : ((|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1|) * |∏ q ∈ S \ {p}, baseU q zz.2| ≤ 1020 * L := by
          have := mul_le_mul h123 hb2 (abs_nonneg _) (by positivity); linarith
        have h12345 : (((|d1DiffModVal p (d1Exp P₀ p) zz.1 (zToModPair p (d1Exp P₀ p) zz.2)| * |C0_ex p|) *
            |∏ q ∈ S \ {p}, baseU q zz.1|) * |∏ q ∈ S \ {p}, baseU q zz.2|) *
            |truncBaseGNEx P₀ H_gn {p} zz.1 zz.2| ≤ 2040 * L := by
          have := mul_le_mul h1234 htr (abs_nonneg _) (by positivity); linarith
        have hfin := mul_le_mul h12345 hptr_triv (abs_nonneg _) (by positivity)
        have hconst : 2040 * 800 ^ 4 ≤ (10 ^ 16 : ℝ) := by norm_num
        calc _ ≤ (2040 * L) * ((800 * L) ^ 4 * L ^ 2400) := hfin
          _ = (2040 * 800 ^ 4) * L ^ 2405 := by ring
          _ ≤ (10 ^ 16 : ℝ) * L ^ 2405 := by gcongr
      calc ∑ p ∈ S, |approxTerm p zz.1 zz.2|
          ≤ ∑ _p ∈ S, ((10 ^ 16 : ℝ) * L ^ 2405) := Finset.sum_le_sum hper
        _ = (S.card : ℝ) * ((10 ^ 16 : ℝ) * L ^ 2405) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405) := mul_le_mul_of_nonneg_right hS_card (by positivity)
        _ = (10 ^ 16 : ℝ) * L ^ 2505 := by ring
    have hD1M1 : Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith only [hDM_le_x, hx_pos])
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hD1_ge : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (D₁ : ℝ) :=
      hxD0_lb.trans (by exact_mod_cast le_trans hD₀_lo hD₀₁)
    calc ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0), _
        ≤ ∑ _zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0),
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 16 : ℝ) * L ^ 2505)) := by
          refine Finset.sum_le_sum fun zz hzz => ?_
          have hmem := (Finset.mem_filter.mp hzz).1
          rcases Finset.mem_product.mp hmem with ⟨hz₁, hz₂⟩
          rw [abs_mul, abs_mul, abs_mul]
          have h12 : |α zz.1.norm.toNat| * |α zz.2.norm.toNat| ≤ 1 := by
            have := mul_le_mul (hα.bound zz.1.norm.toNat) (hα.bound zz.2.norm.toNat) (abs_nonneg _) zero_le_one; linarith
          have h123 := mul_le_mul h12 (harch_bd zz.1 hz₁ zz.2 hz₂) (abs_nonneg _) zero_le_one
          rw [one_mul] at h123
          exact mul_le_mul h123 (hW_triv zz hmem) (abs_nonneg _) (by positivity)
      _ = (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0)).card : ℝ) *
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 16 : ℝ) * L ^ 2505)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * (D₁ : ℝ)) * ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 16 : ℝ) * L ^ 2505)) :=
          mul_le_mul_of_nonneg_right (card_gBoxAll_gCross_zero_le hD₁_ge1) (by positivity)
      _ = 3200 * L * (Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ)) * ((10 ^ 16 : ℝ) * L ^ 2505) := by
          have hsqD : (D₁ : ℝ) / Real.sqrt (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hD1_pos).ne', Real.mul_self_sqrt hD1_pos.le]
          have hrew : 32 * (D₁ : ℝ) * (100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) =
              3200 * L * Real.sqrt (2 * (M₁ : ℝ)) * ((D₁ : ℝ) / Real.sqrt (D₁ : ℝ)) := by ring
          rw [← mul_assoc, hrew, hsqD]; ring
      _ ≤ 3200 * L * (2 * Real.sqrt x) * ((10 ^ 16 : ℝ) * L ^ 2505) := by gcongr
      _ ≤ (1 / 128 : ℝ) * Budget := by
          dsimp only [Budget]
          have hkill : 6400 * (10 ^ 16 : ℝ) * L ^ 2506 ≤ (1 / 128 : ℝ) * (D₁ : ℝ) / (576 * L ^ 42) := by
            rw [le_div_iff₀ (by positivity)]
            have hL452 : (10 ^ 24 : ℝ) ≤ L ^ 452 := by
              calc (10 ^ 24 : ℝ) = (10 ^ 6 : ℝ) ^ 4 := by norm_num
                _ ≤ L ^ 4 := pow_le_pow_left₀ (by positivity) hL_ge 4
                _ ≤ L ^ 452 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            calc 6400 * (10 ^ 16 : ℝ) * L ^ 2506 * (576 * L ^ 42)
                = (6400 * 576 * (10 ^ 16 : ℝ)) * L ^ 2548 := by ring
              _ ≤ ((1 / 256 : ℝ) * (10 ^ 15 : ℝ) * L ^ 452) * L ^ 2548 := by
                  have h1 : 6400 * 576 * (10 ^ 16 : ℝ) ≤ (1 / 256 : ℝ) * (10 ^ 15 : ℝ) * (10 ^ 24 : ℝ) := by norm_num
                  exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr)) (by positivity)
              _ = (1 / 256 : ℝ) * ((10 ^ 15 : ℝ) * L ^ 3000) := by ring
              _ ≤ (1 / 256 : ℝ) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hC_x14 (by norm_num)
              _ ≤ (1 / 128 : ℝ) * (D₁ : ℝ) := by linarith only [hD1_ge]
          calc 3200 * L * (2 * Real.sqrt x) * ((10 ^ 16 : ℝ) * L ^ 2505)
              = (6400 * (10 ^ 16 : ℝ) * L ^ 2506) * Real.sqrt x := by ring
            _ ≤ ((1 / 128 : ℝ) * (D₁ : ℝ) / (576 * L ^ 42)) * Real.sqrt x :=
                mul_le_mul_of_nonneg_right hkill (Real.sqrt_nonneg _)
            _ = (1 / 128 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- STEP 4: Full `gBoxAll ×ˢ gBoxAll` sum with `W_raw` via `norm_sum_gBoxAll_arch_fejer_zero_mean_le`!
  have hstep4 :
      |∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| ≤
      (1 / 64 : ℝ) * Budget := by
    rw [Finset.sum_product]
    have hswap_p :
        (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * W_raw (z₁, z₂)) =
        ∑ p ∈ S, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂ := by
      simp_rw [W_raw, Finset.mul_sum]
      have h1 : ∀ z₁, ∑ z₂ ∈ gBoxAll D₀ D₁, ∑ p ∈ S,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂ =
          ∑ p ∈ S, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂ :=
        fun _ => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hswap_p]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_p : ∀ p ∈ S,
        |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂| ≤
        (10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500 := by
      intro p hp
      have hpm := mem_oddPrimesLe_iff.mp hp
      have hspec := d1Exp_spec (P₀ := P₀) hpm.1
      set e := d1Exp P₀ p
      set Q₂ := p ^ e
      have hQ2_ge1 : 1 ≤ Q₂ := Nat.one_le_pow e p hpm.1.pos
      have hQ2_odd : Odd Q₂ := hpm.2.1.pow
      have hQ2_le : (Q₂ : ℝ) ≤ L ^ 400 :=
        (show (Q₂ : ℝ) ≤ (M₂t : ℝ) by exact_mod_cast pow_d1Exp_le hpm.1 hpm.2.2).trans hM2t_le
      letI : NeZero Q₂ := ⟨by omega⟩
      letI : Fintype (GaussianChen.GMod (Q₂ : GaussianInt)) :=
        Fintype.ofEquiv (ZMod Q₂ × ZMod Q₂) (Equiv.ofBijective (gModNatToPair Q₂) (gModNatToPair_bijective Q₂)).symm
      -- Expand `approxTerm p z₁ z₂` over `(a₀, a₁, a₂)`!
      have hswap_tr :
          (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂) =
          C0_ex p * ∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
            ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
              ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
                α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                  (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
                  truncBaseGNEx P₀ H_gn {p} z₁ z₂ *
                  tripleLocalWeight a₀ a₁ a₂ z₁ z₂ *
                  d1DiffModVal p e z₁ (zToModPair p e z₂) := by
        have hterm : ∀ z₁ z₂,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTerm p z₁ z₂ =
            C0_ex p * ∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
              ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                  (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
                  truncBaseGNEx P₀ H_gn {p} z₁ z₂ *
                  tripleLocalWeight a₀ a₁ a₂ z₁ z₂ *
                  d1DiffModVal p e z₁ (zToModPair p e z₂) := fun z₁ z₂ => by
          dsimp only [approxTerm, prodTruncRatio]; rw [dif_pos hpm.1]
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => by ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := sqfSupportSet (S₀ p) M₁t)]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := sqfSupportSet (S₂ p) M₁t)]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap_tr, abs_mul, abs_of_nonneg (hC0_bd p).1]
      have hper_tr : ∀ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∀ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
          ∀ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
              (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
              truncBaseGNEx P₀ H_gn {p} z₁ z₂ *
              tripleLocalWeight a₀ a₁ a₂ z₁ z₂ *
              d1DiffModVal p e z₁ (zToModPair p e z₂)| ≤
          (((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
           ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
           ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
          (1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500 := by
        intro a₀ ha₀ a₁ ha₁ a₂ ha₂
        rcases Finset.mem_filter.mp ha₀ with ⟨ha0I, ha0_sqf, ha0_pf⟩
        rcases Finset.mem_filter.mp ha₁ with ⟨ha1I, ha1_sqf, ha1_pf⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1 with ⟨ha2I, ha2_pf⟩
        have ha0_ge1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha0I).1
        have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha1I).1
        have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
        have ha0_odd : Odd a₀ := by
          rw [← Nat.prod_primeFactors_of_squarefree ha0_sqf]
          exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
            (fun q hq => (mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp (ha0_pf hq)).1).2.1)
        have ha1_odd : Odd a₁ := by
          rw [← Nat.prod_primeFactors_of_squarefree ha1_sqf]
          exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
            (fun q hq => (mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp (ha1_pf hq)).1).2.1)
        have ha2_odd : Odd a₂ := by
          rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
          exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
            (fun q hq => (mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp (ha2_pf hq)).1).2.1.pow)
        set Q₁ := a₀ * a₁ ^ 2 * (a₂ * natRad a₂)
        have hQ1_ge1 : 1 ≤ Q₁ := by
          dsimp only [Q₁]
          exact Nat.mul_pos (Nat.mul_pos ha0_ge1 (Nat.pow_pos ha1_ge1)) (Nat.mul_pos ha2_ge1 (natRad_pos a₂))
        have hQ1_odd : Odd Q₁ := (ha0_odd.mul ha1_odd.pow).mul (ha2_odd.mul (natRad_odd ha2_odd))
        have hcop12 : Nat.Coprime Q₁ Q₂ := by
          have hp_not_dvd : ∀ n : ℕ, 1 ≤ n → (∀ q ∈ n.primeFactors, q ≠ p) → Nat.Coprime n p := fun n hn hne =>
            (hpm.1.coprime_iff_not_dvd.mpr fun hd => hne p (Nat.mem_primeFactors.mpr ⟨hpm.1, hd, by omega⟩) rfl).symm
          have hc0 : Nat.Coprime a₀ p := hp_not_dvd a₀ ha0_ge1 fun q hq => by have := (Finset.mem_filter.mp (ha0_pf hq)).2; omega
          have hc1 : Nat.Coprime a₁ p := hp_not_dvd a₁ ha1_ge1 fun q hq => by have := (Finset.mem_filter.mp (ha1_pf hq)).2; omega
          have hc2 : Nat.Coprime a₂ p := hp_not_dvd a₂ ha2_ge1 fun q hq => by have := (Finset.mem_filter.mp (ha2_pf hq)).2; omega
          have hcr : Nat.Coprime (natRad a₂) p := hc2.coprime_dvd_left (natRad_dvd (by omega))
          exact (((hc0.mul_left (hc1.pow_left 2)).mul_left (hc2.mul_left hcr))).pow_right e
        have hQ2_disj : ∀ q ∈ Q₂.primeFactors, q ∉ oddPrimesLe P₀ \ {p} := fun q hq hmem => by
          have hqd : q ∣ p ^ e := Nat.dvd_of_mem_primeFactors hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpm.1).mp (hqp.dvd_of_dvd_pow hqd)
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_singleton.mpr hq_eq)
        have hQ12_le : ((Q₁ * Q₂ : ℕ) : ℝ) ≤ L ^ (4000 : ℝ) := by
          have hQ1_le : (Q₁ : ℝ) ≤ L ^ 3200 := by
            have hN : Q₁ ≤ M₁t * M₁t ^ 2 * (M₂t * M₂t) := by
              have h0 := (Finset.mem_Icc.mp ha0I).2
              have h1 := (Finset.mem_Icc.mp ha1I).2
              have h2 := (Finset.mem_Icc.mp ha2I).2
              have hr := (natRad_le ha2_ge1).trans h2
              exact Nat.mul_le_mul (Nat.mul_le_mul h0 (Nat.pow_le_pow_left h1 2)) (Nat.mul_le_mul h2 hr)
            calc (Q₁ : ℝ) ≤ (M₁t : ℝ) * (M₁t : ℝ) ^ 2 * ((M₂t : ℝ) * (M₂t : ℝ)) := by exact_mod_cast hN
              _ ≤ L ^ 800 * (L ^ 800) ^ 2 * (L ^ 400 * L ^ 400) := by gcongr
              _ = L ^ 3200 := by ring
          push_cast
          calc (Q₁ : ℝ) * (Q₂ : ℝ) ≤ L ^ 3200 * L ^ 400 := mul_le_mul hQ1_le hQ2_le (Nat.cast_nonneg _) (by positivity)
            _ = L ^ 3600 := by ring
            _ ≤ L ^ 4000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            _ = L ^ (4000 : ℝ) := by rw [show (4000 : ℝ) = ((4000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        letI : NeZero Q₁ := ⟨by omega⟩
        letI : Fintype (GaussianChen.GMod (Q₁ : GaussianInt)) :=
          Fintype.ofEquiv (ZMod Q₁ × ZMod Q₁) (Equiv.ofBijective (gModNatToPair Q₁) (gModNatToPair_bijective Q₁)).symm
        have ha₀' : a₀ ∈ sqfSupportSet (S₀ p) a₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha0_ge1, le_rfl⟩, ha0_sqf, ha0_pf⟩
        have ha₁' : a₁ ∈ sqfSupportSet (S₂ p) a₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1_ge1, le_rfl⟩, ha1_sqf, ha1_pf⟩
        have ha₂' : a₂ ∈ fullSupportSet (S₂ p) a₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha2_ge1, le_rfl⟩, ha2_pf⟩
        obtain ⟨g₁, hg1_eq, hg1_bd⟩ := exists_modular_tripleLocalWeight
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha₀' ha₁' ha₂'
        let g₂ : GaussianInt → GaussianChen.GMod (Q₂ : GaussianInt) → ℂ :=
          fun z₁ r => (d1DiffModVal p e z₁ (gModNatToPair Q₂ r) : ℂ)
        have hg2_eq : ∀ z₁ z₂, g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂) =
            (d1DiffModVal p e z₁ (zToModPair p e z₂) : ℂ) := fun z₁ z₂ => by
          dsimp only [g₂]; rw [gModNatToPair_gModMk]; rfl
        have hcastC :
            |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
                truncBaseGNEx P₀ H_gn {p} z₁ z₂ *
                tripleLocalWeight a₀ a₁ a₂ z₁ z₂ *
                d1DiffModVal p e z₁ (zToModPair p e z₂)| =
            ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              ((α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
                truncBaseGNEx P₀ H_gn {p} z₁ z₂ : ℝ) : ℂ) *
                g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1; push_cast
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [hg1_eq z₁ z₂, hg2_eq z₁ z₂]
        rw [hcastC]
        have hH_le_rpow : (H_gn : ℝ) ≤ L ^ (600 : ℝ) := by
          rw [show (600 : ℝ) = ((600 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hH_le
        have hcall := hmod_bd x hx_mod D₀ D₁ M₀ M₁ k H_gn Q₁ Q₂ {p} α
          hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hk hH_ge1 hH_le_rpow
          hQ1_ge1 hQ1_odd hQ2_ge1 hQ2_odd hcop12 hQ2_disj hQ12_le hα
          g₁ g₂
          (((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
           ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
           ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)))
          (1020 * L) (by positivity) (by positivity)
          (fun z₁ hz₁ r => hg1_bd z₁ (mem_gBoxAll_iff.mp hz₁).1 r)
          (fun z₁ hz₁ r => by
            dsimp only [g₂]; rw [Complex.norm_real, Real.norm_eq_abs]
            exact (abs_d1DiffModVal_le hpm.1 hpm.2.1 (by omega) (mem_gBoxAll_iff.mp hz₁).1 _).trans
              ((hd1Exp_bd p hp).trans (by nlinarith only [hlog_L_le])))
          (fun z₁ hz₁ γ hγ => sum_gMod_units_d1DiffModVal_eq_zero hpm.1 hpm.2.1 (by omega)
            (mem_gBoxAll_iff.mp hz₁).1 hγ)
        rw [show (3500 : ℝ) = ((3500 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hcall
        exact hcall
      have hsum_tr :
          |∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
            ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
              ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
                α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                  (∏ q ∈ S \ {p}, baseU q z₁) * (∏ q ∈ S \ {p}, baseU q z₂) *
                  truncBaseGNEx P₀ H_gn {p} z₁ z₂ *
                  tripleLocalWeight a₀ a₁ a₂ z₁ z₂ *
                  d1DiffModVal p e z₁ (zToModPair p e z₂)| ≤
          ((800 * L) ^ 4 * L ^ 2400) * ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) := by
        calc _ ≤ ∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
                ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  (((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
                   ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                   ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                  ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₀ ha₀ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ ha₁ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ ha₂ => by
                    have := hper_tr a₀ ha₀ a₁ ha₁ a₂ ha₂; linarith [show
                      (((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) * ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                        ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                        (1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500 =
                      (((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) * ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                        ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                        ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) by ring])))
          _ = (∑ a₀ ∈ sqfSupportSet (S₀ p) M₁t, ∑ a₁ ∈ sqfSupportSet (S₂ p) M₁t,
                ∑ a₂ ∈ (fullSupportSet (S₂ p) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  ((2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ)) *
                  ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                  ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) := by
              simp_rw [← Finset.sum_mul]
          _ ≤ ((800 * L) ^ 4 * L ^ 2400) * ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) :=
              mul_le_mul_of_nonneg_right (hM1_sum_bd p hp) (by positivity)
      calc C0_ex p * |_|
          ≤ 1 * (((800 * L) ^ 4 * L ^ 2400) * ((1020 * L) * (D₁ : ℝ) * Real.sqrt x / L ^ 3500)) :=
            mul_le_mul (hC0_bd p).2 hsum_tr (abs_nonneg _) zero_le_one
        _ = (800 ^ 4 * 1020) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500 := by ring
        _ ≤ (10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500 := by
            have : (800 ^ 4 * 1020 : ℝ) ≤ 10 ^ 16 := by norm_num
            gcongr
    calc ∑ p ∈ S, |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁, _|
        ≤ ∑ _p ∈ S, ((10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) := Finset.sum_le_sum hper_p
      _ = (S.card : ℝ) * ((10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ ≤ (1 / 64 : ℝ) * Budget := by
          dsimp only [Budget]
          have hL953 : (10 ^ 16 : ℝ) * (64 * 576) ≤ L ^ 953 := by
            calc (10 ^ 16 : ℝ) * (64 * 576) ≤ (10 ^ 6 : ℝ) ^ 4 := by norm_num
              _ ≤ L ^ 4 := pow_le_pow_left₀ (by positivity) hL_ge 4
              _ ≤ L ^ 953 := pow_le_pow_right₀ hL_ge1 (by norm_num)
          have hfrac : L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405 / L ^ 3500) ≤ (1 / 64 : ℝ) / (576 * L ^ 42) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405) * (576 * L ^ 42)
                = ((10 ^ 16 : ℝ) * (64 * 576)) * (L ^ 2547 / 64) := by ring
              _ ≤ L ^ 953 * (L ^ 2547 / 64) := mul_le_mul_of_nonneg_right hL953 (by positivity)
              _ = (1 / 64 : ℝ) * L ^ 3500 := by ring
          calc L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405 * (D₁ : ℝ) * Real.sqrt x / L ^ 3500)
              = (L ^ 100 * ((10 ^ 16 : ℝ) * L ^ 2405 / L ^ 3500)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
            _ ≤ ((1 / 64 : ℝ) / (576 * L ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- Combine Steps 1, 2, 3, 4: `1/64 + 1/128 + 1/128 + 1/64 = 3/64 ≤ 1/16`!
  have hsub_sg : superGoodOffPos x δ D₀ D₁ ⊆ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsplit_sg :
      (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
          ((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p))) =
      (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
          (((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz)) +
      (∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) -
      (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) := by
    have h1 : (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) =
        (∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) -
        (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) := by
      have := Finset.sum_sdiff hsub_sg (f := fun zz =>
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz)
      linarith
    have h2 : (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
            ((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p))) =
        (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
            (((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz)) +
        (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun zz _ => by ring
    linarith
  have hoff_tot :
      |∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| ≤
      (1 / 128 : ℝ) * Budget + (1 / 128 : ℝ) * Budget := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_split : ∀ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| =
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_d1 zz| +
        (if gCross zz.1 zz.2 = 0 then
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| else 0) := fun zz _ => by
      dsimp only [W_d1]; by_cases h0 : gCross zz.1 zz.2 = 0 <;> simp [h0]
    rw [Finset.sum_congr rfl hpt_split, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hdiag_le :
        ∑ zz ∈ ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = 0),
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz| ≤
        (1 / 128 : ℝ) * Budget :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ Finset.sdiff_subset) (fun _ _ _ => abs_nonneg _)).trans hstep3
    exact add_le_add hstep2 hdiag_le
  rw [hsplit_sg]
  let A_sum := ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
      (((∏ p ∈ S, localF2NonJac P₀ zz.1 zz.2 p) - (∏ p ∈ S, localF0 P₀ zz.1 zz.2 p)) - W_raw zz)
  let B_sum := ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz
  let C_sum := ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_raw zz
  change |(A_sum + B_sum) - C_sum| ≤ (1 / 16 : ℝ) * Budget
  calc |(A_sum + B_sum) - C_sum|
      ≤ |A_sum + B_sum| + |C_sum| := abs_sub _ _
    _ ≤ (|A_sum| + |B_sum|) + |C_sum| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((1 / 64 : ℝ) * Budget + (1 / 64 : ℝ) * Budget) + ((1 / 128 : ℝ) * Budget + (1 / 128 : ℝ) * Budget) :=
        (add_le_add) (add_le_add hstep1 hstep4) hoff_tot
    _ ≤ (1 / 16 : ℝ) * Budget := by linarith only [hBudget_nn]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
