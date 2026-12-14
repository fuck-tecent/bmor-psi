import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDD1FI

/-!
# Type II Dispersion Small-Modulus Main-Term Difference: `1 < d ≤ (log x)^8500`

Proves `bonf_main_diff_small_d_bound`: the sum over `superGoodOffPos` of all odd squarefree
divisors `d ∣ qClean zz.1 zz.2` with `1 < d ≤ ⌊(Real.log x)^8500⌋₊` is at most
`(1 / 16) * (D₁ * √x / (576 * (Real.log x)^42))`.

Method:
1. Replace `∏_{p ∈ S \ d.primeFactors} localF2NonJac` by
   `C0_ex(d) * B_U(z₁) * B_U(z₂) * truncBaseGNEx * prodTruncRatio (S \ d.primeFactors) ∅ M₁t M₂t`
   with `M₁t = ⌊L^800⌋₊`, `M₂t = P₀^4`, `H_gn = ⌊L^600⌋₊`.
2. Extend from `superGoodOffPos` to `gBoxAll ×ˢ gBoxAll` using `sum_off_superGood_tau_sq_le`:
   at `gCross = 0` every term `isCleanDivMod d z₁ z₂` is identically FALSE (zero diagonal!),
   and at `gCross ≠ 0` the map `(d, a₂) ↦ d * a₂` injects active clean-`d` / bad-`a₂` pairs into
   `Δ.divisors`, giving `|W_sm zz| ≤ 2 * L^2 * τ(Δ)^2`.
3. For each `d ∈ Dset`, split `d = p* * d'` at `p* = d.minFac`, put `Q₁ = d'^2 * (1 * a₁^2 * a₂ * natRad a₂)`
   and `Q₂ = p*^2` (`Q₁ * Q₂ ≤ L^20000`), and cancel every block via `norm_sum_gBoxAll_arch_fejer_zero_mean_le`
   (`B₀ = 12000`) and `sum_gMod_units_jacobi_eq_zero`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Clean-Divisor Modularity and `p* = d.minFac` Splitting -/

/-- Purely modular (`mod d^2`) predicate characterizing `d ∣ qClean z₁ z₂` for odd squarefree `d`. -/
def isCleanDivMod (d : ℕ) (z₁ z₂ : GaussianInt) : Prop :=
  ∀ p ∈ d.primeFactors,
    (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re

lemma not_isCleanDivMod_of_gCross_zero {d : ℕ} (hd : 2 ≤ d) (z₁ z₂ : GaussianInt)
    (h0 : gCross z₁ z₂ = 0) : ¬ isCleanDivMod d z₁ z₂ := by
  intro h
  have hp : d.minFac ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
  have hnd := (h d.minFac hp).2.1
  rw [h0] at hnd
  exact hnd (dvd_zero _)

lemma mem_divisors_qClean_iff {d : ℕ} (hd1 : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    {z₁ z₂ : GaussianInt} (hcr : gCross z₁ z₂ ≠ 0) :
    d ∈ (qClean z₁ z₂).divisors ↔ isCleanDivMod d z₁ z₂ := by
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_ne : Δ ≠ 0 := Int.natAbs_ne_zero.mpr hcr
  set P_cl := Δ.primeFactors.filter (fun p => Odd p ∧ padicValNat p Δ = 1 ∧ ¬ (p : ℤ) ∣ z₁.re)
  have hqc_pos : qClean z₁ z₂ ≠ 0 := by
    unfold qClean
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hqc_pf : (qClean z₁ z₂).primeFactors = P_cl := by
    unfold qClean
    ext p; rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp, hpd, _⟩
      have hex : ∃ q ∈ P_cl, p ∣ q := by
        have haux : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => exfalso; simp only [Finset.prod_empty] at hT; exact hpp.not_dvd_one hT
          | insert a s ha ih =>
            rw [Finset.prod_insert ha] at hT
            rcases hpp.dvd_mul.mp hT with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a s, h1⟩
            · obtain ⟨q, hqs, hqd⟩ := ih h2
              exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
        exact haux P_cl hpd
      rcases hex with ⟨q, hq, hpq⟩
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]; exact hq
    · intro hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact ⟨hpp, Finset.dvd_prod_of_mem _ hp, hqc_pos⟩
  have hqc_sqf : Squarefree (qClean z₁ z₂) := by
    unfold qClean
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have haP := hT a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes haP (hT q (Finset.mem_insert_of_mem hq))).mpr (fun h => ha (h ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih fun q hq => hT q (Finset.mem_insert_of_mem hq)⟩
    exact haux P_cl fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩ p hp
    have hp_qc : p ∈ (qClean z₁ z₂).primeFactors :=
      Nat.primeFactors_mono hdvd hqc_pos hp
    rw [hqc_pf] at hp_qc
    rcases Finset.mem_filter.mp hp_qc with ⟨hpf, _, hval1, hre⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    refine ⟨Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpf), ?_, hre⟩
    intro hd2
    have hge2 : 2 ≤ padicValNat p Δ := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpp]
      exact (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (Int.natCast_dvd.mp hd2)
    omega
  · intro hcl
    refine ⟨?_, hqc_pos⟩
    have hsub : d.primeFactors ⊆ P_cl := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp_odd : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
      rcases hcl p hp with ⟨h1, h2, h3⟩
      have hpd : p ∣ Δ := Int.natCast_dvd.mp h1
      have hge1 : 1 ≤ padicValNat p Δ := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpp]
        exact (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using hpd)
      have hlt2 : padicValNat p Δ < 2 := by
        by_contra hge2; push Not at hge2
        have hd2 : p ^ 2 ∣ Δ := by
          rw [hpp.pow_dvd_iff_le_factorization hΔ_ne, Nat.factorization_def _ hpp, ← Nat.padicValNat_def]
          exact hge2
        exact h2 (Int.natCast_dvd.mpr hd2)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpd, hΔ_ne⟩, hp_odd, by omega, h3⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsqf]
    exact Finset.prod_dvd_prod_of_subset d.primeFactors P_cl id hsub

lemma jacWeight_bounds (d : ℕ) : 0 ≤ jacWeight d ∧ jacWeight d ≤ 1 := by
  unfold jacWeight
  have hq : ∀ p ∈ d.primeFactors, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp => by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have h1p : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hp1
    exact ⟨by linarith only [h1p], by linarith only [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]⟩
  exact ⟨Finset.prod_nonneg fun p hp => (hq p hp).1,
    (Finset.prod_le_prod₀ (fun p hp => (hq p hp).1) (fun p hp => (hq p hp).2)).trans_eq Finset.prod_const_one⟩

/-- Exact modular factorization of `1_{isCleanDivMod d' z₁ z₂} * (z₁.re * z₂.re / d')` mod `d'^2`. -/
lemma exists_modular_cleanJacMod (d' : ℕ) (hd' : 1 ≤ d') :
    ∃ g : GaussianInt → GaussianChen.GMod ((d' ^ 2 : ℕ) : GaussianInt) → ℂ,
      (∀ z₁ z₂ : GaussianInt,
        g z₁ (GaussianChen.gModMk ((d' ^ 2 : ℕ) : GaussianInt) z₂) =
        if isCleanDivMod d' z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d' : ℂ) else 0) ∧
      (∀ z₁ : GaussianInt, ∀ r : GaussianChen.GMod ((d' ^ 2 : ℕ) : GaussianInt), ‖g z₁ r‖ ≤ 1) := by
  have hcong : ∀ z₁ z₂ z₂' : GaussianInt,
      GaussianChen.gModMk ((d' ^ 2 : ℕ) : GaussianInt) z₂ =
        GaussianChen.gModMk ((d' ^ 2 : ℕ) : GaussianInt) z₂' →
      (if isCleanDivMod d' z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d' : ℂ) else 0) =
      (if isCleanDivMod d' z₁ z₂' then (jacobiSym (z₁.re * z₂'.re) d' : ℂ) else 0) := by
    intro z₁ z₂ z₂' heq
    rcases GaussianChen.gModMk_eq_iff.mp heq with ⟨t, ht⟩
    have hM : ((d' ^ 2 : ℕ) : GaussianInt) = ⟨((d' ^ 2 : ℕ) : ℤ), 0⟩ := rfl
    rw [hM] at ht
    have hre : ((d' ^ 2 : ℕ) : ℤ) ∣ z₂.re - z₂'.re := ⟨t.re, by
      have h1 := congrArg Zsqrtd.re ht; rw [Zsqrtd.re_sub, gmul_re] at h1; dsimp only at h1; linarith⟩
    have him : ((d' ^ 2 : ℕ) : ℤ) ∣ z₂.im - z₂'.im := ⟨t.im, by
      have h1 := congrArg Zsqrtd.im ht; rw [Zsqrtd.im_sub, gmul_im] at h1; dsimp only at h1; linarith⟩
    have hcr : ((d' ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ - gCross z₁ z₂' := by
      unfold gCross
      have : z₁.re * z₂.im - z₁.im * z₂.re - (z₁.re * z₂'.im - z₁.im * z₂'.re) =
          z₁.re * (z₂.im - z₂'.im) - z₁.im * (z₂.re - z₂'.re) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hre _)
    have hiff : isCleanDivMod d' z₁ z₂ ↔ isCleanDivMod d' z₁ z₂' := by
      refine forall₂_congr fun p hp => ?_
      have hp_dvd : p ∣ d' := Nat.dvd_of_mem_primeFactors hp
      have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((d' ^ 2 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (pow_dvd_pow_of_dvd hp_dvd 2)
      have hp1_dvd : (p : ℤ) ∣ ((d' ^ 2 : ℕ) : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by norm_num))) hp2_dvd
      have hcr1 := dvd_trans hp1_dvd hcr
      have hcr2 := dvd_trans hp2_dvd hcr
      have h1 : (p : ℤ) ∣ gCross z₁ z₂ ↔ (p : ℤ) ∣ gCross z₁ z₂' := by
        constructor <;> intro h
        · have : gCross z₁ z₂' = gCross z₁ z₂ - (gCross z₁ z₂ - gCross z₁ z₂') := by ring
          rw [this]; exact dvd_sub h hcr1
        · have : gCross z₁ z₂ = gCross z₁ z₂' + (gCross z₁ z₂ - gCross z₁ z₂') := by ring
          rw [this]; exact dvd_add h hcr1
      have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ↔ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂' := by
        constructor <;> intro h
        · have : gCross z₁ z₂' = gCross z₁ z₂ - (gCross z₁ z₂ - gCross z₁ z₂') := by ring
          rw [this]; exact dvd_sub h hcr2
        · have : gCross z₁ z₂ = gCross z₁ z₂' + (gCross z₁ z₂ - gCross z₁ z₂') := by ring
          rw [this]; exact dvd_add h hcr2
      rw [h1, h2]
    have hjac : jacobiSym (z₁.re * z₂.re) d' = jacobiSym (z₁.re * z₂'.re) d' := by
      have hd_dvd : (d' : ℤ) ∣ ((d' ^ 2 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_pow_self d' (by norm_num))
      have hmul : (d' : ℤ) ∣ z₁.re * z₂.re - z₁.re * z₂'.re := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (dvd_trans hd_dvd hre) _
      exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hmul)).symm
    by_cases hc : isCleanDivMod d' z₁ z₂
    · rw [if_pos hc, if_pos (hiff.mp hc), hjac]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  let lift : GaussianChen.GMod ((d' ^ 2 : ℕ) : GaussianInt) → GaussianInt :=
    fun r => Classical.choose (GaussianChen.gModMk_surjective ((d' ^ 2 : ℕ) : GaussianInt) r)
  have hlift : ∀ r, GaussianChen.gModMk ((d' ^ 2 : ℕ) : GaussianInt) (lift r) = r :=
    fun r => Classical.choose_spec (GaussianChen.gModMk_surjective ((d' ^ 2 : ℕ) : GaussianInt) r)
  refine ⟨fun z₁ r => if isCleanDivMod d' z₁ (lift r) then (jacobiSym (z₁.re * (lift r).re) d' : ℂ) else 0,
    fun z₁ z₂ => hcong z₁ (lift _) z₂ (hlift _), fun z₁ r => ?_⟩
  dsimp only; split_ifs
  · rcases jacobiSym.trichotomy (z₁.re * (lift r).re) d' with h | h | h <;> rw [h] <;> norm_num
  · simp

private lemma exists_cBad_sm :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ n : ℕ, 1 ≤ n →
      (9 : ℝ) ^ n.primeFactors.card ≤ C_bad * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  refine ⟨(9 : ℝ) ^ (9 ^ 1000), pow_pos (by norm_num) _, fun n hn => ?_⟩
  simpa only [Nat.cast_ofNat] using pow_card_primeFactors_le_rpow 9 1000 (by norm_num) (by norm_num) hn

/-! ### Section 2: Main Small-`d` Theorem `bonf_main_diff_small_d_bound` -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- **Main Small-`d` (`1 < d ≤ (log x)^8500`) Main-Term Difference Bound**:
on `superGoodOffPos`, the sum over `1 < d ≤ ⌊(Real.log x)^8500⌋₊` dividing `qClean` contributes at most
`(1 / 16) * (D₁ * √x / (576 * (Real.log x)^42))`. -/
theorem bonf_main_diff_small_d_bound :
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
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ ⌊(Real.log x) ^ 8500⌋₊),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤
            (1 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  intro δ hδ0 hδ40
  obtain ⟨C_bad1, hCbad1_pos, hptr_le⟩ := abs_prodTruncRatio_le
  obtain ⟨C_bad2, hCbad2_pos, hCbad2_le⟩ := exists_cBad_sm
  set C_bad : ℝ := max C_bad1 C_bad2
  have hCbad_pos : 0 < C_bad := lt_of_lt_of_le hCbad1_pos (le_max_left _ _)
  have hC1_le : C_bad1 ≤ C_bad := le_max_left _ _
  have hC2_le : C_bad2 ≤ C_bad := le_max_right _ _
  obtain ⟨X_off, hXoff16, hoff_bd⟩ := sum_off_superGood_tau_sq_le δ hδ0 hδ40
  obtain ⟨X_mod, hXmod16, hmod_bd⟩ := norm_sum_gBoxAll_arch_fejer_zero_mean_le
    (20000 : ℝ) (600 : ℝ) (12000 : ℝ) (by norm_num) (by norm_num) (by norm_num) δ hδ0 hδ40
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      X_off ≤ x ∧
      X_mod ≤ x ∧
      (10 ^ 6 : ℝ) ≤ Real.log x ∧
      2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ∧
      (10 ^ 10 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 2 ≤ (Real.log x) ^ ((1 : ℝ) / 2) ∧
      (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ 50 := by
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
    have h6 : ∀ᶠ x : ℝ in Filter.atTop,
        (10 ^ 10 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 2 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)
      let c0 : ℝ := min 1 (1 / ((10 ^ 12 : ℝ) * C_bad + 1))
      have hc0_pos : 0 < c0 := lt_min zero_lt_one (by positivity)
      have ht := hlog.eventually (ho.bound hc0_pos)
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop (Real.exp 1)), ht] with x hl hbd
      have hL_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hl
      have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hl
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at hbd
      have hsq : (Real.log (Real.log x) + 1) ^ 2 ≤ 4 * (Real.log (Real.log x)) ^ 2 := by
        calc (Real.log (Real.log x) + 1) ^ 2 ≤ (2 * Real.log (Real.log x)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ = 4 * (Real.log (Real.log x)) ^ 2 := by ring
      have hpow2 : (Real.log (Real.log x)) ^ 2 ≤ c0 ^ 2 * (Real.log x) ^ ((1 : ℝ) / 2) := by
        have h1' := pow_le_pow_left₀ (by linarith) hbd 2
        rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hL_pos.le] at h1'
        have hexp : (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
        rw [hexp] at h1'; exact h1'
      have hc_le : c0 ^ 2 ≤ 1 / ((10 ^ 12 : ℝ) * C_bad + 1) :=
        (pow_le_of_le_one hc0_pos.le (min_le_left _ _) (by norm_num)).trans (min_le_right _ _)
      have hcoef : (10 ^ 10 : ℝ) * C_bad * 4 * c0 ^ 2 ≤ 1 := by
        calc (10 ^ 10 : ℝ) * C_bad * 4 * c0 ^ 2
            ≤ (10 ^ 10 : ℝ) * C_bad * 4 * (1 / ((10 ^ 12 : ℝ) * C_bad + 1)) :=
              mul_le_mul_of_nonneg_left hc_le (by positivity)
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc (10 ^ 10 : ℝ) * C_bad * (Real.log (Real.log x) + 1) ^ 2
          ≤ (10 ^ 10 : ℝ) * C_bad * (4 * (c0 ^ 2 * (Real.log x) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hpow2 (by norm_num))) (by positivity)
        _ = ((10 ^ 10 : ℝ) * C_bad * 4 * c0 ^ 2) * (Real.log x) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ 1 * (Real.log x) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (Real.log x) ^ ((1 : ℝ) / 2) := one_mul _
    have h7 : ∀ᶠ x : ℝ in Filter.atTop,
        (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ 50 := by
      filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 50 by norm_num)).comp hlog).eventually
        (Filter.eventually_ge_atTop ((10 ^ 15 : ℝ) * (1 + C_bad)))] with x h50
      change (10 ^ 15 : ℝ) * (1 + C_bad) ≤ (Real.log x) ^ (50 : ℝ) at h50
      rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h50
      exact h50
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨X₁, hX₁⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X₁, le_max_left _ _, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hDM_lo hk hα
  obtain ⟨hx16, hx_off, hx_mod, hL_ge, hfl_ge2, hll_bd, hC_L50⟩ :=
    hX₁ x (le_trans (le_max_right 16 X₁) hx)
  set L : ℝ := Real.log x
  set P₀ : ℕ := P0Clean x
  set S : Finset ℕ := oddPrimesLe P₀
  set D_pv : ℕ := ⌊L ^ 8500⌋₊
  set Dset : Finset ℕ := (Finset.Icc 2 D_pv).filter (fun d => Odd d ∧ Squarefree d)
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
  have hDpv_le : (D_pv : ℝ) ≤ L ^ 8500 := Nat.floor_le (by positivity)
  have hDset_card : (Dset.card : ℝ) ≤ L ^ 8500 := by
    have hsub : Dset ⊆ Finset.Icc 1 D_pv := fun d hd => by
      have hI := (Finset.mem_filter.mp hd).1
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
    have hc : Dset.card ≤ D_pv := (Finset.card_le_card hsub).trans (by simp)
    exact (show (Dset.card : ℝ) ≤ (D_pv : ℝ) by exact_mod_cast hc).trans hDpv_le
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
  have hlog_L_le : Real.log L + 1 ≤ L := by
    have := Real.log_le_sub_one_of_pos hL_pos; linarith
  have hlogM1_le : Real.log (M₁t : ℝ) + 1 ≤ 800 * (Real.log L + 1) := by
    have h1 : Real.log (M₁t : ℝ) ≤ Real.log (L ^ 800) :=
      Real.log_le_log (by exact_mod_cast hM1t_ge1) hM1t_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogM1_le_L : Real.log (M₁t : ℝ) + 1 ≤ 800 * L := by linarith only [hlogM1_le, hlog_L_le]
  have hM2_rpow : (M₂t : ℝ) ^ ((1 : ℝ) / 1000) ≤ L ^ ((2 : ℝ) / 5) := by
    calc (M₂t : ℝ) ^ ((1 : ℝ) / 1000)
        ≤ (L ^ 400) ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (Nat.cast_nonneg _) hM2t_le (by norm_num)
      _ = (L ^ (400 : ℝ)) ^ ((1 : ℝ) / 1000) := by
          rw [show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = L ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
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
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2, hlog_L_le, hL_ge]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    calc 2 * Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / (1 / L ^ 44))
        ≤ 2 * Real.sqrt (2 * (M₁ : ℝ)) * (50 * L) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 100 * L * Real.sqrt (2 * (M₁ : ℝ)) := by ring
  -- Define `E_d`, `S₂_d`, `C0_d`, `approxTermD`, `W_sm`
  let E_d (d : ℕ) : Finset ℕ := S ∩ d.primeFactors
  let S₂_d (d : ℕ) : Finset ℕ := S \ d.primeFactors
  have hSE_eq : ∀ d : ℕ, S \ E_d d = S₂_d d := fun d => by
    ext q; simp only [E_d, S₂_d, Finset.mem_sdiff, Finset.mem_inter]; tauto
  let C0_d (d : ℕ) : ℝ := ∏ q ∈ S₂_d d, (1 - 1 / (q : ℝ) ^ 2)
  have hC0_bd : ∀ d : ℕ, 0 ≤ C0_d d ∧ C0_d d ≤ 1 := fun d => by
    have hq_bd : ∀ q ∈ S₂_d d, 0 ≤ (1 - 1 / (q : ℝ) ^ 2) ∧ (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := fun q hq => by
      have hqm := mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hq).1
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have hp2 := hqm.1.two_le; rcases hqm.2.1 with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ q)
      have h1q : 1 / (q : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hq3]
      exact ⟨by linarith only [h1q], by linarith only [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity]⟩
    exact ⟨Finset.prod_nonneg fun q hq => (hq_bd q hq).1,
      (Finset.prod_le_prod₀ (fun q hq => (hq_bd q hq).1) (fun q hq => (hq_bd q hq).2)).trans_eq Finset.prod_const_one⟩
  have hbase_factor_prod : ∀ d : ℕ, ∀ z₁ z₂ : GaussianInt,
      ∏ q ∈ S₂_d d, baseFactor q z₁ z₂ =
        C0_d d * (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
          (∏ q ∈ S \ E_d d, baseGN q z₁ z₂) := fun d z₁ z₂ => by
    dsimp only [C0_d]; rw [hSE_eq d]
    have h1 : ∀ q, baseFactor q z₁ z₂ = (1 - 1 / (q : ℝ) ^ 2) * baseU q z₁ * baseU q z₂ * baseGN q z₁ z₂ := fun _ => rfl
    simp_rw [h1, Finset.prod_mul_distrib]
  let approxTermD (d : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
    if isCleanDivMod d z₁ z₂ then
      jacWeight d * (jacobiSym (z₁.re * z₂.re) d : ℝ) *
        C0_d d * (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
        truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ * prodTruncRatio (S₂_d d) ∅ M₁t M₂t z₁ z₂
    else 0
  let W_sm (zz : GaussianInt × GaussianInt) : ℝ := ∑ d ∈ Dset, approxTermD d zz.1 zz.2
  -- Helper: `sqfSupportSet ∅ M₁t = {1}`!
  have hsqf_empty : sqfSupportSet ∅ M₁t = {1} := by
    ext a; simp only [sqfSupportSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha1, _⟩, _, hpf⟩
      have h0 : a.primeFactors = ∅ := Finset.subset_empty.mp hpf
      by_contra hne
      have hge2 : 2 ≤ a := by omega
      have hm : a.minFac ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd a, by omega⟩
      rw [h0] at hm; exact Finset.notMem_empty _ hm
    · rintro rfl; exact ⟨⟨le_rfl, hM1t_ge1⟩, squarefree_one, by simp⟩
  -- Helper: `∑_{a₁, a₂}` modular amplitude bound for `S₀ = ∅`
  have hM1_sum_bd : ∀ d ∈ Dset,
      (∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
        ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
          ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) ≤
      (800 * L) ^ 2 * L ^ 2400 := by
    intro d _
    have h2_le_tau : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := fun n hn => by
      have hN : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
        rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
        exact Finset.prod_le_prod' fun q hq => by
          have hqp := Nat.prime_of_mem_primeFactors hq
          have h1 : 1 ≤ n.factorization q :=
            (hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using Nat.dvd_of_mem_primeFactors hq)
          omega
      exact_mod_cast hN
    have hsum_sqf : ∑ a ∈ sqfSupportSet (S₂_d d) M₁t, ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ)) ≤ (800 * L) ^ 2 := by
      calc ∑ a ∈ sqfSupportSet (S₂_d d) M₁t, ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ))
          ≤ ∑ a ∈ sqfSupportSet (S₂_d d) M₁t, ((a.divisors.card : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum fun a ha =>
              div_le_div_of_nonneg_right (h2_le_tau a (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1) (Nat.cast_nonneg _)
        _ ≤ ∑ a ∈ Finset.Icc 1 M₁t, ((a.divisors.card : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (Real.log (M₁t : ℝ) + 1) ^ 2 := sum_divisors_div_le_sq hM1t_ge1
        _ ≤ (800 * L) ^ 2 := pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M₁t : ℝ) by exact_mod_cast hM1t_ge1); linarith) hlogM1_le_L 2
    have hsum_a2 : ∀ a₁ : ℕ,
        ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)) ≤ L ^ 2400 := fun a₁ => by
      have hterm : ∀ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) ≤ (M₂t : ℝ) ^ 5 := fun a₂ ha₂ => by
        have ha2I := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
        have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
        have ha2_le : a₂ ≤ M₂t := (Finset.mem_Icc.mp ha2I).2
        have h2p : 2 ^ a₂.primeFactors.card ≤ a₂ := by
          have h1 : 2 ^ a₂.primeFactors.card ≤ ∏ q ∈ a₂.primeFactors, q := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
          exact h1.trans (Nat.le_of_dvd (by omega) (natRad_dvd (by omega)))
        have h9 : (9 : ℝ) ^ a₂.primeFactors.card ≤ (M₂t : ℝ) ^ 4 := by
          have hN : 9 ^ a₂.primeFactors.card ≤ a₂ ^ 4 := by
            calc 9 ^ a₂.primeFactors.card ≤ (2 ^ 4) ^ a₂.primeFactors.card := Nat.pow_le_pow_left (by norm_num) _
              _ = (2 ^ a₂.primeFactors.card) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ a₂ ^ 4 := Nat.pow_le_pow_left h2p 4
          exact (show (9 : ℝ) ^ a₂.primeFactors.card ≤ (a₂ : ℝ) ^ 4 by exact_mod_cast hN).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha2_le) 4)
        have htau : (a₂.divisors.card : ℝ) ≤ (M₂t : ℝ) := by
          have hsub : a₂.divisors ⊆ Finset.Icc 1 a₂ := fun m hm =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) (by omega),
              Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)⟩
          exact_mod_cast ((Finset.card_le_card hsub).trans (by simp)).trans ha2_le
        calc (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)
            ≤ (M₂t : ℝ) ^ 4 * (M₂t : ℝ) := mul_le_mul h9 htau (Nat.cast_nonneg _) (by positivity)
          _ = (M₂t : ℝ) ^ 5 := by ring
      have hcard : (((fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂)).card : ℝ) ≤ (M₂t : ℝ) := by
        have hsub : (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂) ⊆ Finset.Icc 1 M₂t :=
          Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      calc ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
              ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))
          ≤ ∑ _a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂), (M₂t : ℝ) ^ 5 :=
            Finset.sum_le_sum hterm
        _ = (((fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂)).card : ℝ) * (M₂t : ℝ) ^ 5 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₂t : ℝ) * (M₂t : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (M₂t : ℝ) ^ 6 := by ring
        _ ≤ (L ^ 400) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM2t_le 6
        _ = L ^ 2400 := by ring
    calc ∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
          ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
            ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) * ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))
        ≤ ∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t, ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) * L ^ 2400 := by
          refine Finset.sum_le_sum fun a₁ _ => ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum_a2 a₁) (by positivity)
      _ = (∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t, ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ))) * L ^ 2400 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (800 * L) ^ 2 * L ^ 2400 := mul_le_mul_of_nonneg_right hsum_sqf (by positivity)
  -- STEP 1: Truncation error on `superGoodOffPos`!
  have hstep1 :
      |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
            ((∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
                (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) -
              W_sm zz)| ≤
      (1 / 64 : ℝ) * Budget := by
    have hpt_err : ∀ zz ∈ superGoodOffPos x δ D₀ D₁,
        |(∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
            (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) -
          W_sm zz| ≤
        (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430 := by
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
      set D_act := (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv)
      have hDact_eq : D_act = Dset.filter (fun d => isCleanDivMod d zz.1 zz.2) := by
        ext d; simp only [D_act, Dset, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hd_div, hd1, hd_le⟩
          have hd_odd : Odd d := by
            have hqc_odd : Odd (qClean zz.1 zz.2) := by
              unfold qClean
              exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
                (fun p hp => (Finset.mem_filter.mp hp).2.1)
            exact Odd.of_dvd_nat hqc_odd (Nat.dvd_of_mem_divisors hd_div)
          have hd_sqf : Squarefree d := by
            have hqc_sqf : Squarefree (qClean zz.1 zz.2) := by
              unfold qClean
              have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  have haP := hT a (Finset.mem_insert_self a s)
                  have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
                    Nat.Coprime.prod_right fun q hq =>
                      (Nat.coprime_primes haP (hT q (Finset.mem_insert_of_mem hq))).mpr (fun h => ha (h ▸ hq))
                  exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih fun q hq => hT q (Finset.mem_insert_of_mem hq)⟩
              exact haux _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            exact hqc_sqf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd_div)
          exact ⟨⟨⟨by omega, hd_le⟩, hd_odd, hd_sqf⟩, (mem_divisors_qClean_iff (by omega) hd_odd hd_sqf hcr_ne).mp hd_div⟩
        · rintro ⟨⟨⟨hd2, hd_le⟩, hd_odd, hd_sqf⟩, hcl⟩
          exact ⟨(mem_divisors_qClean_iff (by omega) hd_odd hd_sqf hcr_ne).mpr hcl, by omega, hd_le⟩
      have hW_eq : W_sm zz = ∑ d ∈ D_act, approxTermD d zz.1 zz.2 := by
        symm; rw [hDact_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [approxTermD]; split_ifs <;> rfl
      rw [hW_eq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_d : ∀ d ∈ D_act,
          |(∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ) -
            approxTermD d zz.1 zz.2| ≤
          (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470 := by
        intro d hd
        have hd_cl : isCleanDivMod d zz.1 zz.2 := by rw [hDact_eq] at hd; exact (Finset.mem_filter.mp hd).2
        have hrew : (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ) -
            approxTermD d zz.1 zz.2 =
          (jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) *
            ((∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) -
              C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2) *
                truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2 * prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2) := by
          dsimp only [approxTermD]; rw [if_pos hd_cl]; ring
        rw [hrew, abs_mul]
        have hjw : |jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (jacWeight_bounds d).1]
          have hj1 : |(jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (zz.1.re * zz.2.re) d with h | h | h <;> rw [h] <;> norm_num
          have := mul_le_mul (jacWeight_bounds d).2 hj1 (abs_nonneg _) zero_le_one; linarith
        have herr1 := abs_prod_local_sub_prodTruncRatio_le hM1t_ge1
          (Finset.sdiff_subset : S₂_d d ⊆ oddPrimesLe P₀) (Finset.empty_subset _)
          (Finset.disjoint_empty_right _) hp₁ hp₂ hcr_ne hbBad_le
        simp only [Finset.prod_empty, mul_one, Finset.union_empty] at herr1
        rw [hbase_factor_prod d zz.1 zz.2] at herr1
        have herr2 := abs_prod_baseGN_ex_sub_trunc_le P₀ H_gn hH_ge1 (E_d d) zz.1 zz.2
        have hptr := hptr_le hM1t_ge1 hM2t_ge1 (Finset.sdiff_subset : S₂_d d ⊆ oddPrimesLe P₀)
          (Finset.empty_subset _) hp₁ hp₂ hcr_ne
        have hbu1 := baseUNat_bounds P₀ (E_d d) zz.1.norm.toNat
        have hbu2 := baseUNat_bounds P₀ (E_d d) zz.2.norm.toNat
        rw [baseUNat_eq_prod_baseU] at hbu1 hbu2
        have hpre_le : |C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hC0_bd d).1 hbu1.1) hbu2.1)]
          have h1 := mul_le_mul (hC0_bd d).2 hbu1.2 hbu1.1 zero_le_one
          have h2 := mul_le_mul h1 hbu2.2 hbu2.1 (by linarith)
          linarith
        have htri : |(∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) -
            C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2) *
              truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2 * prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2| ≤
            2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 8 / (M₁t : ℝ) +
            (2 / (H_gn : ℝ)) * ((Real.log (M₁t : ℝ) + 1) ^ 4 * (C_bad * (M₂t : ℝ) ^ ((1 : ℝ) / 1000)) *
              ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) := by
          have hsplit : (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) -
              C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2) *
                truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2 * prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2 =
              ((∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) -
                C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2) *
                  (∏ q ∈ S \ E_d d, baseGN q zz.1 zz.2) * prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2) +
              (C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2)) *
                ((∏ q ∈ S \ E_d d, baseGN q zz.1 zz.2) - truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2) *
                prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2 := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add herr1 ?_)
          rw [abs_mul, abs_mul]
          have h1 : |C0_d d * (∏ q ∈ S \ E_d d, baseU q zz.1) * (∏ q ∈ S \ E_d d, baseU q zz.2)| *
              |(∏ q ∈ S \ E_d d, baseGN q zz.1 zz.2) - truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2| ≤ 2 / (H_gn : ℝ) := by
            have ha := mul_le_mul hpre_le herr2 (abs_nonneg _) zero_le_one
            rw [one_mul] at ha
            exact ha.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg _))
          have hptr' : |prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2| ≤
              (Real.log (M₁t : ℝ) + 1) ^ 4 * (C_bad * (M₂t : ℝ) ^ ((1 : ℝ) / 1000)) *
                ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 :=
            hptr.trans (by gcongr)
          exact mul_le_mul h1 hptr' (abs_nonneg _) (by positivity)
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
        have hmul := mul_le_mul hjw (htri.trans ((add_le_add ht1 ht2).trans hsum_t)) (abs_nonneg _) zero_le_one
        rw [one_mul] at hmul
        refine hmul.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hL10 : (4 + 4 * 800 ^ 4 * C_bad) ≤ (10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 10 := by
          have hL10_ge : (10 ^ 18 : ℝ) ≤ L ^ 10 := by
            calc (10 ^ 18 : ℝ) = (10 ^ 6 : ℝ) ^ 3 := by norm_num
              _ ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL_ge 3
              _ ≤ L ^ 10 := pow_le_pow_right₀ hL_ge1 (by norm_num)
          nlinarith only [hL10_ge, hCbad_pos]
        calc (4 + 4 * 800 ^ 4 * C_bad) * L ^ 470
            ≤ ((10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 10) * L ^ 470 := mul_le_mul_of_nonneg_right hL10 (by positivity)
          _ = (10 ^ 10 : ℝ) * (1 + C_bad) * L ^ 480 := by ring
      have hcard_act : (D_act.card : ℝ) ≤ L ^ 40 := by
        have hsub : D_act ⊆ (gCross zz.1 zz.2).natAbs.divisors := fun d hd => by
          have hd_div := (Finset.mem_filter.mp hd).1
          have hqc_dvd : qClean zz.1 zz.2 ∣ (gCross zz.1 zz.2).natAbs := by
            unfold qClean
            have haux : ∀ T ⊆ (gCross zz.1 zz.2).natAbs.primeFactors, (∏ p ∈ T, p) ∣ (gCross zz.1 zz.2).natAbs := by
              intro T hT
              induction T using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have haP := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self a s))
                have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
                  Nat.Coprime.prod_right fun q hq =>
                    (Nat.coprime_primes haP (Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_of_mem hq)))).mpr
                      (fun h => ha (h ▸ hq))
                exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (hT (Finset.mem_insert_self a s)))
                  (ih (Finset.Subset.trans (Finset.subset_insert a s) hT))
            exact haux _ (Finset.filter_subset _ _)
          exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd_div) hqc_dvd, Int.natAbs_ne_zero.mpr hcr_ne⟩
        exact (show (D_act.card : ℝ) ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans htauR
      calc ∑ d ∈ D_act, |(∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ) -
              approxTermD d zz.1 zz.2|
          ≤ ∑ _d ∈ D_act, ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := Finset.sum_le_sum hper_d
        _ = (D_act.card : ℝ) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ L ^ 40 * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 470) := mul_le_mul_of_nonneg_right hcard_act (by positivity)
        _ = (10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430 := by field_simp [hL_pos.ne']
    have hsub_sg : superGoodOffPos x δ D₀ D₁ ⊆ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sg : ((superGoodOffPos x δ D₀ D₁).card : ℝ) ≤ 256 * (D₁ : ℝ) ^ 2 := by
      have h1 : (superGoodOffPos x δ D₀ D₁).card ≤ (gBoxAll D₀ D₁).card * (gBoxAll D₀ D₁).card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub_sg
      have h2 := card_gBoxAll_le (D₀ := D₀) hD₁_ge1
      have h3 : (superGoodOffPos x δ D₀ D₁).card ≤ (16 * D₁) * (16 * D₁) := h1.trans (Nat.mul_le_mul h2 h2)
      have h4 : ((superGoodOffPos x δ D₀ D₁).card : ℝ) ≤ (16 * (D₁ : ℝ)) * (16 * (D₁ : ℝ)) := by exact_mod_cast h3
      linarith only [h4]
    have hD1M1 : Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith only [hDM_le_x, hx_pos])
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    calc |∑ zz ∈ superGoodOffPos x δ D₀ D₁, _|
        ≤ ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
            |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
              ((∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
                  (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) -
                W_sm zz)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _zz ∈ superGoodOffPos x δ D₀ D₁,
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430)) := by
          refine Finset.sum_le_sum fun zz hzz => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have h12 : |α zz.1.norm.toNat| * |α zz.2.norm.toNat| ≤ 1 := by
            have := mul_le_mul (hα.bound zz.1.norm.toNat) (hα.bound zz.2.norm.toNat) (abs_nonneg _) zero_le_one; linarith only [this]
          rcases Finset.mem_product.mp (hsub_sg hzz) with ⟨hz₁, hz₂⟩
          have h123 := mul_le_mul h12 (harch_bd zz.1 hz₁ zz.2 hz₂) (abs_nonneg _) zero_le_one
          rw [one_mul] at h123
          exact mul_le_mul h123 (hpt_err zz hzz) (abs_nonneg _) (by positivity)
      _ = ((superGoodOffPos x δ D₀ D₁).card : ℝ) *
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (256 * (D₁ : ℝ) ^ 2) *
            ((100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430)) :=
          mul_le_mul_of_nonneg_right hcard_sg (by positivity)
      _ = 25600 * L * (D₁ : ℝ) * (Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt (D₁ : ℝ)) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430) := by
          have hsqD : (D₁ : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ) = (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hD1_pos).ne']; nlinarith only [Real.mul_self_sqrt hD1_pos.le]
          have hrew : 256 * (D₁ : ℝ) ^ 2 * (100 * L * Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ)) =
              25600 * L * Real.sqrt (2 * (M₁ : ℝ)) * ((D₁ : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) := by ring
          rw [← mul_assoc, hrew, hsqD]; ring
      _ ≤ 25600 * L * (D₁ : ℝ) * (2 * Real.sqrt x) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430) := by gcongr
      _ ≤ (1 / 64 : ℝ) * Budget := by
          dsimp only [Budget]
          have hnum : 51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576) ≤ L ^ 387 := by
            have hL337 : (10 ^ 12 : ℝ) ≤ L ^ 337 := by
              calc (10 ^ 12 : ℝ) = (10 ^ 6 : ℝ) ^ 2 := by norm_num
                _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
                _ ≤ L ^ 337 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            have h1 : 51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576) ≤
                ((10 ^ 15 : ℝ) * (1 + C_bad)) * (10 ^ 12 : ℝ) := by nlinarith only [hCbad_pos]
            calc _ ≤ ((10 ^ 15 : ℝ) * (1 + C_bad)) * (10 ^ 12 : ℝ) := h1
              _ ≤ L ^ 50 * L ^ 337 := mul_le_mul hC_L50 hL337 (by positivity) (by positivity)
              _ = L ^ 387 := by ring
          have hfrac : 51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430) ≤ (1 / 64 : ℝ) / (576 * L ^ 42) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc 51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad)) * (576 * L ^ 42)
                = (51200 * (10 ^ 10 : ℝ) * (1 + C_bad) * (64 * 576)) * (L ^ 43 / 64) := by ring
              _ ≤ L ^ 387 * (L ^ 43 / 64) := mul_le_mul_of_nonneg_right hnum (by positivity)
              _ = (1 / 64 : ℝ) * L ^ 430 := by ring
          calc 25600 * L * (D₁ : ℝ) * (2 * Real.sqrt x) * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430)
              = (51200 * L * ((10 ^ 10 : ℝ) * (1 + C_bad) / L ^ 430)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
            _ ≤ ((1 / 64 : ℝ) / (576 * L ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- STEP 2: Off-`superGoodOffPos` bounded via `sum_off_superGood_tau_sq_le` using `(d, a₂) ↦ d * a₂` injection!
  have hstep2 :
      ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz| ≤
      (1 / 128 : ℝ) * Budget := by
    let W_eff (zz : GaussianInt × GaussianInt) : ℝ :=
      if zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ then W_sm zz else 0
    have heq_sum :
        (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz|) =
        (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
          |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_eff zz|) :=
      Finset.sum_congr rfl fun zz hzz => by dsimp only [W_eff]; rw [if_pos (Finset.mem_sdiff.mp hzz).1]
    rw [heq_sum]
    refine hoff_bd x hx_off D₀ D₁ M₀ M₁ k α W_eff hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hDM_lo hk
      hα.bound ?_ ?_
    · intro zz h0
      dsimp only [W_eff]
      split_ifs
      · dsimp only [W_sm]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        dsimp only [approxTermD]
        exact if_neg (not_isCleanDivMod_of_gCross_zero hd2 zz.1 zz.2 h0)
      · rfl
    · intro zz hcr_ne
      dsimp only [W_eff]
      split_ifs with hmem
      · rcases Finset.mem_product.mp hmem with ⟨hz₁, hz₂⟩
        have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
        have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
        set Δ := (gCross zz.1 zz.2).natAbs
        have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hcr_ne
        -- Bound `|W_sm zz|` by summing over `a₁ ∈ sqfSupportSet S M₁t` and active `(d, a₂)` pairs!
        have h2_le_tau : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := fun n hn => by
          have hN : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
            rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
            exact Finset.prod_le_prod' fun q hq => by
              have hqp := Nat.prime_of_mem_primeFactors hq
              have h1 : 1 ≤ n.factorization q :=
                (hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using Nat.dvd_of_mem_primeFactors hq)
              omega
          exact_mod_cast hN
        let isBadA2 (a₂ : ℕ) : Prop :=
          ∀ p ∈ a₂.primeFactors,
            ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross zz.1 zz.2 ∧
            ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross zz.1 zz.2 ∧
            (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ zz.1.re)
        have hper_d : ∀ d ∈ Dset,
            |approxTermD d zz.1 zz.2| ≤
            2 * ∑ a₁ ∈ sqfSupportSet S M₁t,
              ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
              ∑ a₂ ∈ fullSupportSet S M₂t,
                if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                  C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0 := by
          intro d hd
          dsimp only [approxTermD]
          by_cases hcl : isCleanDivMod d zz.1 zz.2
          · rw [if_pos hcl, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
            have hjw : |jacWeight d| ≤ 1 := by rw [abs_of_nonneg (jacWeight_bounds d).1]; exact (jacWeight_bounds d).2
            have hj1 : |(jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤ 1 := by
              rcases jacobiSym.trichotomy (zz.1.re * zz.2.re) d with h | h | h <;> rw [h] <;> norm_num
            have hc0 : |C0_d d| ≤ 1 := by rw [abs_of_nonneg (hC0_bd d).1]; exact (hC0_bd d).2
            have hbu1 := baseUNat_bounds P₀ (E_d d) zz.1.norm.toNat
            have hbu2 := baseUNat_bounds P₀ (E_d d) zz.2.norm.toNat
            rw [baseUNat_eq_prod_baseU] at hbu1 hbu2
            have hb1 : |∏ q ∈ S \ E_d d, baseU q zz.1| ≤ 1 := by rw [abs_of_nonneg hbu1.1]; exact hbu1.2
            have hb2 : |∏ q ∈ S \ E_d d, baseU q zz.2| ≤ 1 := by rw [abs_of_nonneg hbu2.1]; exact hbu2.2
            have htr := abs_truncBaseGNEx_le P₀ H_gn hH_ge1 (E_d d) zz.1 zz.2
            have hpre2 : |jacWeight d| * |(jacobiSym (zz.1.re * zz.2.re) d : ℝ)| * |C0_d d| *
                |∏ q ∈ S \ E_d d, baseU q zz.1| * |∏ q ∈ S \ E_d d, baseU q zz.2| *
                |truncBaseGNEx P₀ H_gn (E_d d) zz.1 zz.2| ≤ 2 := by
              have h1 := mul_le_mul hjw hj1 (abs_nonneg _) zero_le_one; rw [one_mul] at h1
              have h2 := mul_le_mul h1 hc0 (abs_nonneg _) zero_le_one; rw [one_mul] at h2
              have h3 := mul_le_mul h2 hb1 (abs_nonneg _) zero_le_one; rw [one_mul] at h3
              have h4 := mul_le_mul h3 hb2 (abs_nonneg _) zero_le_one; rw [one_mul] at h4
              have h5 := mul_le_mul h4 htr (abs_nonneg _) zero_le_one; linarith only [h5]
            have hptr_bd : |prodTruncRatio (S₂_d d) ∅ M₁t M₂t zz.1 zz.2| ≤
                ∑ a₁ ∈ sqfSupportSet S M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
                  ∑ a₂ ∈ fullSupportSet S M₂t,
                    if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                      C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0 := by
              unfold prodTruncRatio
              rw [hsqf_empty, Finset.sum_singleton]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hsub1 : sqfSupportSet (S₂_d d) M₁t ⊆ sqfSupportSet S M₁t := fun a ha => by
                rcases Finset.mem_filter.mp ha with ⟨hI, hsqf, hpf⟩
                exact Finset.mem_filter.mpr ⟨hI, hsqf, Finset.Subset.trans hpf Finset.sdiff_subset⟩
              refine (Finset.sum_le_sum fun a₁ ha₁ => (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
                  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
              have hsub2 : (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂) ⊆ fullSupportSet S M₂t :=
                fun a₂ ha₂ => by
                  rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1 with ⟨hI, hpf⟩
                  exact Finset.mem_filter.mpr ⟨hI, Finset.Subset.trans hpf Finset.sdiff_subset⟩
              rw [Finset.mul_sum]
              refine (Finset.sum_le_sum fun a₂ ha₂ => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ =>
                  mul_nonneg (by positivity) (by split_ifs <;> positivity))
              rcases Finset.mem_filter.mp ha₁ with ⟨ha1I, ha1_sqf, ha1_pf⟩
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1 with ⟨ha2I, ha2_pf⟩
              have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha1I).1
              have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
              have ha2_leM2 : a₂ ≤ M₂t := (Finset.mem_Icc.mp ha2I).2
              unfold tripleLocalWeight
              by_cases hcond : ((1 : ℕ) : ℤ) ∣ gCross zz.1 zz.2 ∧
                  (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross zz.1 zz.2 ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2 ∧ ¬ (p : ℤ) ∣ zz.1.re) ∧
                  isBadA2 a₂
              · rw [if_pos hcond, if_pos ⟨hcl, hcond.2.2⟩, Nat.primeFactors_one, Finset.prod_empty, one_mul,
                    abs_mul, Finset.abs_prod, Finset.abs_prod]
                have ha2_dvd : a₂ ∣ Δ := by
                  rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
                  have haux : ∀ T ⊆ a₂.primeFactors, (∏ p ∈ T, p ^ a₂.factorization p) ∣ Δ := by
                    intro T hT
                    induction T using Finset.induction_on with
                    | empty => simp
                    | insert p s hp ih =>
                      have hpp := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self p s))
                      have hs_sub := Finset.Subset.trans (Finset.subset_insert p s) hT
                      have hcop : Nat.Coprime (p ^ a₂.factorization p) (∏ q ∈ s, q ^ a₂.factorization q) :=
                        Nat.Coprime.prod_right fun q hq =>
                          ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hs_sub hq))).mpr (fun h => hp (h ▸ hq))).pow _ _
                      rw [Finset.prod_insert hp]
                      exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hcond.2.2 p (hT (Finset.mem_insert_self p s))).1) (ih hs_sub)
                  exact haux a₂.primeFactors subset_rfl
                have h1 : ∏ p ∈ a₁.primeFactors, |δCleanLocal p zz.1 zz.2| ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := by
                  have hpr : (a₁ : ℝ) = ∏ p ∈ a₁.primeFactors, (p : ℝ) := by
                    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha1_sqf]
                  calc ∏ p ∈ a₁.primeFactors, |δCleanLocal p zz.1 zz.2|
                      ≤ ∏ p ∈ a₁.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                        abs_δCleanLocal_le (mem_oddPrimesLe_iff.mp (Finset.sdiff_subset (ha1_pf hp))).1
                          (mem_oddPrimesLe_iff.mp (Finset.sdiff_subset (ha1_pf hp))).2.1 zz.1 zz.2
                    _ = (2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hpr]
                    _ ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := div_le_div_of_nonneg_right (h2_le_tau a₁ ha1_ge1) (Nat.cast_nonneg _)
                have h2 : ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) zz.1 zz.2| ≤
                    C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) := by
                  have htau_a2 : (a₂.divisors.card : ℝ) = ∏ p ∈ a₂.primeFactors, ((a₂.factorization p : ℝ) + 1) := by
                    rw [Nat.card_divisors (by omega : a₂ ≠ 0), Nat.cast_prod]
                    exact Finset.prod_congr rfl fun _ _ => by push_cast; rfl
                  have htau_le : (a₂.divisors.card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
                    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hΔ_pos.ne' ha2_dvd)
                  have h9 : (9 : ℝ) ^ a₂.primeFactors.card ≤ C_bad * L ^ ((2 : ℝ) / 5) := by
                    have ha := (hCbad2_le a₂ ha2_ge1).trans
                      (mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                    have hr : (a₂ : ℝ) ^ ((1 : ℝ) / 1000) ≤ L ^ ((2 : ℝ) / 5) :=
                      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ha2_leM2) (by norm_num)).trans hM2_rpow
                    exact ha.trans (mul_le_mul_of_nonneg_left hr hCbad_pos.le)
                  calc ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) zz.1 zz.2|
                      ≤ ∏ p ∈ a₂.primeFactors, (9 * ((a₂.factorization p : ℝ) + 1)) :=
                        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                          abs_δBadLocal_le (mem_oddPrimesLe_iff.mp (Finset.sdiff_subset (ha2_pf hp))).1
                            (mem_oddPrimesLe_iff.mp (Finset.sdiff_subset (ha2_pf hp))).2.1 zz.1 zz.2 hp₁ hp₂
                    _ = (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) := by
                        rw [Finset.prod_mul_distrib, Finset.prod_const, htau_a2]
                    _ ≤ (C_bad * L ^ ((2 : ℝ) / 5)) * (Δ.divisors.card : ℝ) :=
                        mul_le_mul h9 htau_le (Nat.cast_nonneg _) (by positivity)
                exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
              · rw [if_neg hcond, abs_zero]
                exact mul_nonneg (by positivity) (by split_ifs <;> positivity)
            exact mul_le_mul hpre2 hptr_bd (abs_nonneg _) (by norm_num)
          · rw [if_neg hcl, abs_zero]
            exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
        -- Now prove the key injection `(d, a₂) ↦ d * a₂` into `Δ.divisors`!
        set ActPairs := (Dset ×ˢ fullSupportSet S M₂t).filter (fun da => isCleanDivMod da.1 zz.1 zz.2 ∧ isBadA2 da.2)
        have hcard_pairs : (ActPairs.card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
          have hmap : ∀ da ∈ ActPairs, da.1 * da.2 ∈ Δ.divisors := by
            rintro ⟨d, a₂⟩ hda
            rcases Finset.mem_filter.mp hda with ⟨hprod, hcl, hbad⟩
            rcases Finset.mem_product.mp hprod with ⟨hd, ha₂⟩
            dsimp only at hd ha₂ hcl hbad
            rcases Finset.mem_filter.mp hd with ⟨hdI, _, hd_sqf⟩
            have hd_ge2 : 2 ≤ d := (Finset.mem_Icc.mp hdI).1
            have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
            have hd_dvd : d ∣ Δ := by
              rw [← Nat.prod_primeFactors_of_squarefree hd_sqf]
              have haux : ∀ T ⊆ d.primeFactors, (∏ p ∈ T, p) ∣ Δ := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | insert p s hp ih =>
                  rw [Finset.prod_insert hp]
                  have hpp := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self p s))
                  have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
                    Nat.Coprime.prod_right fun q hq =>
                      (Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_of_mem hq)))).mpr
                        (fun h => hp (h ▸ hq))
                  exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hcl p (hT (Finset.mem_insert_self p s))).1)
                    (ih (Finset.Subset.trans (Finset.subset_insert p s) hT))
              exact haux d.primeFactors subset_rfl
            have ha2_dvd : a₂ ∣ Δ := by
              rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
              have haux : ∀ T ⊆ a₂.primeFactors, (∏ p ∈ T, p ^ a₂.factorization p) ∣ Δ := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | insert p s hp ih =>
                  rw [Finset.prod_insert hp]
                  have hpp := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self p s))
                  have hs_sub := Finset.Subset.trans (Finset.subset_insert p s) hT
                  have hcop : Nat.Coprime (p ^ a₂.factorization p) (∏ q ∈ s, q ^ a₂.factorization q) :=
                    Nat.Coprime.prod_right fun q hq =>
                      ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hs_sub hq))).mpr (fun h => hp (h ▸ hq))).pow _ _
                  exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hbad p (hT (Finset.mem_insert_self p s))).1) (ih hs_sub)
              exact haux a₂.primeFactors subset_rfl
            have hcop : Nat.Coprime d a₂ := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              set p := (Nat.gcd d a₂).minFac
              have hpp : p.Prime := Nat.minFac_prime hne
              have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d a₂)
              have hpa : p ∣ a₂ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d a₂)
              have hp1 := hcl p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
              have hp2 := hbad p (Nat.mem_primeFactors.mpr ⟨hpp, hpa, by omega⟩)
              rcases hp2.2.2 with hge2 | hre
              · exact hp1.2.1 (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hge2)) hp2.1)
              · exact hp1.2.2 hre
            exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd hd_dvd ha2_dvd, hΔ_pos.ne'⟩
          have hinj : Set.InjOn (fun da : ℕ × ℕ => da.1 * da.2) (ActPairs : Set (ℕ × ℕ)) := by
            rintro ⟨d₁, a₁⟩ h1 ⟨d₂, a₂⟩ h2 heq
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨hp1, hcl1, hbad1⟩
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨hp2, hcl2, hbad2⟩
            rcases Finset.mem_product.mp hp1 with ⟨hd1, ha1⟩
            rcases Finset.mem_product.mp hp2 with ⟨hd2, ha2⟩
            dsimp only at heq hd1 ha1 hd2 ha2 hcl1 hcl2 hbad1 hbad2
            have hd1_sqf := (Finset.mem_filter.mp hd1).2.2
            have hd2_sqf := (Finset.mem_filter.mp hd2).2.2
            have hd1_pos : 0 < d₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1; omega
            have hd2_pos : 0 < d₂ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1; omega
            have ha1_pos : 0 < a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).1
            have ha2_pos : 0 < a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha2).1).1
            have hpf_eq : d₁.primeFactors = d₂.primeFactors := by
              ext p
              have hnot_a : ∀ (a : ℕ), 0 < a → isBadA2 a →
                  (¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2 ∧ ¬ (p : ℤ) ∣ zz.1.re) → p ∉ a.primeFactors := by
                intro a _ hba hclean hmem
                rcases (hba p hmem).2.2 with hge2 | hre
                · exact hclean.1 (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hge2)) (hba p hmem).1)
                · exact hclean.2 hre
              constructor <;> intro hp
              · have hclean := hcl1 p hp
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hpd12 : p ∣ d₂ * a₂ := heq ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) a₁
                rcases hpp.dvd_mul.mp hpd12 with hpd2 | hpa2
                · exact Nat.mem_primeFactors.mpr ⟨hpp, hpd2, hd2_pos.ne'⟩
                · exact absurd (Nat.mem_primeFactors.mpr ⟨hpp, hpa2, ha2_pos.ne'⟩)
                    (hnot_a a₂ ha2_pos hbad2 ⟨hclean.2.1, hclean.2.2⟩)
              · have hclean := hcl2 p hp
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hpd12 : p ∣ d₁ * a₁ := heq.symm ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) a₂
                rcases hpp.dvd_mul.mp hpd12 with hpd1 | hpa1
                · exact Nat.mem_primeFactors.mpr ⟨hpp, hpd1, hd1_pos.ne'⟩
                · exact absurd (Nat.mem_primeFactors.mpr ⟨hpp, hpa1, ha1_pos.ne'⟩)
                    (hnot_a a₁ ha1_pos hbad1 ⟨hclean.2.1, hclean.2.2⟩)
            have hd_eq : d₁ = d₂ := by
              rw [← Nat.prod_primeFactors_of_squarefree hd1_sqf, ← Nat.prod_primeFactors_of_squarefree hd2_sqf, hpf_eq]
            have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hd2_pos (by rwa [hd_eq] at heq)
            exact Prod.ext hd_eq ha_eq
          have hcardN : ActPairs.card ≤ Δ.divisors.card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
          exact_mod_cast hcardN
        have hsum_a1 : ∑ a₁ ∈ sqfSupportSet S M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) ≤
            (800 * (Real.log L + 1)) ^ 2 := by
          calc ∑ a₁ ∈ sqfSupportSet S M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))
              ≤ ∑ a₁ ∈ Finset.Icc 1 M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ ≤ (Real.log (M₁t : ℝ) + 1) ^ 2 := sum_divisors_div_le_sq hM1t_ge1
            _ ≤ (800 * (Real.log L + 1)) ^ 2 := pow_le_pow_left₀
                (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M₁t : ℝ) by exact_mod_cast hM1t_ge1); linarith) hlogM1_le 2
        have hsum_da2 :
            ∑ d ∈ Dset, ∑ a₂ ∈ fullSupportSet S M₂t,
              (if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0) ≤
            C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by
          rw [← Finset.sum_product', ← Finset.sum_filter]
          change ∑ _da ∈ ActPairs, (C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ)) ≤ _
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (ActPairs.card : ℝ) * (C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ))
              ≤ (Δ.divisors.card : ℝ) * (C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
            _ = C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by ring
        have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
        calc |W_sm zz|
            ≤ ∑ d ∈ Dset, |approxTermD d zz.1 zz.2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Dset, 2 * ∑ a₁ ∈ sqfSupportSet S M₁t,
                ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
                ∑ a₂ ∈ fullSupportSet S M₂t,
                  (if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                    C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0) :=
              Finset.sum_le_sum hper_d
          _ = 2 * (∑ a₁ ∈ sqfSupportSet S M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))) *
                (∑ d ∈ Dset, ∑ a₂ ∈ fullSupportSet S M₂t,
                  (if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                    C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0)) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              ring
          _ ≤ 2 * (800 * (Real.log L + 1)) ^ 2 * (C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2) := by
              have hnn1 : 0 ≤ ∑ a₁ ∈ sqfSupportSet S M₁t, ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) :=
                Finset.sum_nonneg fun _ _ => by positivity
              have hnn2 : 0 ≤ ∑ d ∈ Dset, ∑ a₂ ∈ fullSupportSet S M₂t,
                  (if isCleanDivMod d zz.1 zz.2 ∧ isBadA2 a₂ then
                    C_bad * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) else 0) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
              have h1 := mul_le_mul_of_nonneg_left hsum_a1 (by norm_num : (0 : ℝ) ≤ 2)
              exact mul_le_mul h1 hsum_da2 hnn2 (by positivity)
          _ = (2 * 800 ^ 2 * C_bad * (Real.log L + 1) ^ 2) * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by ring
          _ ≤ L ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 5) * (Δ.divisors.card : ℝ) ^ 2 := by
              have h1 : 2 * 800 ^ 2 * C_bad * (Real.log L + 1) ^ 2 ≤ L ^ ((1 : ℝ) / 2) := by
                have hnn : 0 ≤ C_bad * (Real.log L + 1) ^ 2 := by positivity
                linarith only [hll_bd, hnn]
              gcongr
          _ ≤ 2 * L ^ 2 * (Δ.divisors.card : ℝ) ^ 2 := by
              have hpow : L ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 5) ≤ L ^ 2 := by
                calc L ^ ((1 : ℝ) / 2) * L ^ ((2 : ℝ) / 5)
                    = L ^ ((1 : ℝ) / 2 + 2 / 5) := (Real.rpow_add hL_pos _ _).symm
                  _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
                  _ = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              nlinarith only [hpow, sq_nonneg (Δ.divisors.card : ℝ), sq_nonneg L]
      · rw [abs_zero]; positivity
  -- STEP 3: Full `gBoxAll ×ˢ gBoxAll` sum with `W_sm` via `norm_sum_gBoxAll_arch_fejer_zero_mean_le`!
  have hstep3 :
      |∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz| ≤
      (1 / 64 : ℝ) * Budget := by
    rw [Finset.sum_product]
    have hswap_d :
        (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * W_sm (z₁, z₂)) =
        ∑ d ∈ Dset, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂ := by
      simp_rw [W_sm, Finset.mul_sum]
      have h1 : ∀ z₁, ∑ z₂ ∈ gBoxAll D₀ D₁, ∑ d ∈ Dset,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂ =
          ∑ d ∈ Dset, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂ :=
        fun _ => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hswap_d]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_d : ∀ d ∈ Dset,
        |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂| ≤
        (800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000 := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hd_odd, hd_sqf⟩
      have hd_ge2 : 2 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hd_le_Dpv : d ≤ D_pv := (Finset.mem_Icc.mp hdI).2
      set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      have hp_odd : Odd p := Odd.of_dvd_nat hd_odd hp_dvd
      set d' := d / p
      have hd_eq : p * d' = d := Nat.mul_div_cancel' hp_dvd
      have hd'_ge1 : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
      have hd'_odd : Odd d' := Odd.of_dvd_nat hd_odd ⟨p, by linarith⟩
      have hcop_pd' : Nat.Coprime p d' := by
        rw [hp.coprime_iff_not_dvd]; intro hdvd
        have hp2 : p ^ 2 ∣ d := by rw [sq, ← hd_eq]; exact Nat.mul_dvd_mul_left p hdvd
        have h1 := hd_sqf p (by simpa [sq] using hp2)
        rw [Nat.isUnit_iff] at h1; exact hp.ne_one h1
      have hpf_d : d.primeFactors = insert p d'.primeFactors := by
        rw [← hd_eq, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        ext q; simp
      have hp_not_d' : p ∉ d'.primeFactors := fun h =>
        hp.not_dvd_one (hcop_pd'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
      set Q₂ := p ^ 2
      have hQ2_ge1 : 1 ≤ Q₂ := Nat.one_le_pow 2 p hp.pos
      have hQ2_odd : Odd Q₂ := hp_odd.pow
      letI : NeZero Q₂ := ⟨by omega⟩
      letI : Fintype (GaussianChen.GMod (Q₂ : GaussianInt)) :=
        Fintype.ofEquiv (ZMod Q₂ × ZMod Q₂) (Equiv.ofBijective (gModNatToPair Q₂) (gModNatToPair_bijective Q₂)).symm
      -- Define `g₂` on `GMod (p^2)` for the factor `p`!
      let g₂ : GaussianInt → GaussianChen.GMod (Q₂ : GaussianInt) → ℂ := fun z₁ r =>
        let u := gModNatToPair (p ^ 2) r
        let Δm : ZMod (p ^ 2) := (z₁.re : ZMod (p ^ 2)) * u.2 - (z₁.im : ZMod (p ^ 2)) * u.1
        if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val ∧ ¬ (p : ℤ) ∣ z₁.re then
          (jacobiSym (z₁.re * (u.1.val : ℤ)) p : ℂ)
        else 0
      have hg2_eq : ∀ z₁ z₂ : GaussianInt,
          g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂) =
            if (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re
            then (jacobiSym (z₁.re * z₂.re) p : ℂ) else 0 := by
        intro z₁ z₂
        dsimp only [g₂]
        rw [gModNatToPair_gModMk]
        have hp_p2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
        set Δm : ZMod (p ^ 2) := (z₁.re : ZMod (p ^ 2)) * (z₂.im : ZMod (p ^ 2)) - (z₁.im : ZMod (p ^ 2)) * (z₂.re : ZMod (p ^ 2))
        have hΔm_eq : Δm = (gCross z₁ z₂ : ZMod (p ^ 2)) := by dsimp only [Δm, gCross]; push_cast; ring
        have hd1 : p ∣ Δm.val ↔ (p : ℤ) ∣ gCross z₁ z₂ := by
          rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hp_p2 (ZMod p)),
              ZMod.natCast_zmod_val, hΔm_eq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hd2 : p ^ 2 ∣ Δm.val ↔ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
          rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, hΔm_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hjac : jacobiSym (z₁.re * (((z₂.re : ZMod (p ^ 2)).val : ℤ))) p = jacobiSym (z₁.re * z₂.re) p := by
          have hcongr : ((((z₂.re : ZMod (p ^ 2)).val : ℤ)) : ZMod p) = (z₂.re : ZMod p) := by
            rw [show ((((z₂.re : ZMod (p ^ 2)).val : ℤ)) : ZMod p) = (((z₂.re : ZMod (p ^ 2)).val : ℕ) : ZMod p) by push_cast; rfl]
            rw [← map_natCast (ZMod.castHom hp_p2 (ZMod p)), ZMod.natCast_zmod_val, map_intCast]
          have hmul : ((z₁.re * (((z₂.re : ZMod (p ^ 2)).val : ℤ)) : ℤ) : ZMod p) = ((z₁.re * z₂.re : ℤ) : ZMod p) := by
            rw [Int.cast_mul, Int.cast_mul, hcongr]
          exact jacobiSym.mod_left' (by
            have hdiv : (p : ℤ) ∣ z₁.re * (((z₂.re : ZMod (p ^ 2)).val : ℤ)) - z₁.re * z₂.re := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmul, sub_self]
            exact (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hdiv)).symm)
        change (if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val ∧ ¬ (p : ℤ) ∣ z₁.re then
            (jacobiSym (z₁.re * (((z₂.re : ZMod (p ^ 2)).val : ℤ))) p : ℂ) else 0) = _
        simp only [hd1, hd2]
        split_ifs
        · rw [hjac]
        · rfl
      have hg2_bd : ∀ z₁ r, ‖g₂ z₁ r‖ ≤ 1 := fun z₁ r => by
        dsimp only [g₂]; split_ifs
        · rcases jacobiSym.trichotomy _ p with h | h | h <;> rw [h] <;> norm_num
        · simp
      have hg2_zero : ∀ z₁ γ : GaussianInt,
          (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod (Q₂ : GaussianInt))).filter IsUnit,
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) γ * r)) = 0 := by
        intro z₁ γ
        by_cases hre : ¬ (p : ℤ) ∣ z₁.re
        · have hj := sum_gMod_units_jacobi_eq_zero (e := 2) hp hp_odd le_rfl z₁ γ
          rw [← hj]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [g₂]; by_cases hc : p ∣ ((z₁.re : ZMod (p ^ 2)) * (gModNatToPair (p ^ 2) (GaussianChen.gModMk ((p ^ 2 : ℕ) : GaussianInt) γ * r)).2 -
              (z₁.im : ZMod (p ^ 2)) * (gModNatToPair (p ^ 2) (GaussianChen.gModMk ((p ^ 2 : ℕ) : GaussianInt) γ * r)).1).val ∧
              ¬ p ^ 2 ∣ ((z₁.re : ZMod (p ^ 2)) * (gModNatToPair (p ^ 2) (GaussianChen.gModMk ((p ^ 2 : ℕ) : GaussianInt) γ * r)).2 -
              (z₁.im : ZMod (p ^ 2)) * (gModNatToPair (p ^ 2) (GaussianChen.gModMk ((p ^ 2 : ℕ) : GaussianInt) γ * r)).1).val
          · rw [if_pos ⟨hc.1, hc.2, hre⟩, if_pos hc]
          · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]
        · refine Finset.sum_eq_zero fun r _ => ?_
          dsimp only [g₂]; exact if_neg (fun h => hre h.2.2)
      -- Split `approxTermD d` over `(a₁, a₂)`!
      have hswap_tr :
          (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂) =
          (jacWeight d * C0_d d) *
            ∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
              ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
                  α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                    (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
                    truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ *
                    tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
                    (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0) := by
        have hterm : ∀ z₁ z₂,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ * approxTermD d z₁ z₂ =
            (jacWeight d * C0_d d) *
              ∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
                ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                    (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
                    truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ *
                    tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
                    (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0) := fun z₁ z₂ => by
          dsimp only [approxTermD, prodTruncRatio]
          rw [hsqf_empty, Finset.sum_singleton]
          by_cases hcl : isCleanDivMod d z₁ z₂
          · rw [if_pos hcl, if_pos hcl]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
          · rw [if_neg hcl, if_neg hcl, mul_zero]
            symm; rw [mul_eq_zero]; right
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := sqfSupportSet (S₂_d d) M₁t)]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂))]
      rw [hswap_tr, abs_mul, abs_of_nonneg (mul_nonneg (jacWeight_bounds d).1 (hC0_bd d).1)]
      have hper_tr : ∀ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
          ∀ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
          |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
              (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
              truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ *
              tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
              (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0)| ≤
          (((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
           ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
          (D₁ : ℝ) * Real.sqrt x / L ^ 12000 := by
        intro a₁ ha₁ a₂ ha₂
        rcases Finset.mem_filter.mp ha₁ with ⟨ha1I, ha1_sqf, ha1_pf⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1 with ⟨ha2I, ha2_pf⟩
        have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha1I).1
        have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
        have ha1_odd : Odd a₁ := by
          rw [← Nat.prod_primeFactors_of_squarefree ha1_sqf]
          exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
            (fun q hq => (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp (ha1_pf hq)).1).2.1)
        have ha2_odd : Odd a₂ := by
          rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
          exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
            (fun q hq => (mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp (ha2_pf hq)).1).2.1.pow)
        set Q_tr := 1 * a₁ ^ 2 * (a₂ * natRad a₂)
        set Q₁ := d' ^ 2 * Q_tr
        have hQtr_ge1 : 1 ≤ Q_tr := Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.pow_pos ha1_ge1)) (Nat.mul_pos ha2_ge1 (natRad_pos a₂))
        have hQ1_ge1 : 1 ≤ Q₁ := Nat.mul_pos (Nat.pow_pos hd'_ge1) hQtr_ge1
        have hQ1_odd : Odd Q₁ := hd'_odd.pow.mul ((odd_one.mul ha1_odd.pow).mul (ha2_odd.mul (natRad_odd ha2_odd)))
        have hcop12 : Nat.Coprime Q₁ Q₂ := by
          have hp_nd : ∀ n : ℕ, 1 ≤ n → (∀ q ∈ n.primeFactors, q ≠ p) → Nat.Coprime n p := fun n hn hne =>
            (hp.coprime_iff_not_dvd.mpr fun h => hne p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩) rfl).symm
          have hc1 : Nat.Coprime a₁ p := hp_nd a₁ ha1_ge1 fun q hq heq =>
            (Finset.mem_sdiff.mp (ha1_pf hq)).2 (heq ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩)
          have hc2 : Nat.Coprime a₂ p := hp_nd a₂ ha2_ge1 fun q hq heq =>
            (Finset.mem_sdiff.mp (ha2_pf hq)).2 (heq ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩)
          have hcr : Nat.Coprime (natRad a₂) p := hc2.coprime_dvd_left (natRad_dvd (by omega))
          have hctr : Nat.Coprime Q_tr p := (Nat.coprime_one_left p |>.mul_left (hc1.pow_left 2)).mul_left (hc2.mul_left hcr)
          exact ((hcop_pd'.symm.pow_left 2).mul_left hctr).pow_right 2
        have hQ2_disj : ∀ q ∈ Q₂.primeFactors, q ∉ S \ E_d d := fun q hq hmem => by
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))
          rcases Finset.mem_sdiff.mp hmem with ⟨hqS, hqNotE⟩
          exact hqNotE (Finset.mem_inter.mpr ⟨hqS, hq_eq ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩⟩)
        have hQ12_le : ((Q₁ * Q₂ : ℕ) : ℝ) ≤ L ^ (20000 : ℝ) := by
          have hd_sq : d' ^ 2 * Q₂ = d ^ 2 := by dsimp only [Q₂]; rw [← mul_pow, mul_comm d' p, hd_eq]
          have hQ12_eq : Q₁ * Q₂ = d ^ 2 * Q_tr := by dsimp only [Q₁]; rw [mul_assoc, mul_comm Q_tr Q₂, ← mul_assoc, hd_sq]
          have hN : Q₁ * Q₂ ≤ D_pv ^ 2 * (M₁t ^ 2 * (M₂t * M₂t)) := by
            rw [hQ12_eq]
            have h1 := (Finset.mem_Icc.mp ha1I).2
            have h2 := (Finset.mem_Icc.mp ha2I).2
            have hr := (natRad_le ha2_ge1).trans h2
            refine Nat.mul_le_mul (Nat.pow_le_pow_left hd_le_Dpv 2) ?_
            dsimp only [Q_tr]; rw [one_mul]
            exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.mul_le_mul h2 hr)
          calc ((Q₁ * Q₂ : ℕ) : ℝ) ≤ (D_pv : ℝ) ^ 2 * ((M₁t : ℝ) ^ 2 * ((M₂t : ℝ) * (M₂t : ℝ))) := by exact_mod_cast hN
            _ ≤ (L ^ 8500) ^ 2 * ((L ^ 800) ^ 2 * (L ^ 400 * L ^ 400)) := by gcongr
            _ = L ^ 19400 := by ring
            _ ≤ L ^ 20000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            _ = L ^ (20000 : ℝ) := by rw [show (20000 : ℝ) = ((20000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        letI : NeZero Q₁ := ⟨by omega⟩
        letI : Fintype (GaussianChen.GMod (Q₁ : GaussianInt)) :=
          Fintype.ofEquiv (ZMod Q₁ × ZMod Q₁) (Equiv.ofBijective (gModNatToPair Q₁) (gModNatToPair_bijective Q₁)).symm
        have ha0' : (1 : ℕ) ∈ sqfSupportSet (∅ : Finset ℕ) 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, squarefree_one, by simp⟩
        have ha1' : a₁ ∈ sqfSupportSet (S₂_d d) a₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1_ge1, le_rfl⟩, ha1_sqf, ha1_pf⟩
        have ha2' : a₂ ∈ fullSupportSet (S₂_d d) a₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha2_ge1, le_rfl⟩, ha2_pf⟩
        obtain ⟨g_tr, hgtr_eq, hgtr_bd⟩ := exists_modular_tripleLocalWeight
          (Finset.sdiff_subset : S₂_d d ⊆ oddPrimesLe P₀) (Finset.empty_subset _) ha0' ha1' ha2'
        obtain ⟨g_d', hgd'_eq, hgd'_bd⟩ := exists_modular_cleanJacMod d' hd'_ge1
        let g₁ : GaussianInt → GaussianChen.GMod (Q₁ : GaussianInt) → ℂ := fun z₁ r =>
          g_d' z₁ (gModProjOfDvd (dvd_mul_right (d' ^ 2) Q_tr) r) *
          g_tr z₁ (gModProjOfDvd (dvd_mul_left Q_tr (d' ^ 2)) r)
        have hfac_d : ∀ z₁ z₂ : GaussianInt,
            ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
              (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0) : ℝ) : ℂ) =
            g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
            g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂) := by
          intro z₁ z₂
          dsimp only [g₁]
          rw [gModProjOfDvd_gModMk, gModProjOfDvd_gModMk, hgd'_eq z₁ z₂, hgtr_eq z₁ z₂, hg2_eq z₁ z₂]
          have hcl_iff : isCleanDivMod d z₁ z₂ ↔
              isCleanDivMod d' z₁ z₂ ∧
              ((p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) := by
            unfold isCleanDivMod; rw [hpf_d]
            simp only [Finset.mem_insert, forall_eq_or_imp]; tauto
          have hjac_mul : jacobiSym (z₁.re * z₂.re) d =
              jacobiSym (z₁.re * z₂.re) d' * jacobiSym (z₁.re * z₂.re) p := by
            haveI : NeZero d' := ⟨by omega⟩
            haveI : NeZero p := ⟨hp.ne_zero⟩
            rw [← hd_eq, jacobiSym.mul_right, mul_comm]
          by_cases h1 : isCleanDivMod d' z₁ z₂ <;>
          by_cases h2 : (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re
          · rw [if_pos (hcl_iff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, hjac_mul]
            push_cast; ring
          · rw [if_neg (fun h => h2 (hcl_iff.mp h).2), if_pos h1, if_neg h2]; simp
          · rw [if_neg (fun h => h1 (hcl_iff.mp h).1), if_neg h1, if_pos h2]; simp
          · rw [if_neg (fun h => h1 (hcl_iff.mp h).1), if_neg h1, if_neg h2]; simp
        have hcastC :
            |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
                truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ *
                tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
                (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0)| =
            ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              ((α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
                truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ : ℝ) : ℂ) *
                g₁ z₁ (GaussianChen.gModMk (Q₁ : GaussianInt) z₂) *
                g₂ z₁ (GaussianChen.gModMk (Q₂ : GaussianInt) z₂)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1; push_cast
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [mul_assoc _ (g₁ _ _) (g₂ _ _), ← hfac_d z₁ z₂]
          push_cast; ring
        rw [hcastC]
        have hH_le_rpow : (H_gn : ℝ) ≤ L ^ (600 : ℝ) := by
          rw [show (600 : ℝ) = ((600 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hH_le
        have hcall := hmod_bd x hx_mod D₀ D₁ M₀ M₁ k H_gn Q₁ Q₂ (E_d d) α
          hD₀_lo hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hk hH_ge1 hH_le_rpow
          hQ1_ge1 hQ1_odd hQ2_ge1 hQ2_odd hcop12 hQ2_disj hQ12_le hα
          g₁ g₂
          (((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
           ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)))
          1 (by positivity) zero_le_one
          (fun z₁ hz₁ r => by
            dsimp only [g₁]; rw [norm_mul]
            have h1 := hgd'_bd z₁ (gModProjOfDvd (dvd_mul_right (d' ^ 2) Q_tr) r)
            have h2 := hgtr_bd z₁ (mem_gBoxAll_iff.mp hz₁).1 (gModProjOfDvd (dvd_mul_left Q_tr (d' ^ 2)) r)
            simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one, div_one, one_mul] at h2
            have hm := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            rwa [one_mul] at hm)
          (fun z₁ _ r => hg2_bd z₁ r)
          (fun z₁ _ γ _ => hg2_zero z₁ γ)
        rw [mul_one, show (12000 : ℝ) = ((12000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hcall
        exact hcall
      have hsum_tr :
          |∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
            ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
              ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
                α z₁.norm.toNat * α z₂.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ z₁ z₂ *
                  (∏ q ∈ S \ E_d d, baseU q z₁) * (∏ q ∈ S \ E_d d, baseU q z₂) *
                  truncBaseGNEx P₀ H_gn (E_d d) z₁ z₂ *
                  tripleLocalWeight 1 a₁ a₂ z₁ z₂ *
                  (if isCleanDivMod d z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℝ) else 0)| ≤
          ((800 * L) ^ 2 * L ^ 2400) * ((D₁ : ℝ) * Real.sqrt x / L ^ 12000) := by
        calc _ ≤ ∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
                ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  (((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                   ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                  ((D₁ : ℝ) * Real.sqrt x / L ^ 12000) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ ha₁ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ ha₂ => by
                  have := hper_tr a₁ ha₁ a₂ ha₂
                  linarith only [this, show
                    (((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                     ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                      (D₁ : ℝ) * Real.sqrt x / L ^ 12000 =
                    (((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                     ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                      ((D₁ : ℝ) * Real.sqrt x / L ^ 12000) by ring]))
          _ = (∑ a₁ ∈ sqfSupportSet (S₂_d d) M₁t,
                ∑ a₂ ∈ (fullSupportSet (S₂_d d) M₂t).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
                  ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) *
                ((D₁ : ℝ) * Real.sqrt x / L ^ 12000) := by simp_rw [← Finset.sum_mul]
          _ ≤ ((800 * L) ^ 2 * L ^ 2400) * ((D₁ : ℝ) * Real.sqrt x / L ^ 12000) :=
              mul_le_mul_of_nonneg_right (hM1_sum_bd d hd) (by positivity)
      have hjc1 : jacWeight d * C0_d d ≤ 1 := by
        have := mul_le_mul (jacWeight_bounds d).2 (hC0_bd d).2 (hC0_bd d).1 zero_le_one; linarith only [this]
      calc (jacWeight d * C0_d d) * |_|
          ≤ 1 * (((800 * L) ^ 2 * L ^ 2400) * ((D₁ : ℝ) * Real.sqrt x / L ^ 12000)) :=
            mul_le_mul hjc1 hsum_tr (abs_nonneg _) zero_le_one
        _ = (800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000 := by ring
    calc ∑ d ∈ Dset, |∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁, _|
        ≤ ∑ _d ∈ Dset, ((800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000) := Finset.sum_le_sum hper_d
      _ = (Dset.card : ℝ) * ((800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L ^ 8500 * ((800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000) :=
          mul_le_mul_of_nonneg_right hDset_card (by positivity)
      _ ≤ (1 / 64 : ℝ) * Budget := by
          dsimp only [Budget]
          have hL1056 : (800 ^ 2 : ℝ) * (64 * 576) ≤ L ^ 1056 := by
            calc (800 ^ 2 : ℝ) * (64 * 576) ≤ (10 ^ 6 : ℝ) ^ 2 := by norm_num
              _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
              _ ≤ L ^ 1056 := pow_le_pow_right₀ hL_ge1 (by norm_num)
          have hfrac : L ^ 8500 * ((800 * L) ^ 2 * L ^ 2400 / L ^ 12000) ≤ (1 / 64 : ℝ) / (576 * L ^ 42) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc L ^ 8500 * ((800 * L) ^ 2 * L ^ 2400) * (576 * L ^ 42)
                = ((800 ^ 2 : ℝ) * (64 * 576)) * (L ^ 10944 / 64) := by ring
              _ ≤ L ^ 1056 * (L ^ 10944 / 64) := mul_le_mul_of_nonneg_right hL1056 (by positivity)
              _ = (1 / 64 : ℝ) * L ^ 12000 := by ring
          calc L ^ 8500 * ((800 * L) ^ 2 * L ^ 2400 * (D₁ : ℝ) * Real.sqrt x / L ^ 12000)
              = (L ^ 8500 * ((800 * L) ^ 2 * L ^ 2400 / L ^ 12000)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
            _ ≤ ((1 / 64 : ℝ) / (576 * L ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- Combine Steps 1, 2, 3: `1/64 + 1/128 + 1/64 = 5/128 ≤ 1/16`!
  have hsub_sg : superGoodOffPos x δ D₀ D₁ ⊆ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let A_sum := ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
      ((∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
          (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) -
        W_sm zz)
  let B_sum := ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz
  let C_sum := ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
    α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz
  have hsplit_sg :
      (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
          ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
            (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) =
      (A_sum + B_sum) - C_sum := by
    have h1 : (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz) =
        B_sum - C_sum := by
      have := Finset.sum_sdiff hsub_sg (f := fun zz =>
        α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz)
      linarith only [this]
    have h2 : (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 *
            ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ D_pv),
              (∏ p ∈ S₂_d d, localF2NonJac P₀ zz.1 zz.2 p) * jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) =
        A_sum + ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2 * W_sm zz := by
      dsimp only [A_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun zz _ => by ring
    linarith only [h1, h2]
  have hC_bd : |C_sum| ≤ (1 / 128 : ℝ) * Budget :=
    (Finset.abs_sum_le_sum_abs _ _).trans hstep2
  rw [hsplit_sg]
  calc |(A_sum + B_sum) - C_sum|
      ≤ |A_sum + B_sum| + |C_sum| := abs_sub _ _
    _ ≤ (|A_sum| + |B_sum|) + |C_sum| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((1 / 64 : ℝ) * Budget + (1 / 64 : ℝ) * Budget) + (1 / 128 : ℝ) * Budget :=
        (add_le_add) (add_le_add hstep1 hstep3) hC_bd
    _ ≤ (1 / 16 : ℝ) * Budget := by linarith only [hBudget_nn]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
