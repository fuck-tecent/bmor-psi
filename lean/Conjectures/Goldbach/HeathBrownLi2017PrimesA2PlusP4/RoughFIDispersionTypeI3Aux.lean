import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegral
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI1
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI1b
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyPiecewise

/-!
# Type I Dispersion Closure (Auxiliary): Lower Range, Main Term Lower Bound, Monotonicity, and Dyadic Partitions

Provides foundational ingredients for `RoughFIDispersionTypeI3`:
1. `card_primaryPrimitive_norm_eq_le_divisors`: for odd `m >= 1`, the number of primary primitive
   Gaussian integers of norm `m` is at most `(Nat.divisors m).card`.
2. `noncoprime_sqf_quotient_count_le`: uniform bound on non-coprime box pairs `(k, b)` paired
   with an odd squarefree divisor `d` and quotient `m = ((2k)^2 + b^4) / d <= R`.
3. `boxRoughCount_typeI_54_full`: extends `boxRoughCount_coprime_typeI_54` to the full
   `boxRoughCount` remainder over `oddSqfModuli (floor (X^(54/100)))`.
4. `eventually_boxRoughMainTerm_ge`: proves `X^(3/4) / (log X)^(1/4) <= boxRoughMainTerm X z0`
   for `z0 = floor ((log X)^30)`.
5. `eventually_posOffdiagBoundTerm_small_25`: extends `eventually_posOffdiagBoundTerm_small`
   to `X^(25/100) <= M <= X^(46/100)` via monotonicity of `posOffdiagBoundTerm / M`.
6. `sum_annulusBoxIntegral_eq_boxDensityUnit` and `boxRoughCount_dyadic_partition`: exact
   dyadic decomposition over powers of 2 for `annulusBoxIntegral` and `boxRoughCount`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 1: Primary Primitive Norm Count and Elementary Counting Tools -/

section NormCountAndNonCoprime

lemma mem_oddSqfModuli_iff3 {D d : ℕ} :
    d ∈ oddSqfModuli D ↔ 1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d := by
  unfold oddSqfModuli
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- Square root count of `-1` (represented as `m - 1`) modulo any odd `m >= 1` is at most `tau(m)`. -/
lemma sqRoots_neg_one_card_le_divisors {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    (sqRoots m (m - 1)).card ≤ (Nat.divisors m).card := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hcard : (sqRoots 1 0).card ≤ 1 := by
        calc (sqRoots 1 0).card ≤ (Finset.range 1).card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_range 1
      simpa using hcard
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := by
        rcases hp_dvd with ⟨r, hr⟩; rw [hr] at hodd; exact (Nat.odd_mul.mp hodd).1
      set k := n.factorization p
      have hk : 1 ≤ k := by
        have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        omega
      set a := p ^ k
      set b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hnab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have ha1 : 1 ≤ a := Nat.one_le_pow k p hp.pos
      have hb1 : 1 ≤ b := Nat.ordCompl_pos p (by omega)
      have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left k
      have hb_odd : Odd b := by
        rw [← hnab] at hodd; exact (Nat.odd_mul.mp hodd).2
      have hsq_eq : (sqRoots n (n - 1)).card = (sqRoots a (n - 1)).card * (sqRoots b (n - 1)).card := by
        rw [← hnab]; exact sqRoots_mul_card ha1 hb1 hcop
      have hmod_eq : ∀ q : ℕ, 1 ≤ q → q ∣ n → (sqRoots q (n - 1)).card = (sqRoots q (q - 1)).card := by
        intro q hq hqn
        congr 1; ext u; unfold sqRoots; simp only [Finset.mem_filter, Finset.mem_range]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rcases hqn with ⟨r, hr⟩
        have h1 : (n - 1) % q = q - 1 := by
          have h2 : q ∣ (n - 1) + 1 := ⟨r, by omega⟩
          have hdiv0 := Nat.dvd_iff_mod_eq_zero.mp h2
          have hltq := Nat.mod_lt (n - 1) (by omega : 0 < q)
          have hadd : ((n - 1) % q + 1) % q = 0 := by
            rw [← Nat.add_mod_left]; simpa [Nat.add_mod] using hdiv0
          by_contra hne
          have hlt : (n - 1) % q + 1 < q := by omega
          rw [Nat.mod_eq_of_lt hlt] at hadd; omega
        rw [h1, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
      have hmod_a : (sqRoots a (n - 1)).card = (sqRoots a (a - 1)).card := hmod_eq a ha1 ha_dvd
      have hmod_b : (sqRoots b (n - 1)).card = (sqRoots b (b - 1)).card :=
        hmod_eq b hb1 ⟨a, by rw [mul_comm]; exact hnab.symm⟩
      have hcop_a : Nat.Coprime (a - 1) p := by
        have hpa : p ∣ a := dvd_pow_self p (by omega)
        have h1 : Nat.gcd (a - 1) p ∣ a := (Nat.gcd_dvd_right _ _).trans hpa
        have h2 : Nat.gcd (a - 1) p ∣ a - 1 := Nat.gcd_dvd_left _ _
        have h3 : Nat.gcd (a - 1) p ∣ a - (a - 1) := Nat.dvd_sub h1 h2
        have h4 : a - (a - 1) = 1 := by omega
        rw [h4] at h3
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one h3)
      have ha_card : (sqRoots a (a - 1)).card ≤ (Nat.divisors a).card := by
        have hsp := sqRoots_odd_prime_pow_card hp hp_odd hk hcop_a
        have hjac_le : jacobiSym ((a - 1 : ℕ) : ℤ) p ≤ 1 := by
          rcases jacobiSym.trichotomy ((a - 1 : ℕ) : ℤ) p with h | h | h <;> omega
        have h2le : (sqRoots a (a - 1)).card ≤ 2 := by
          have hZ : ((sqRoots a (a - 1)).card : ℤ) ≤ 2 := by dsimp only [a]; linarith
          exact_mod_cast hZ
        have hdiv_a : (Nat.divisors a).card = k + 1 := by
          dsimp only [a]; rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        omega
      have hb_lt : b < n := by
        have ha_gt1 : 1 < a := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      have hb_card : (sqRoots b (b - 1)).card ≤ (Nat.divisors b).card := ih b hb_lt hb1 hb_odd
      have hdiv_mul : (Nat.divisors n).card = (Nat.divisors a).card * (Nat.divisors b).card := by
        rw [← hnab, hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
      rw [hsq_eq, hmod_a, hmod_b, hdiv_mul]
      exact Nat.mul_le_mul ha_card hb_card

private lemma zmod_isUnit_of_coprime_natAbs {m : ℕ} [NeZero m] {x : ℤ}
    (hcop : Nat.Coprime x.natAbs m) : IsUnit (x : ZMod m) := by
  have hcopZ : IsCoprime x (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]; exact hcop
  rcases hcopZ with ⟨a, b, hab⟩
  have hzm : (a : ZMod m) * (x : ZMod m) = 1 := by
    have h1 := congrArg (Int.cast (R := ZMod m)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
      Int.cast_one] at h1
    exact h1
  exact isUnit_iff_exists_inv'.mpr ⟨(a : ZMod m), hzm⟩

/-- For any odd `m >= 1` and any finite set `S` of primary primitive Gaussian integers of norm `m`,
`S.card <= (Nat.divisors m).card`. -/
lemma card_primaryPrimitive_norm_eq_le_divisors {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    {S : Finset GaussianInt}
    (hS : ∀ w ∈ S, IsPrimary w ∧ IsPrimitive w ∧ w.norm = (m : ℤ)) :
    S.card ≤ (Nat.divisors m).card := by
  have : NeZero m := ⟨by omega⟩
  have hcop_re_im : ∀ w ∈ S, Nat.Coprime w.re.natAbs m ∧ Nat.Coprime w.im.natAbs m := by
    intro w hw
    rcases hS w hw with ⟨_, hprim, hnorm⟩
    have hre2 : (w.re : ℤ) ^ 2 + (w.im : ℤ) ^ 2 = (m : ℤ) := by rw [← gnorm_eq]; exact hnorm
    have hcop_rw : Nat.Coprime w.re.natAbs w.im.natAbs := by
      unfold IsPrimitive at hprim; rwa [Int.gcd] at hprim
    constructor
    · have hg : Nat.gcd w.re.natAbs m ∣ w.im.natAbs ^ 2 := by
        have h1 : (Nat.gcd w.re.natAbs m : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_right _ _
        have h2 : (Nat.gcd w.re.natAbs m : ℤ) ∣ w.re := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have h3 : (Nat.gcd w.re.natAbs m : ℤ) ∣ w.im ^ 2 := by
          have : w.im ^ 2 = (m : ℤ) - w.re ^ 2 := by linarith
          rw [this]; exact dvd_sub h1 (dvd_pow h2 (by norm_num))
        rw [← Int.natAbs_sq] at h3; exact_mod_cast h3
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_one_of_dvd_one ((hcop_rw.symm.pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_left _ _)))
    · have hg : Nat.gcd w.im.natAbs m ∣ w.re.natAbs ^ 2 := by
        have h1 : (Nat.gcd w.im.natAbs m : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_right _ _
        have h2 : (Nat.gcd w.im.natAbs m : ℤ) ∣ w.im := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have h3 : (Nat.gcd w.im.natAbs m : ℤ) ∣ w.re ^ 2 := by
          have : w.re ^ 2 = (m : ℤ) - w.im ^ 2 := by linarith
          rw [this]; exact dvd_sub h1 (dvd_pow h2 (by norm_num))
        rw [← Int.natAbs_sq] at h3; exact_mod_cast h3
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_one_of_dvd_one ((hcop_rw.pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_left _ _)))
  have hmap : ∀ w ∈ S,
      (((w.re : ZMod m) * (w.im : ZMod m)⁻¹).val) ∈ sqRoots m (m - 1) := by
    intro w hw
    rcases hS w hw with ⟨_, _, hnorm⟩
    have hre2 : (w.re : ℤ) ^ 2 + (w.im : ℤ) ^ 2 = (m : ℤ) := by rw [← gnorm_eq]; exact hnorm
    have hre_unit : IsUnit (w.re : ZMod m) := zmod_isUnit_of_coprime_natAbs (hcop_re_im w hw).1
    have him_unit : IsUnit (w.im : ZMod m) := zmod_isUnit_of_coprime_natAbs (hcop_re_im w hw).2
    have hprod_unit : IsUnit ((w.re : ZMod m) * (w.im : ZMod m)⁻¹) :=
      hre_unit.mul (isUnit_iff_exists_inv'.mpr ⟨(w.im : ZMod m), ZMod.mul_inv_of_unit _ him_unit⟩)
    have hsq_zmod : ((w.re : ZMod m) * (w.im : ZMod m)⁻¹) ^ 2 = ((m - 1 : ℕ) : ZMod m) := by
      have h1 : (w.re : ZMod m) ^ 2 + (w.im : ZMod m) ^ 2 = 0 := by
        have := congrArg (Int.cast (R := ZMod m)) hre2
        simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at this
        exact this
      have h2 : (w.im : ZMod m) * (w.im : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ him_unit
      have h3 : ((w.re : ZMod m) * (w.im : ZMod m)⁻¹) ^ 2 + 1 = 0 := by
        calc ((w.re : ZMod m) * (w.im : ZMod m)⁻¹) ^ 2 + 1
            = ((w.re : ZMod m) ^ 2 + (w.im : ZMod m) ^ 2) * ((w.im : ZMod m)⁻¹) ^ 2 := by
              rw [add_mul, mul_pow]; congr 1
              rw [← mul_pow, h2, one_pow]
          _ = 0 := by rw [h1, zero_mul]
      have h4 : ((m - 1 : ℕ) : ZMod m) = -1 := by
        have : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
          have hcast : (((m - 1) + 1 : ℕ) : ZMod m) = (m : ZMod m) := by congr 1; omega
          simpa using hcast.trans (ZMod.natCast_self m)
        exact eq_neg_of_add_eq_zero_left this
      rw [h4]; exact eq_neg_of_add_eq_zero_left h3
    unfold sqRoots
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_, ?_⟩
    · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hprod_unit
    · rw [← ZMod.natCast_eq_natCast_iff']
      push_cast; rw [ZMod.natCast_zmod_val, hsq_zmod]
  have hinj : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      (((w₁.re : ZMod m) * (w₁.im : ZMod m)⁻¹).val) =
      (((w₂.re : ZMod m) * (w₂.im : ZMod m)⁻¹).val) → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    rcases hS w₁ hw₁ with ⟨hpri₁, _, hnorm₁⟩
    rcases hS w₂ hw₂ with ⟨hpri₂, _, hnorm₂⟩
    have hzm_eq : (w₁.re : ZMod m) * (w₁.im : ZMod m)⁻¹ = (w₂.re : ZMod m) * (w₂.im : ZMod m)⁻¹ :=
      ZMod.val_injective m heq
    have hunit1 : IsUnit (w₁.im : ZMod m) := zmod_isUnit_of_coprime_natAbs (hcop_re_im w₁ hw₁).2
    have hunit2 : IsUnit (w₂.im : ZMod m) := zmod_isUnit_of_coprime_natAbs (hcop_re_im w₂ hw₂).2
    have hcross_zmod : (w₁.re : ZMod m) * (w₂.im : ZMod m) - (w₂.re : ZMod m) * (w₁.im : ZMod m) = 0 := by
      have h1 := congrArg (fun x => x * ((w₁.im : ZMod m) * (w₂.im : ZMod m))) hzm_eq
      have hu1 : (w₁.im : ZMod m)⁻¹ * (w₁.im : ZMod m) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit1
      have hu2 : (w₂.im : ZMod m)⁻¹ * (w₂.im : ZMod m) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit2
      have hL : (w₁.re : ZMod m) * (w₁.im : ZMod m)⁻¹ * ((w₁.im : ZMod m) * (w₂.im : ZMod m)) =
          (w₁.re : ZMod m) * (w₂.im : ZMod m) := by
        calc _ = (w₁.re : ZMod m) * ((w₁.im : ZMod m)⁻¹ * (w₁.im : ZMod m)) * (w₂.im : ZMod m) := by ring
          _ = (w₁.re : ZMod m) * (w₂.im : ZMod m) := by rw [hu1, mul_one]
      have hR : (w₂.re : ZMod m) * (w₂.im : ZMod m)⁻¹ * ((w₁.im : ZMod m) * (w₂.im : ZMod m)) =
          (w₂.re : ZMod m) * (w₁.im : ZMod m) := by
        calc _ = (w₂.re : ZMod m) * ((w₂.im : ZMod m)⁻¹ * (w₂.im : ZMod m)) * (w₁.im : ZMod m) := by ring
          _ = (w₂.re : ZMod m) * (w₁.im : ZMod m) := by rw [hu2, mul_one]
      rw [hL, hR] at h1; exact sub_eq_zero.mpr h1
    have hdvd_im : (m : ℤ) ∣ (w₁.re * w₂.im - w₂.re * w₁.im) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hcross_zmod
    set A : ℤ := w₁.re * w₂.re + w₁.im * w₂.im
    set B : ℤ := w₁.re * w₂.im - w₂.re * w₁.im
    have hAB_sq : A ^ 2 + B ^ 2 = (m : ℤ) ^ 2 := by
      have hn1 : w₁.re ^ 2 + w₁.im ^ 2 = (m : ℤ) := by rw [← gnorm_eq]; exact hnorm₁
      have hn2 : w₂.re ^ 2 + w₂.im ^ 2 = (m : ℤ) := by rw [← gnorm_eq]; exact hnorm₂
      dsimp only [A, B]; nlinarith
    rcases hdvd_im with ⟨k, hk⟩
    have hk_sq : k ^ 2 ≤ 1 := by
      have hm_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
      have h1 : (m : ℤ) ^ 2 * k ^ 2 ≤ (m : ℤ) ^ 2 * 1 := by
        have : B ^ 2 = (m : ℤ) ^ 2 * k ^ 2 := by rw [hk]; ring
        nlinarith [sq_nonneg A]
      exact le_of_mul_le_mul_left h1 hm_pos
    have hB_even : (2 : ℤ) ∣ B := by
      have him1 : (2 : ℤ) ∣ w₁.im := Int.dvd_of_emod_eq_zero hpri₁.2.1
      have him2 : (2 : ℤ) ∣ w₂.im := Int.dvd_of_emod_eq_zero hpri₂.2.1
      dsimp only [B]; exact dvd_sub (dvd_mul_of_dvd_right him2 _) (dvd_mul_of_dvd_right him1 _)
    have hk_zero : k = 0 := by
      by_contra hne
      have hk1 : k = 1 ∨ k = -1 := by
        have hlo : -1 ≤ k := by nlinarith
        have hhi : k ≤ 1 := by nlinarith
        omega
      rcases hk1 with rfl | rfl
      · rw [mul_one] at hk; rw [hk] at hB_even
        rcases hB_even with ⟨t, ht⟩
        exact (Nat.not_even_iff_odd.mpr hodd) ⟨t.natAbs, by omega⟩
      · rw [mul_neg_one] at hk; rw [hk] at hB_even
        rcases hB_even with ⟨t, ht⟩
        exact (Nat.not_even_iff_odd.mpr hodd) ⟨(-t).natAbs, by omega⟩
    have hB0 : B = 0 := by rw [hk, hk_zero, mul_zero]
    have hAsq : A ^ 2 = (m : ℤ) ^ 2 := by rw [hB0] at hAB_sq; linarith
    have hA_cases : A = (m : ℤ) ∨ A = -(m : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hAsq
    have hw2_ne : w₂ ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hnorm₂; omega
    have hprod_eq : w₁ * star w₂ = (⟨A, -B⟩ : GaussianInt) := by
      apply Zsqrtd.ext
      · dsimp only [A]; simp
      · dsimp only [B]; simp; ring
    rcases hA_cases with hA | hA
    · have h1 : w₁ * star w₂ = w₂ * star w₂ := by
        rw [hprod_eq, hA, hB0, neg_zero, mul_star_eq_norm, hnorm₂]; apply Zsqrtd.ext <;> simp
      have hst_ne : star w₂ ≠ 0 := by intro h0; exact hw2_ne (by simpa using congrArg star h0)
      exact mul_right_cancel₀ hst_ne h1
    · have h1 : w₁ * star w₂ = (-w₂) * star w₂ := by
        rw [hprod_eq, hA, hB0, neg_zero, neg_mul, mul_star_eq_norm, hnorm₂]; apply Zsqrtd.ext <;> simp
      have hst_ne : star w₂ ≠ 0 := by intro h0; exact hw2_ne (by simpa using congrArg star h0)
      have hneg : w₁ = -w₂ := mul_right_cancel₀ hst_ne h1
      exfalso
      have hp1 := hpri₁.2.2; have hp2 := hpri₂.2.2
      rw [hneg] at hp1
      have hre_neg : (-w₂).re = -w₂.re := rfl
      have him_neg : (-w₂).im = -w₂.im := rfl
      rw [hre_neg, him_neg] at hp1
      omega
  exact (Finset.card_le_card_of_injOn (fun w : GaussianInt => ((w.re : ZMod m) * (w.im : ZMod m)⁻¹).val) hmap hinj).trans
    (sqRoots_neg_one_card_le_divisors hm hodd)

/-- If `d` is squarefree and `d * m = d₀^2 * N`, then `d₀ ∣ m`. -/
lemma dvd_of_sqf_mul_eq_sq_mul {d m d₀ N : ℕ} (hsqf : Squarefree d)
    (hm_ne : m ≠ 0) (hd₀_ne : d₀ ≠ 0) (heq : d * m = d₀ ^ 2 * N) :
    d₀ ∣ m := by
  have hd_ne : d ≠ 0 := hsqf.ne_zero
  have hN_ne : N ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at heq
    exact mul_ne_zero hd_ne hm_ne heq
  rw [← Nat.factorization_le_iff_dvd hd₀_ne hm_ne]
  intro p
  by_cases hp : Nat.Prime p
  · have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul hd_ne hm_ne, Nat.factorization_mul (pow_ne_zero 2 hd₀_ne) hN_ne,
      Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
    have hd_le1 : d.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ d.factorization p := by omega
      have hp2 : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization hd_ne).mpr h2
      have hunit : IsUnit p := hsqf p (by simpa [sq] using hp2)
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Number of `b ∈ Icc 1 B` with `d₀ ∣ b^2` is at most `B / √d₀`. -/
lemma card_Icc_dvd_sq_le {B d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    (((Finset.Icc 1 B).filter (fun b => d₀ ∣ b ^ 2)).card : ℝ) ≤ (B : ℝ) / Real.sqrt (d₀ : ℝ) := by
  set r := ∏ p ∈ d₀.primeFactors, p ^ ((d₀.factorization p + 1) / 2)
  have hr_pos : 0 < r := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd₀_le_r2 : d₀ ≤ r ^ 2 := by
    have hd_eq : d₀ = ∏ p ∈ d₀.primeFactors, p ^ (d₀.factorization p) :=
      Nat.prod_primeFactors_pow_factorization (by omega : d₀ ≠ 0)
    have hr2_eq : r ^ 2 = ∏ p ∈ d₀.primeFactors, p ^ (2 * ((d₀.factorization p + 1) / 2)) := by
      dsimp only [r]; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
    rw [hd_eq, hr2_eq]
    refine Finset.prod_le_prod fun p hp => ?_
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)
  have hr_dvd_of_sq : ∀ b : ℕ, 1 ≤ b → d₀ ∣ b ^ 2 → r ∣ b := by
    intro b hb hdvd
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro p
    by_cases hp : Nat.Prime p
    · have hfac_r : r.factorization p = if p ∈ d₀.primeFactors then (d₀.factorization p + 1) / 2 else 0 := by
        dsimp only [r]
        rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
        have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := fun s f =>
          map_sum (Finsupp.applyAddHom (M := ℕ) p) f s
        rw [hsum_apply]
        by_cases hmem : p ∈ d₀.primeFactors
        · rw [ite_eq_left hmem, Finset.sum_eq_single p]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
          · intro q hq hne
            have hqp := Nat.prime_of_mem_primeFactors hq
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization,
              Finsupp.single_eq_of_ne hne.symm, mul_zero]
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hmem]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hne : q ≠ p := fun h => hmem (h ▸ hq)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization,
            Finsupp.single_eq_of_ne hne.symm, mul_zero]
      rw [hfac_r]
      by_cases hmem : p ∈ d₀.primeFactors
      · rw [ite_eq_left hmem]
        have hle := (Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero 2 (by omega))).mpr hdvd p
        rw [Nat.factorization_pow] at hle
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
        omega
      · rw [ite_eq_right hmem]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsub : (Finset.Icc 1 B).filter (fun b => d₀ ∣ b ^ 2) ⊆
      (Finset.Icc 1 (B / r)).image (fun m => r * m) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbI, hdvd⟩
    have hbI' := Finset.mem_Icc.mp hbI
    rcases hr_dvd_of_sq b hbI'.1 hdvd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by by_contra h; push Not at h; interval_cases m; simp at hbI'
    have hm_le : m ≤ B / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by linarith [hbI'.2])
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, rfl⟩
  have hcard : ((Finset.Icc 1 B).filter (fun b => d₀ ∣ b ^ 2)).card ≤ B / r := by
    calc _ ≤ ((Finset.Icc 1 (B / r)).image (fun m => r * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (B / r)).card := Finset.card_image_le
      _ = B / r := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (B / r) 1
  have hsqrt_le : Real.sqrt (d₀ : ℝ) ≤ (r : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg r)]
    exact_mod_cast hd₀_le_r2
  have hdiv : ((B / r : ℕ) : ℝ) ≤ (B : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hr_pos)]; exact_mod_cast Nat.div_mul_le_self B r
  calc (((Finset.Icc 1 B).filter (fun b => d₀ ∣ b ^ 2)).card : ℝ)
      ≤ ((B / r : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (B : ℝ) / (r : ℝ) := hdiv
    _ ≤ (B : ℝ) / Real.sqrt (d₀ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg B) (Real.sqrt_pos.mpr (by exact_mod_cast hd₀)) hsqrt_le

/-- For a primitive primary Gaussian integer `w` of odd norm `m` and any `c : ℕ`,
the count of `k ∈ Icc 1 K` with `w ∣ ⟨2 * k, c⟩` is at most `K / m + 1`. -/
lemma card_Icc_primary_dvd_pair_le {w : GaussianInt} {K c : ℕ}
    (hpri : IsPrimary w) (hprim : IsPrimitive w) :
    ((Finset.Icc (1 : ℕ) K).filter (fun k : ℕ => w ∣ (⟨(2 * (k : ℤ)), (c : ℤ)⟩ : GaussianInt))).card ≤
      K / w.norm.natAbs + 1 := by
  have hre_odd : ¬ (2 : ℤ) ∣ w.re := by intro hd; have := Int.emod_eq_zero_of_dvd hd; linarith [hpri.1]
  have him_even : (2 : ℤ) ∣ w.im := Int.dvd_of_emod_eq_zero hpri.2.1
  have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hm_pos : 0 < w.norm.natAbs := by
    have hne : w.re ≠ 0 := by intro h0; exact hre_odd (h0 ▸ dvd_zero 2)
    have hsq_pos : (0 : ℤ) < w.re ^ 2 := sq_pos_of_ne_zero hne
    have hpos : 0 < w.norm := by rw [gnorm_eq]; linarith [sq_nonneg w.im]
    omega
  have hm_odd : Odd w.norm.natAbs := by
    have h1 : ¬ (2 : ℤ) ∣ w.norm := by
      rw [gnorm_eq]; intro hd
      have h2 : (2 : ℤ) ∣ w.im ^ 2 := dvd_pow him_even (by norm_num)
      have h3 : (2 : ℤ) ∣ w.re * w.re := by
        have : w.re * w.re = w.re ^ 2 + w.im ^ 2 - w.im ^ 2 := by ring
        rw [this]; exact dvd_sub hd h2
      exact hre_odd (Int.prime_two.dvd_or_dvd h3 |>.elim id id)
    rw [Nat.odd_iff]
    by_contra hne
    have hev : 2 ∣ w.norm.natAbs := by omega
    have : (2 : ℤ) ∣ w.norm := by
      rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast hev
    exact h1 this
  have hcop_re : Nat.Coprime w.re.natAbs w.norm.natAbs := by
    have hcop_rw : Nat.Coprime w.re.natAbs w.im.natAbs := by
      unfold IsPrimitive at hprim; rwa [Int.gcd] at hprim
    have hg : Nat.gcd w.re.natAbs w.norm.natAbs ∣ w.im.natAbs ^ 2 := by
      have h1 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.norm := by
        rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast Nat.gcd_dvd_right _ _
      have h2 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.re :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have h3 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.im ^ 2 := by
        have : w.im ^ 2 = w.norm - w.re ^ 2 := by rw [gnorm_eq]; ring
        rw [this]; exact dvd_sub h1 (dvd_pow h2 (by norm_num))
      rw [← Int.natAbs_sq] at h3; exact_mod_cast h3
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_one_of_dvd_one ((hcop_rw.symm.pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_left _ _)))
  set S : Finset ℕ := (Finset.Icc (1 : ℕ) K).filter (fun k : ℕ => w ∣ (⟨(2 * (k : ℤ)), (c : ℤ)⟩ : GaussianInt))
  set m : ℕ := w.norm.natAbs
  have hmod_eq : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ % m = k₂ % m := by
    intro k₁ hk₁ k₂ hk₂
    rcases (Finset.mem_filter.mp hk₁).2 with ⟨z₁, hz₁⟩
    rcases (Finset.mem_filter.mp hk₂).2 with ⟨z₂, hz₂⟩
    have hdiff : w * (z₁ - z₂) = (⟨(2 * ((k₁ : ℤ) - (k₂ : ℤ))), 0⟩ : GaussianInt) := by
      rw [mul_sub, ← hz₁, ← hz₂]
      apply Zsqrtd.ext
      · simp; ring
      · simp
    have hmul_star : (w.norm : ℤ) * (z₁ - z₂).re = 2 * ((k₁ : ℤ) - (k₂ : ℤ)) * w.re := by
      have h1 := congrArg (fun g => (star w * g).re) hdiff
      have hL : (star w * (w * (z₁ - z₂))).re = w.norm * (z₁ - z₂).re := by
        have hst : star w * w = (w.norm : GaussianInt) := by
          rw [mul_comm]; exact mul_star_eq_norm w
        rw [← mul_assoc, hst]; simp
      have hR : (star w * (⟨2 * ((k₁ : ℤ) - (k₂ : ℤ)), 0⟩ : GaussianInt)).re =
          2 * ((k₁ : ℤ) - (k₂ : ℤ)) * w.re := by
        simp; ring
      rw [hL, hR] at h1; exact h1
    have hdvd : (m : ℤ) ∣ 2 * ((k₁ : ℤ) - (k₂ : ℤ)) * w.re := by
      refine ⟨(z₁ - z₂).re, ?_⟩
      rw [Int.natAbs_of_nonneg hwn_nn]; exact hmul_star.symm
    have hcop2re : IsCoprime (m : ℤ) (2 * w.re) := by
      have hcop2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hm_odd
      have h1 : Nat.Coprime m (2 * w.re.natAbs) := hcop2.mul_right hcop_re.symm
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Int.natAbs_mul]
      simpa using h1
    have hdvd_diff : (m : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have hdvd' : (m : ℤ) ∣ (2 * w.re) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
        convert hdvd using 1; ring
      exact hcop2re.dvd_of_dvd_mul_left hdvd'
    have hzm : ((k₁ : ℕ) : ZMod m) = ((k₂ : ℕ) : ZMod m) := by
      have hsub := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k₁ : ℤ) - (k₂ : ℤ)) m).mpr hdvd_diff
      simp only [Int.cast_sub, Int.cast_natCast] at hsub
      exact sub_eq_zero.mp hsub
    exact (ZMod.natCast_eq_natCast_iff' k₁ k₂ m).mp hzm
  by_cases hne : S.Nonempty
  · have hinj : Set.InjOn (fun k : ℕ => k / m) (S : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hq
      have hr := hmod_eq k₁ hk₁ k₂ hk₂
      have h1 := Nat.div_add_mod k₁ m
      have h2 := Nat.div_add_mod k₂ m
      dsimp only at hq
      rw [hq, hr] at h1
      exact h1.symm.trans h2
    have hmaps : ∀ k ∈ S, k / m ∈ Finset.Icc 0 (K / m) := by
      intro k hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hkI.2⟩
    have hcard := Finset.card_le_card_of_injOn (fun k : ℕ => k / m) hmaps hinj
    rw [Nat.card_Icc, Nat.sub_zero] at hcard; exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Counting primary primitive Gaussian integers of norm in `[1, R]`: cardinality `<= 9 * R`
and reciprocal-norm sum `<= 36 * (log (max 1 R) + 2)`. -/
lemma primaryPrimitive_disk_bounds (R : ℕ) :
    let W := ((Finset.Icc (-(Nat.sqrt R : ℤ)) (Nat.sqrt R : ℤ) ×ˢ
               Finset.Icc (-(Nat.sqrt R : ℤ)) (Nat.sqrt R : ℤ)).image
                 (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
               (fun w => 1 ≤ w.norm ∧ w.norm ≤ (R : ℤ) ∧ IsPrimary w ∧ IsPrimitive w)
    W.card ≤ 9 * R ∧
    (∑ w ∈ W, (1 : ℝ) / (w.norm.natAbs : ℝ)) ≤ 36 * (Real.log ((max 1 R : ℕ) : ℝ) + 2) := by
  dsimp only
  set S : ℕ → Finset GaussianInt := fun N =>
    ((Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ×ˢ
      Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).image
        (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
      (fun w => 1 ≤ w.norm ∧ w.norm ≤ (N : ℤ) ∧ IsPrimary w ∧ IsPrimitive w)
  have hcard_all : ∀ N : ℕ, (S N).card ≤ 9 * N := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0
      have hemp : S 0 = ∅ := by
        ext w; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.card_empty]
    · have h1 : (S N).card ≤ (2 * Nat.sqrt N + 1) ^ 2 := by
        calc (S N).card
            ≤ ((Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ×ˢ
                Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).image
                  (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).card := Finset.card_filter_le _ _
          _ ≤ (Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ×ˢ
                Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).card := Finset.card_image_le
          _ = (2 * Nat.sqrt N + 1) ^ 2 := by
              rw [Finset.card_product, Int.card_Icc, sq]
              have hto : ((Nat.sqrt N : ℤ) + 1 - -(Nat.sqrt N : ℤ)).toNat = 2 * Nat.sqrt N + 1 := by omega
              rw [hto]
      have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      have hge1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      nlinarith
  refine ⟨hcard_all R, ?_⟩
  change (∑ w ∈ S R, (1 : ℝ) / (w.norm.natAbs : ℝ)) ≤ 36 * (Real.log ((max 1 R : ℕ) : ℝ) + 2)
  by_cases hR0 : R = 0
  · subst hR0
    have hemp : S 0 = ∅ := by
      ext w; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; norm_num
  · have hR1 : 1 ≤ R := by omega
    have hmaxR : max 1 R = R := max_eq_right hR1
    rw [hmaxR]
    set L := Nat.log 2 R
    have hmaps : ∀ w ∈ S R, Nat.log 2 w.norm.natAbs ∈ Finset.Icc 0 L := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hle : w.norm.natAbs ≤ R := by
        have hnn : 0 ≤ w.norm := by omega
        exact_mod_cast (Int.natAbs_of_nonneg hnn ▸ hw'.2.1)
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell : ∀ j ∈ Finset.Icc 0 L,
        (∑ w ∈ (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j), (1 : ℝ) / (w.norm.natAbs : ℝ)) ≤ 18 := by
      intro j _
      have hsub : (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j) ⊆ S (2 ^ (j + 1)) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwR, hj⟩
        have hw' := (Finset.mem_filter.mp hwR).2
        have hnn : 0 ≤ w.norm := by omega
        have hlt : w.norm.natAbs < 2 ^ (j + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) w.norm.natAbs
          rwa [hj] at this
        have hle_Z : w.norm ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
          rw [← Int.natAbs_of_nonneg hnn]; exact_mod_cast hlt.le
        have hre2 : w.re.natAbs ^ 2 ≤ 2 ^ (j + 1) := by
          have : w.re ^ 2 ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [gnorm_eq] at hle_Z; nlinarith [sq_nonneg w.im]
          rw [← Int.natAbs_sq] at this; exact_mod_cast this
        have him2 : w.im.natAbs ^ 2 ≤ 2 ^ (j + 1) := by
          have : w.im ^ 2 ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [gnorm_eq] at hle_Z; nlinarith [sq_nonneg w.re]
          rw [← Int.natAbs_sq] at this; exact_mod_cast this
        have hre_le : w.re.natAbs ≤ Nat.sqrt (2 ^ (j + 1)) := Nat.le_sqrt.mpr (by simpa [sq] using hre2)
        have him_le : w.im.natAbs ≤ Nat.sqrt (2 ^ (j + 1)) := Nat.le_sqrt.mpr (by simpa [sq] using him2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(w.re, w.im), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩,
          hw'.1, hle_Z, hw'.2.2.1, hw'.2.2.2⟩
      have hterm : ∀ w ∈ (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j),
          (1 : ℝ) / (w.norm.natAbs : ℝ) ≤ (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwR, hj⟩
        have hw' := (Finset.mem_filter.mp hwR).2
        have hne : w.norm.natAbs ≠ 0 := by omega
        have hge : 2 ^ j ≤ w.norm.natAbs := by
          have := Nat.pow_log_le_self 2 hne; rwa [hj] at this
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
      calc ∑ w ∈ (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j), (1 : ℝ) / (w.norm.natAbs : ℝ)
          ≤ ∑ _w ∈ (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (((S R).filter (fun w => Nat.log 2 w.norm.natAbs = j)).card : ℝ) *
              ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((S (2 ^ (j + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ ((9 * 2 ^ (j + 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_all _) (by positivity)
        _ = 18 := by
            push_cast [pow_succ]; have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j]; ring
    calc ∑ j ∈ Finset.Icc 0 L,
          ∑ w ∈ (S R).filter (fun w => Nat.log 2 w.norm.natAbs = j), (1 : ℝ) / (w.norm.natAbs : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 0 L, (18 : ℝ) := Finset.sum_le_sum hshell
      _ = ((L + 1 : ℕ) : ℝ) * 18 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (2 * (Real.log (R : ℝ) + 1) + 1) * 18 := by
          push_cast; linarith [nat_log2_le_two_mul_log hR1]
      _ ≤ 36 * (Real.log (R : ℝ) + 2) := by linarith

/-- Elementary `p`-series tail bound `∑_{d=z₀}^N 1 / d^(29/20) <= 8 / z₀^(9/20)` for `1 <= z₀`. -/
lemma sum_rpow_neg_29_20_tail_le {z₀ N : ℕ} (hz₀ : 1 ≤ z₀) :
    (∑ d ∈ Finset.Icc z₀ N, (d : ℝ) ^ (-(29 : ℝ) / 20)) ≤
      8 / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
  by_cases hle : z₀ ≤ N
  · set L₀ := Nat.log 2 z₀
    set L₁ := Nat.log 2 N
    have hL01 : L₀ ≤ L₁ := Nat.log_mono_right hle
    have hmaps : ∀ d ∈ Finset.Icc z₀ N, Nat.log 2 d ∈ Finset.Icc L₀ L₁ := fun d hd => by
      have hd' := Finset.mem_Icc.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right hd'.1, Nat.log_mono_right hd'.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell : ∀ j ∈ Finset.Icc L₀ L₁,
        (∑ d ∈ (Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j), (d : ℝ) ^ (-(29 : ℝ) / 20)) ≤
        ((2 : ℝ) ^ (-(9 : ℝ) / 20)) ^ j := by
      intro j _
      have hsub : (Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j) ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hj⟩
        have hd1 : 1 ≤ d := le_trans hz₀ (Finset.mem_Icc.mp hdI).1
        exact Finset.mem_Ico.mpr ⟨hj ▸ Nat.pow_log_le_self 2 (by omega),
          hj ▸ Nat.lt_pow_succ_log_self (by norm_num) d⟩
      have hcard : ((Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j)).card ≤ 2 ^ j := by
        calc _ ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_le_card hsub
          _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
          _ = 2 ^ j := by rw [pow_succ]; omega
      have hterm : ∀ d ∈ (Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j),
          (d : ℝ) ^ (-(29 : ℝ) / 20) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-(29 : ℝ) / 20) := by
        intro d hd
        have hd' := Finset.mem_Ico.mp (hsub hd)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hd'.1) (by norm_num)
      calc _ ≤ ∑ _d ∈ (Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j),
                ((2 ^ j : ℕ) : ℝ) ^ (-(29 : ℝ) / 20) := Finset.sum_le_sum hterm
        _ = (((Finset.Icc z₀ N).filter (fun d => Nat.log 2 d = j)).card : ℝ) *
              ((2 ^ j : ℕ) : ℝ) ^ (-(29 : ℝ) / 20) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(29 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = ((2 : ℝ) ^ (-(9 : ℝ) / 20)) ^ j := by
            have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
            have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
            rw [hcast, ← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos, ← Real.rpow_natCast,
              ← Real.rpow_mul h2pos.le]
            congr 1; ring
    set r : ℝ := (2 : ℝ) ^ (-(9 : ℝ) / 20)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_le : r ≤ (3 : ℝ) / 4 := by
      have h1 : (2 : ℝ) ^ ((9 : ℝ) / 20) ≥ (4 : ℝ) / 3 := by
        have h20 : ((4 : ℝ) / 3) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
        have h20' : (((4 : ℝ) / 3) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) ≤
            ((2 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) h20 (by norm_num)
        rw [← Real.rpow_natCast ((4 : ℝ) / 3) 20, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 9, ← Real.rpow_mul (by norm_num)] at h20'
        norm_num at h20'; exact h20'
      dsimp only [r]
      rw [show (-(9 : ℝ) / 20) = -((9 : ℝ) / 20) by ring, Real.rpow_neg (by norm_num),
        inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    have hgeom : (∑ j ∈ Finset.Icc L₀ L₁, r ^ j) ≤ r ^ L₀ / (1 - r) := by
      have h1 : ∀ M : ℕ, L₀ ≤ M → (1 - r) * (∑ j ∈ Finset.Icc L₀ M, r ^ j) = r ^ L₀ - r ^ (M + 1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp; ring
        | succ k hk ih =>
          have hIcc : Finset.Icc L₀ (k + 1) = insert (k + 1) (Finset.Icc L₀ k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
          ring
      have h1mr : 0 < 1 - r := by linarith
      rw [le_div_iff₀ h1mr, mul_comm, h1 L₁ hL01]
      linarith [pow_nonneg hr_pos.le (L₁ + 1)]
    have hrL0 : r ^ L₀ ≤ ((2 : ℝ) / (z₀ : ℝ)) ^ ((9 : ℝ) / 20) := by
      have hz_lt : (z₀ : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ L₀ := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z₀
        rw [pow_succ'] at this; exact_mod_cast this.le
      have h2L0_ge : (z₀ : ℝ) / 2 ≤ (2 : ℝ) ^ L₀ := by linarith
      have h1 : r ^ L₀ = ((2 : ℝ) ^ L₀) ^ (-(9 : ℝ) / 20) := by
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(9 : ℝ) / 20)) L₀, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) L₀, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h1]
      calc ((2 : ℝ) ^ L₀) ^ (-(9 : ℝ) / 20)
          ≤ ((z₀ : ℝ) / 2) ^ (-(9 : ℝ) / 20) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2L0_ge (by norm_num)
        _ = ((2 : ℝ) / (z₀ : ℝ)) ^ ((9 : ℝ) / 20) := by
            rw [show (-(9 : ℝ) / 20) = -((9 : ℝ) / 20) by ring, Real.rpow_neg (by positivity),
              ← Real.inv_rpow (by positivity), inv_div]
    have h2pow : (2 : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 := by
      calc (2 : ℝ) ^ ((9 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc _ ≤ ∑ j ∈ Finset.Icc L₀ L₁, r ^ j := Finset.sum_le_sum hshell
      _ ≤ r ^ L₀ / (1 - r) := hgeom
      _ ≤ ((2 : ℝ) / (z₀ : ℝ)) ^ ((9 : ℝ) / 20) / (1 - r) :=
          div_le_div_of_nonneg_right hrL0 (by linarith)
      _ ≤ ((2 : ℝ) / (z₀ : ℝ)) ^ ((9 : ℝ) / 20) / ((1 : ℝ) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4 * ((2 : ℝ) ^ ((9 : ℝ) / 20) / (z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
          rw [Real.div_rpow (by norm_num) (Nat.cast_nonneg z₀)]; ring
      _ ≤ 4 * (2 / (z₀ : ℝ) ^ ((9 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2pow (by positivity)) (by norm_num)
      _ = 8 / (z₀ : ℝ) ^ ((9 : ℝ) / 20) := by ring
  · have hemp : Finset.Icc z₀ N = ∅ := by
      ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity

end NormCountAndNonCoprime

/-! ## Section 2: Non-Coprime Squarefree Quotient Bound and Full Level `54/100` Type I -/

section NonCoprimeAndLevel54

/-- Uniform count bound for non-coprime box pairs `(k, b)` paired with a divisor `m ∈ [1, R]`
whose complementary divisor `d = ((2k)^2 + b^4) / m` lies in `oddSqfModuli D`. -/
lemma noncoprime_sqf_quotient_count_le {X z₀ R D : ℕ} {Cd : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hR : 1 ≤ R) (hCd_pos : 0 < Cd)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 20)) :
    (∑ kb ∈ (Finset.Icc (1 : ℕ) (boxK X) ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
      (((Finset.Icc (1 : ℕ) R).filter (fun m =>
        m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
        ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card : ℝ)) ≤
      8 * Cd * (36 * (boxK X : ℝ) * (Real.log (R : ℝ) + 2) + 9 * (R : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
  set disk : ℕ → Finset GaussianInt := fun N =>
    ((Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ×ˢ
      Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).image
        (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
      (fun w => 1 ≤ w.norm ∧ w.norm ≤ (N : ℤ) ∧ IsPrimary w ∧ IsPrimitive w)
  have hmem_disk : ∀ (N : ℕ) (w : GaussianInt),
      w ∈ disk N ↔ 1 ≤ w.norm ∧ w.norm ≤ (N : ℤ) ∧ IsPrimary w ∧ IsPrimitive w := by
    intro N w
    simp only [disk, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hre2 : w.re.natAbs ^ 2 ≤ N := by
      have h1 : w.re ^ 2 ≤ (N : ℤ) := by rw [gnorm_eq] at h; nlinarith [sq_nonneg w.im]
      rw [← Int.natAbs_sq] at h1; exact_mod_cast h1
    have him2 : w.im.natAbs ^ 2 ≤ N := by
      have h1 : w.im ^ 2 ≤ (N : ℤ) := by rw [gnorm_eq] at h; nlinarith [sq_nonneg w.re]
      rw [← Int.natAbs_sq] at h1; exact_mod_cast h1
    have hre_le : w.re.natAbs ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hre2)
    have him_le : w.im.natAbs ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using him2)
    refine ⟨(w.re, w.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
  set P₂ := boxP2 X
  set K := boxK X
  set S_lhs : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.Icc (1 : ℕ) K ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).sigma
      (fun kb => (Finset.Icc (1 : ℕ) R).filter (fun m =>
        m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
        ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)) |>.map
      ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
  -- Express LHS as `S_lhs.card`
  have hLHS_card :
      (∑ kb ∈ (Finset.Icc (1 : ℕ) K ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        ((Finset.Icc (1 : ℕ) R).filter (fun m =>
          m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card) = S_lhs.card := by
    dsimp only [S_lhs]; rw [Finset.card_map, Finset.card_sigma]
  -- Define the target finite set of tuples `(d₀, t, b, w₂, k₁)`
  set T_rhs : Finset (ℕ × ℕ × ℕ × GaussianInt × ℕ) :=
    (Finset.Icc z₀ (P₂ ^ 2)).biUnion fun d₀ =>
      d₀.divisors.biUnion fun t =>
        ((Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2)).biUnion fun b =>
          (disk (R / (d₀ * t))).biUnion fun w₂ =>
            ((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
              w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).image
              (fun k₁ => (d₀, t, b, w₂, k₁))
  -- Inject `S_lhs` into `T_rhs`
  have hcard_le : S_lhs.card ≤ T_rhs.card := by
    have hex : ∀ x ∈ S_lhs, ∃ y ∈ T_rhs,
        y.1 * y.2.2.2.2 = x.1.1 ∧ y.2.2.1 = x.1.2 ∧
        y.1 * y.2.1 * y.2.2.2.1.norm.natAbs = x.2 := by
      intro x hx
      dsimp only [S_lhs] at hx
      rcases Finset.mem_map.mp hx with ⟨⟨⟨k, b⟩, m⟩, hsig, hxeq⟩
      change ((k, b), m) = x at hxeq
      subst hxeq
      rcases Finset.mem_sigma.mp hsig with ⟨hkb, hm⟩
      dsimp only at hkb hm
      rcases Finset.mem_filter.mp hkb with ⟨hkbP, hncop⟩
      rcases Finset.mem_product.mp hkbP with ⟨hkI, hbR⟩
      have hkI' := Finset.mem_Icc.mp hkI
      have hb' := mem_boxRoughs_iff.mp hbR
      have hbI' := Finset.mem_Icc.mp hb'.1
      have hhbnd := box_pair_bounds_and_odd hX hz₀ hkI hbR
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmdvd, hdmem⟩
      have hmI' := Finset.mem_Icc.mp hmI
      have hd' := mem_oddSqfModuli_iff3.mp hdmem
      set d₀ := Nat.gcd (2 * k) (b ^ 2)
      have hb_odd : Odd b := hhbnd.2.2
      have hb2_odd : Odd (b ^ 2) := hb_odd.pow
      have hd₀_dvd_2k : d₀ ∣ 2 * k := Nat.gcd_dvd_left _ _
      have hd₀_dvd_b2 : d₀ ∣ b ^ 2 := Nat.gcd_dvd_right _ _
      have hd₀_odd : Odd d₀ := by
        rcases hd₀_dvd_b2 with ⟨r, hr⟩; rw [hr] at hb2_odd; exact (Nat.odd_mul.mp hb2_odd).1
      have hd₀_dvd_k : d₀ ∣ k := (Nat.coprime_two_right.mpr hd₀_odd).dvd_of_dvd_mul_left hd₀_dvd_2k
      have hd₀_ne1 : d₀ ≠ 1 := by
        intro h1
        have hcop2b2 : Nat.Coprime (2 * k) (b ^ 2) := Nat.coprime_iff_gcd_eq_one.mpr h1
        exact hncop (hcop2b2.coprime_dvd_right ⟨b, by ring⟩)
      have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left (b ^ 2) (by omega)
      have hmf_pr : Nat.Prime d₀.minFac := Nat.minFac_prime hd₀_ne1
      have hmf_dvd_b : d₀.minFac ∣ b := hmf_pr.dvd_of_dvd_pow ((Nat.minFac_dvd d₀).trans hd₀_dvd_b2)
      have hd₀_ge_z₀ : z₀ ≤ d₀ := by
        have hmf_ge : z₀ ≤ d₀.minFac := by
          by_contra hlt; exact hb'.2 _ hmf_pr (by omega) hmf_dvd_b
        exact le_trans hmf_ge (Nat.minFac_le hd₀_pos)
      have hd₀_le_P2sq : d₀ ≤ P₂ ^ 2 :=
        (Nat.le_of_dvd (by nlinarith [hbI'.1, (box_params_ge hX).1]) hd₀_dvd_b2).trans
          (Nat.pow_le_pow_left hbI'.2 2)
      set k₁ := k / d₀
      set c₁ := b ^ 2 / d₀
      have hk_eq : d₀ * k₁ = k := Nat.mul_div_cancel' hd₀_dvd_k
      have hb2_eq : d₀ * c₁ = b ^ 2 := Nat.mul_div_cancel' hd₀_dvd_b2
      have hcop1 : Nat.Coprime (2 * k₁) c₁ := by
        have h2k : d₀ * (2 * k₁) = 2 * k := by linarith
        have hgcd := Nat.gcd_mul_left d₀ (2 * k₁) c₁
        rw [h2k, hb2_eq] at hgcd
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hd₀_pos (by linarith))
      have hc₁_odd : Odd c₁ := by
        rw [← hb2_eq] at hb2_odd; exact (Nat.odd_mul.mp hb2_odd).2
      have hn_eq : (2 * k) ^ 2 + b ^ 4 = d₀ ^ 2 * ((2 * k₁) ^ 2 + c₁ ^ 2) := by
        have hb4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
        rw [← hk_eq, hb4, ← hb2_eq]; ring
      set d := ((2 * k) ^ 2 + b ^ 4) / m
      have hdm_eq : d * m = d₀ ^ 2 * ((2 * k₁) ^ 2 + c₁ ^ 2) := by
        rw [← hn_eq]; exact Nat.div_mul_cancel hmdvd
      have hd₀_dvd_m : d₀ ∣ m := dvd_of_sqf_mul_eq_sq_mul hd'.2.2.2 (by omega) (by omega) hdm_eq
      set m₁ := Nat.gcd m (d₀ ^ 2)
      have hd₀_dvd_m1 : d₀ ∣ m₁ := Nat.dvd_gcd hd₀_dvd_m (dvd_pow_self d₀ (by norm_num))
      have hm1_dvd_d02 : m₁ ∣ d₀ ^ 2 := Nat.gcd_dvd_right _ _
      have hm1_dvd_m : m₁ ∣ m := Nat.gcd_dvd_left _ _
      set t := m₁ / d₀
      have hm1_eq : d₀ * t = m₁ := Nat.mul_div_cancel' hd₀_dvd_m1
      have ht_dvd_d0 : t ∣ d₀ := by
        rcases hm1_dvd_d02 with ⟨q, hq⟩
        refine ⟨q, Nat.eq_of_mul_eq_mul_left hd₀_pos ?_⟩
        calc d₀ * d₀ = d₀ ^ 2 := by ring
          _ = m₁ * q := hq
          _ = (d₀ * t) * q := by rw [← hm1_eq]
          _ = d₀ * (t * q) := by ring
      have ht_mem : t ∈ d₀.divisors := Nat.mem_divisors.mpr ⟨ht_dvd_d0, by omega⟩
      set m₂ := m / m₁
      have hm_eq : m₁ * m₂ = m := Nat.mul_div_cancel' hm1_dvd_m
      have hm1_pos : 0 < m₁ := Nat.gcd_pos_of_pos_left (d₀ ^ 2) (by omega)
      have hm2_pos : 1 ≤ m₂ := by
        by_contra h0; push Not at h0; interval_cases m₂; simp at hm_eq; omega
      have hm2_le : m₂ ≤ R / (d₀ * t) := by
        rw [hm1_eq]
        exact (Nat.le_div_iff_mul_le hm1_pos).mpr (by rw [mul_comm, hm_eq]; exact hmI'.2)
      have hcop_m2 : Nat.Coprime m₂ (d₀ ^ 2 / m₁) := by
        have h1 := Nat.coprime_div_gcd_div_gcd hm1_pos (m := m) (n := d₀ ^ 2)
        exact h1
      have hm2_dvd_N : m₂ ∣ (2 * k₁) ^ 2 + c₁ ^ 2 := by
        have hdvd1 : m₂ ∣ (d₀ ^ 2 / m₁) * ((2 * k₁) ^ 2 + c₁ ^ 2) := by
          refine ⟨d, ?_⟩
          have hmul : m₁ * (m₂ * d) = m₁ * ((d₀ ^ 2 / m₁) * ((2 * k₁) ^ 2 + c₁ ^ 2)) := by
            calc m₁ * (m₂ * d) = d * (m₁ * m₂) := by ring
              _ = d * m := by rw [hm_eq]
              _ = d₀ ^ 2 * ((2 * k₁) ^ 2 + c₁ ^ 2) := hdm_eq
              _ = (m₁ * (d₀ ^ 2 / m₁)) * ((2 * k₁) ^ 2 + c₁ ^ 2) := by rw [Nat.mul_div_cancel' hm1_dvd_d02]
              _ = m₁ * ((d₀ ^ 2 / m₁) * ((2 * k₁) ^ 2 + c₁ ^ 2)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hm1_pos hmul.symm
        exact hcop_m2.dvd_of_dvd_mul_left hdvd1
      set α : GaussianInt := ⟨(2 * (k₁ : ℤ)), (c₁ : ℤ)⟩
      have hα_prim : IsPrimitive α := by
        unfold IsPrimitive; dsimp only [α]
        rw [Int.gcd, show (2 * (k₁ : ℤ)).natAbs = 2 * k₁ by exact_mod_cast Int.natAbs_natCast (2 * k₁),
          Int.natAbs_natCast]
        exact hcop1
      have hα_norm : α.norm = (((2 * k₁) ^ 2 + c₁ ^ 2 : ℕ) : ℤ) := by
        rw [gnorm_eq]; dsimp only [α]; push_cast; ring
      have hα_odd : Odd α.norm := by
        rw [hα_norm]
        rcases hc₁_odd with ⟨u, hu⟩
        have hnat : Odd ((2 * k₁) ^ 2 + c₁ ^ 2) := ⟨2 * k₁ ^ 2 + 2 * u ^ 2 + 2 * u, by rw [hu]; ring⟩
        exact_mod_cast hnat
      have hα_nat : α.norm.natAbs = (2 * k₁) ^ 2 + c₁ ^ 2 := by
        rw [hα_norm]; exact Int.natAbs_natCast _
      obtain ⟨w₂, ⟨hw2_pri, hw2_dvd, hw2_norm⟩, _⟩ :=
        exists_unique_primary_dvd_of_dvd_norm hα_prim hα_odd (hα_nat.symm ▸ hm2_dvd_N)
      have hw2_prim : IsPrimitive w₂ := isPrimitive_of_dvd hw2_dvd hα_prim
      have hw2_mem : w₂ ∈ disk (R / (d₀ * t)) :=
        (hmem_disk _ w₂).mpr ⟨by rw [hw2_norm]; exact_mod_cast hm2_pos,
          by rw [hw2_norm]; exact_mod_cast hm2_le, hw2_pri, hw2_prim⟩
      have hk1_mem : k₁ ∈ (Finset.Icc (1 : ℕ) (K / d₀)).filter
          (fun k₁ : ℕ => w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hw2_dvd⟩
        · by_contra h0; push Not at h0; interval_cases k₁; simp at hk_eq; omega
        · exact (Nat.le_div_iff_mul_le hd₀_pos).mpr (by rw [mul_comm, hk_eq]; exact hkI'.2)
      have hb_mem : b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX).1; omega, hbI'.2⟩, hd₀_dvd_b2⟩
      have hy_mem : (d₀, t, b, w₂, k₁) ∈ T_rhs := by
        dsimp only [T_rhs]
        refine Finset.mem_biUnion.mpr ⟨d₀, Finset.mem_Icc.mpr ⟨hd₀_ge_z₀, hd₀_le_P2sq⟩,
          Finset.mem_biUnion.mpr ⟨t, ht_mem,
            Finset.mem_biUnion.mpr ⟨b, hb_mem,
              Finset.mem_biUnion.mpr ⟨w₂, hw2_mem,
                Finset.mem_image.mpr ⟨k₁, hk1_mem, rfl⟩⟩⟩⟩⟩
      refine ⟨(d₀, t, b, w₂, k₁), hy_mem, hk_eq, rfl, ?_⟩
      have hw2_nat : w₂.norm.natAbs = m₂ := by rw [hw2_norm]; exact Int.natAbs_natCast m₂
      rw [hm1_eq, hw2_nat, hm_eq]
    choose f hf_mem hf_k hf_b hf_m using hex
    have hinj : Set.InjOn (fun x => if h : x ∈ S_lhs then f x h else (0, 0, 0, 0, 0)) (S_lhs : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ S_lhs := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ S_lhs := Finset.mem_coe.mp hx₂
      dsimp only at heq
      rw [dite_eq_left hx₁', dite_eq_left hx₂'] at heq
      have hk1 := hf_k x₁ hx₁'; have hk2 := hf_k x₂ hx₂'
      have hb1 := hf_b x₁ hx₁'; have hb2 := hf_b x₂ hx₂'
      have hm1 := hf_m x₁ hx₁'; have hm2 := hf_m x₂ hx₂'
      rw [heq] at hk1 hb1 hm1
      exact Prod.ext (Prod.ext (hk1.symm.trans hk2) (hb1.symm.trans hb2)) (hm1.symm.trans hm2)
    have hmaps : Set.MapsTo (fun x => if h : x ∈ S_lhs then f x h else (0, 0, 0, 0, 0))
        (S_lhs : Set _) (T_rhs : Set _) := fun x hx => by
      have hx' : x ∈ S_lhs := Finset.mem_coe.mp hx
      dsimp only; rw [dite_eq_left hx']; exact Finset.mem_coe.mpr (hf_mem x hx')
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  -- Bound `T_rhs.card` by iterated `Finset.card_biUnion_le`
  have hT_card_R : (T_rhs.card : ℝ) ≤
      8 * Cd * (36 * (K : ℝ) * (Real.log (R : ℝ) + 2) + 9 * (R : ℝ)) *
        (P₂ : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
    have hstep1 : T_rhs.card ≤
        ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
          ∑ t ∈ d₀.divisors,
            ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w₂ ∈ disk (R / (d₀ * t)),
                ((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card := by
      dsimp only [T_rhs]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d₀ _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w₂ _ => Finset.card_image_le)
    have hstep1R : (T_rhs.card : ℝ) ≤
        ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
          ∑ t ∈ d₀.divisors,
            ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w₂ ∈ disk (R / (d₀ * t)),
                (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) := by
      exact_mod_cast hstep1
    have hinner_w : ∀ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2), ∀ t ∈ d₀.divisors, ∀ b : ℕ,
        (∑ w₂ ∈ disk (R / (d₀ * t)),
          (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
            w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ)) ≤
        (36 * (K : ℝ) * (Real.log (R : ℝ) + 2) + 9 * (R : ℝ)) / (d₀ : ℝ) := by
      intro d₀ hd₀ t ht b
      have hd₀_1 : 1 ≤ d₀ := le_trans (by omega : 1 ≤ z₀) (Finset.mem_Icc.mp hd₀).1
      have ht_1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
      have hd₀_posR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_1
      have hpt : ∀ w₂ ∈ disk (R / (d₀ * t)),
          (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
            w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) ≤
          ((K : ℝ) / (d₀ : ℝ)) * ((1 : ℝ) / (w₂.norm.natAbs : ℝ)) + 1 := by
        intro w₂ hw₂
        have hw₂' := (hmem_disk _ w₂).mp hw₂
        have hc := card_Icc_primary_dvd_pair_le (K := K / d₀) (c := b ^ 2 / d₀) hw₂'.2.2.1 hw₂'.2.2.2
        have hcast : (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
            w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) ≤
            (((K / d₀) / w₂.norm.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        have hwn_pos : (0 : ℝ) < (w₂.norm.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < w₂.norm.natAbs)
        have hdiv1 : (((K / d₀) / w₂.norm.natAbs : ℕ) : ℝ) ≤ ((K / d₀ : ℕ) : ℝ) / (w₂.norm.natAbs : ℝ) := by
          rw [le_div_iff₀ hwn_pos]; exact_mod_cast Nat.div_mul_le_self _ _
        have hdiv2 : ((K / d₀ : ℕ) : ℝ) ≤ (K : ℝ) / (d₀ : ℝ) := by
          rw [le_div_iff₀ hd₀_posR]; exact_mod_cast Nat.div_mul_le_self K d₀
        have hdiv3 : ((K / d₀ : ℕ) : ℝ) / (w₂.norm.natAbs : ℝ) ≤
            ((K : ℝ) / (d₀ : ℝ)) * ((1 : ℝ) / (w₂.norm.natAbs : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hdiv2 hwn_pos.le
        linarith
      have hdisk := primaryPrimitive_disk_bounds (R / (d₀ * t))
      dsimp only at hdisk
      have hmax_le : ((max 1 (R / (d₀ * t)) : ℕ) : ℝ) ≤ (R : ℝ) := by
        have h1 : R / (d₀ * t) ≤ R := Nat.div_le_self R _
        exact_mod_cast max_le hR h1
      have hlog_le : Real.log ((max 1 (R / (d₀ * t)) : ℕ) : ℝ) + 2 ≤ Real.log (R : ℝ) + 2 := by
        have h := Real.log_le_log (by positivity) hmax_le; linarith
      have hRdiv : ((R / (d₀ * t) : ℕ) : ℝ) ≤ (R : ℝ) / (d₀ : ℝ) := by
        have h1 : R / (d₀ * t) ≤ R / d₀ := Nat.div_le_div_left (Nat.le_mul_of_pos_right d₀ ht_1) hd₀_1
        have h2 : ((R / d₀ : ℕ) : ℝ) ≤ (R : ℝ) / (d₀ : ℝ) := by
          rw [le_div_iff₀ hd₀_posR]; exact_mod_cast Nat.div_mul_le_self R d₀
        exact (by exact_mod_cast h1 : ((R / (d₀ * t) : ℕ) : ℝ) ≤ _).trans h2
      calc ∑ w₂ ∈ disk (R / (d₀ * t)), _
          ≤ ∑ w₂ ∈ disk (R / (d₀ * t)), (((K : ℝ) / (d₀ : ℝ)) * ((1 : ℝ) / (w₂.norm.natAbs : ℝ)) + 1) :=
            Finset.sum_le_sum hpt
        _ = ((K : ℝ) / (d₀ : ℝ)) * (∑ w₂ ∈ disk (R / (d₀ * t)), (1 : ℝ) / (w₂.norm.natAbs : ℝ)) +
              ((disk (R / (d₀ * t))).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((K : ℝ) / (d₀ : ℝ)) * (36 * (Real.log (R : ℝ) + 2)) + 9 * ((R / (d₀ * t) : ℕ) : ℝ) := by
            have h1 : (∑ w₂ ∈ disk (R / (d₀ * t)), (1 : ℝ) / (w₂.norm.natAbs : ℝ)) ≤
                36 * (Real.log (R : ℝ) + 2) := hdisk.2.trans (by linarith)
            have h2 : ((disk (R / (d₀ * t))).card : ℝ) ≤ 9 * ((R / (d₀ * t) : ℕ) : ℝ) := by
              exact_mod_cast hdisk.1
            have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (K : ℝ) / (d₀ : ℝ) by positivity)
            linarith
        _ ≤ ((K : ℝ) / (d₀ : ℝ)) * (36 * (Real.log (R : ℝ) + 2)) + 9 * ((R : ℝ) / (d₀ : ℝ)) := by
            linarith
        _ = (36 * (K : ℝ) * (Real.log (R : ℝ) + 2) + 9 * (R : ℝ)) / (d₀ : ℝ) := by ring
    set CKR : ℝ := 36 * (K : ℝ) * (Real.log (R : ℝ) + 2) + 9 * (R : ℝ)
    have hCKR_nn : 0 ≤ CKR := by
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
      dsimp only [CKR]; positivity
    have hd0_term : ∀ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
        (∑ t ∈ d₀.divisors,
          ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
            ∑ w₂ ∈ disk (R / (d₀ * t)),
              (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ)) ≤
        (Cd * CKR * (P₂ : ℝ)) * (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by
      intro d₀ hd₀
      have hd₀_1 : 1 ≤ d₀ := le_trans (by omega : 1 ≤ z₀) (Finset.mem_Icc.mp hd₀).1
      have hd₀_posR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_1
      have h1 : (∑ t ∈ d₀.divisors,
            ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w₂ ∈ disk (R / (d₀ * t)),
                (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w₂ ∣ (⟨(2 * (k₁ : ℤ)), ((b ^ 2 / d₀ : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ)) ≤
          (d₀.divisors.card : ℝ) * ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (CKR / (d₀ : ℝ)) := by
        calc _ ≤ ∑ t ∈ d₀.divisors,
                  ∑ _b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2), (CKR / (d₀ : ℝ)) :=
                Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun b _ => hinner_w d₀ hd₀ t ht b
          _ = (d₀.divisors.card : ℝ) *
                (((Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2)).card : ℝ) * (CKR / (d₀ : ℝ)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (d₀.divisors.card : ℝ) * ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (CKR / (d₀ : ℝ)) := by
                have hb := card_Icc_dvd_sq_le (B := P₂) hd₀_1
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (by positivity)
      have h2 := hdiv d₀ hd₀_1
      have hpow_eq : (d₀ : ℝ) ^ ((1 : ℝ) / 20) / (Real.sqrt (d₀ : ℝ) * (d₀ : ℝ)) =
          (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) = (d₀ : ℝ) ^ ((3 : ℝ) / 2) := by
          calc (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ)
              = (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (d₀ : ℝ) ^ (((1 : ℝ) / 2) + 1) := (Real.rpow_add hd₀_posR _ _).symm
            _ = (d₀ : ℝ) ^ ((3 : ℝ) / 2) := by congr 1; norm_num
        rw [h1, ← Real.rpow_sub hd₀_posR]; congr 1; norm_num
      calc _ ≤ (d₀.divisors.card : ℝ) * ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (CKR / (d₀ : ℝ)) := h1
        _ ≤ (Cd * (d₀ : ℝ) ^ ((1 : ℝ) / 20)) * ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (CKR / (d₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        _ = (Cd * CKR * (P₂ : ℝ)) * ((d₀ : ℝ) ^ ((1 : ℝ) / 20) / (Real.sqrt (d₀ : ℝ) * (d₀ : ℝ))) := by ring
        _ = (Cd * CKR * (P₂ : ℝ)) * (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by rw [hpow_eq]
    calc (T_rhs.card : ℝ)
        ≤ ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
            (Cd * CKR * (P₂ : ℝ)) * (d₀ : ℝ) ^ (-(29 : ℝ) / 20) :=
          hstep1R.trans (Finset.sum_le_sum hd0_term)
      _ = (Cd * CKR * (P₂ : ℝ)) * ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2), (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by
          rw [← Finset.mul_sum]
      _ ≤ (Cd * CKR * (P₂ : ℝ)) * (8 / ((z₀ : ℝ) ^ ((9 : ℝ) / 20))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_29_20_tail_le (by omega)) (by positivity)
      _ = 8 * Cd * CKR * (P₂ : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by ring
  have hLHS_R :
      (∑ kb ∈ (Finset.Icc (1 : ℕ) K ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (((Finset.Icc (1 : ℕ) R).filter (fun m =>
          m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card : ℝ)) = (S_lhs.card : ℝ) := by
    rw [← Nat.cast_sum, hLHS_card]
  rw [hLHS_R]
  exact (by exact_mod_cast hcard_le : (S_lhs.card : ℝ) ≤ (T_rhs.card : ℝ)).trans hT_card_R


end NonCoprimeAndLevel54
/-! ## Section 3: Monotonicity of `posOffdiagBoundTerm / M` and Level `25/100` Extension -/

section OffdiagMonotonicity

/-- For `0 < ε`, `posOffdiagBoundTerm ε X z₀ H M k Q₀ / M` is monotone nondecreasing in `M >= 1`. -/
lemma posOffdiagBoundTerm_div_mono {ε : ℝ} (hε : 0 < ε) {X z₀ H M M' k Q₀ : ℕ}
    (hM : 1 ≤ M) (hMM' : M ≤ M') :
    posOffdiagBoundTerm ε X z₀ H M k Q₀ / (M : ℝ) ≤
      posOffdiagBoundTerm ε X z₀ H M' k Q₀ / (M' : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (le_trans hM hMM')
  have hM_le : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMM'
  have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
  have h4M_pos : (0 : ℝ) < ((4 * M : ℕ) : ℝ) := by positivity
  have h2M_le : ((2 * M : ℕ) : ℝ) ≤ ((2 * M' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hMM'
  have h4M_le : ((4 * M : ℕ) : ℝ) ≤ ((4 * M' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 4 hMM'
  have hlog2_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg h1]
  have hlog4_nn : 0 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * M)
    linarith [Real.log_nonneg h1]
  have hlog2_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ Real.log ((2 * M' : ℕ) : ℝ) + 1 := by
    linarith [Real.log_le_log h2M_pos h2M_le]
  have hlog4_le : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ Real.log ((4 * M' : ℕ) : ℝ) + 1 := by
    linarith [Real.log_le_log h4M_pos h4M_le]
  have hlogP2_nn : 0 ≤ Real.log (boxP2 X : ℝ) + 1 := by
    by_cases h0 : boxP2 X = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (by omega : 1 ≤ boxP2 X)
      linarith [Real.log_nonneg h1]
  have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) + 1 := by
    by_cases h0 : Q₀ = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₀)
      linarith [Real.log_nonneg h1]
  have hL2_nn : 0 ≤ offdiagL2Term ε X z₀ M k Q₀ := by
    unfold offdiagL2Term; dsimp only
    have hE2 : 0 ≤ ((boxP2 X : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 :=
      pow_nonneg (by positivity) 4
    have h2 : 0 ≤ (Q₀ : ℝ) * ((boxP2 X : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 :=
      mul_nonneg (Nat.cast_nonneg _) hE2
    have h3 : 0 ≤ (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
      have : 0 ≤ (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := pow_nonneg (by positivity) 4
      positivity
    have h1 : 0 ≤ (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) := by positivity
    have h4 : 0 ≤ (boxP2 X : ℝ) ^ (6 * ε) * ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2) := by positivity
    have h5 : 0 ≤ ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 := by positivity
    have hsum : 0 ≤ (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (boxP2 X : ℝ) ^ ((25 : ℝ) / 8) +
        (Q₀ : ℝ) * ((boxP2 X : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))) ^ 4 +
        (Q₀ : ℝ) * (Real.log (boxP2 X : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
        (boxP2 X : ℝ) ^ (6 * ε) * ((boxP2 X : ℝ) ^ 4 / (Q₀ : ℝ) + ((4 * M : ℕ) : ℝ) * (boxP2 X : ℝ) ^ 2) +
        ((4 * M : ℕ) : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 := by linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog4_nn) hsum
  have hL2_le : offdiagL2Term ε X z₀ M k Q₀ ≤ offdiagL2Term ε X z₀ M' k Q₀ := by
    unfold offdiagL2Term; dsimp only
    gcongr
  unfold posOffdiagBoundTerm offdiagBoundTerm; dsimp only
  set P₂ := boxP2 X
  set W := (P₂ - (boxP1 X - 1)) / H + 1
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hdiv_eq : ∀ (N : ℕ), 1 ≤ N →
      ((N : ℝ) ^ 2 +
        (N : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) +
        ((2 * N : ℕ) : ℝ) ^ (2 * ε) * (N : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) + 1) *
          (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
            Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
              (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
            (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
            (P₂ : ℝ) ^ (3 * ε) * Real.sqrt ((2 * N : ℕ) : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) +
        (N : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 +
        (N : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 2 +
        (H : ℝ) ^ 2 * Real.sqrt (((4 * N : ℕ) : ℝ) ^ ε * (N : ℝ) ^ 2 *
          (Real.log ((2 * N : ℕ) : ℝ) + 1) * offdiagL2Term ε X z₀ N k Q₀) +
        (N : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) / (N : ℝ) =
      (N : ℝ) +
      (P₂ : ℝ) ^ 2 * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) +
      ((2 * N : ℕ) : ℝ) ^ (2 * ε) * (Real.log ((2 * N : ℕ) : ℝ) + 1) *
        (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
          Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
          (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
          (P₂ : ℝ) ^ (3 * ε) * Real.sqrt ((2 * N : ℕ) : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) +
      (H : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 +
      (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 2 +
      (H : ℝ) ^ 2 * Real.sqrt (((4 * N : ℕ) : ℝ) ^ ε * (Real.log ((2 * N : ℕ) : ℝ) + 1) * offdiagL2Term ε X z₀ N k Q₀) +
      (H : ℝ) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsq_pull : Real.sqrt (((4 * N : ℕ) : ℝ) ^ ε * (N : ℝ) ^ 2 *
          (Real.log ((2 * N : ℕ) : ℝ) + 1) * offdiagL2Term ε X z₀ N k Q₀) =
        (N : ℝ) * Real.sqrt (((4 * N : ℕ) : ℝ) ^ ε * (Real.log ((2 * N : ℕ) : ℝ) + 1) *
          offdiagL2Term ε X z₀ N k Q₀) := by
      have hre : ((4 * N : ℕ) : ℝ) ^ ε * (N : ℝ) ^ 2 * (Real.log ((2 * N : ℕ) : ℝ) + 1) * offdiagL2Term ε X z₀ N k Q₀ =
          (N : ℝ) ^ 2 * (((4 * N : ℕ) : ℝ) ^ ε * (Real.log ((2 * N : ℕ) : ℝ) + 1) * offdiagL2Term ε X z₀ N k Q₀) := by ring
      rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
    rw [hsq_pull]
    field_simp [hN_pos.ne']
  rw [hdiv_eq M hM, hdiv_eq M' (le_trans hM hMM')]
  gcongr

/-- Extension of `eventually_posOffdiagBoundTerm_small` to `X^(25/100) <= M <= X^(46/100)`. -/
theorem eventually_posOffdiagBoundTerm_small_25 :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let ε : ℝ := (1 : ℝ) / 1000000
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
      let Q₀ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))
      let k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ))))
      3 ≤ z₀ ∧ z₀ ≤ boxP1 X ∧ 1 ≤ H ∧ 4 * H ≤ boxP2 X - (boxP1 X - 1) ∧ 2 ≤ Q₀ ∧
      ∀ M : ℕ, (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ) → (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) →
        1 ≤ M ∧ Q₀ ≤ 2 * M ∧
        posOffdiagBoundTerm ε X z₀ H M k Q₀ ≤
          (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 := by
  obtain ⟨X₁, hX₁, hoff26⟩ := eventually_posOffdiagBoundTerm_small
  obtain ⟨X₂, hX₂, hgap⟩ := eventually_mul_log_add_one_pow_le_rpow 10 0 (by norm_num : (0 : ℝ) < (20 : ℝ) / 100)
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  dsimp only
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX1
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rcases hoff26 X hX1 with ⟨hz0_3, hz0_P1, hH_1, h4H, hQ0_2, hM26⟩
  refine ⟨hz0_3, hz0_P1, hH_1, h4H, hQ0_2, fun M hM_lo hM_hi => ?_⟩
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; subst h0; simp at hM_lo
    linarith [Real.rpow_pos_of_pos hXpos ((25 : ℝ) / 100)])
  have hQ0_le_2M : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000)) ≤ 2 * M := by
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
      Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 100000) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    have h3 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000)) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast h3
  refine ⟨hM_ge1, hQ0_le_2M, ?_⟩
  set M' := max M (Nat.ceil ((X : ℝ) ^ ((26 : ℝ) / 100)))
  have hMM' : M ≤ M' := le_max_left _ _
  have hM'_lo : (X : ℝ) ^ ((26 : ℝ) / 100) ≤ (M' : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right M _)
  have hM'_hi : (M' : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) := by
    have hceil_le : (Nat.ceil ((X : ℝ) ^ ((26 : ℝ) / 100)) : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) := by
      have h1 : (Nat.ceil ((X : ℝ) ^ ((26 : ℝ) / 100)) : ℝ) < (X : ℝ) ^ ((26 : ℝ) / 100) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h10 : (10 : ℝ) ≤ (X : ℝ) ^ ((20 : ℝ) / 100) := by simpa using hgap X hX2
      have hm : (X : ℝ) ^ ((26 : ℝ) / 100) * (X : ℝ) ^ ((20 : ℝ) / 100) = (X : ℝ) ^ ((46 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have h26 : (1 : ℝ) ≤ (X : ℝ) ^ ((26 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
      nlinarith
    rcases max_choice M (Nat.ceil ((X : ℝ) ^ ((26 : ℝ) / 100))) with h | h
    · dsimp only [M']; rw [h]; exact hM_hi
    · dsimp only [M']; rw [h]; exact hceil_le
  have hbd' := (hM26 M' hM'_lo hM'_hi).2.2
  have hmono := posOffdiagBoundTerm_div_mono (ε := (1 : ℝ) / 1000000) (by norm_num)
    (X := X) (z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30))
    (H := Nat.floor ((Real.log (X : ℝ)) ^ 14))
    (k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ)))))
    (Q₀ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))) hM_ge1 hMM'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (le_trans hM_ge1 hMM')
  have hdiv' : posOffdiagBoundTerm ((1 : ℝ) / 1000000) X
        (Nat.floor ((Real.log (X : ℝ)) ^ 30)) (Nat.floor ((Real.log (X : ℝ)) ^ 14)) M'
        (Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ)))))
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))) / (M' : ℝ) ≤
      (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 := by
    rw [div_le_iff₀ hM'_pos]
    calc _ ≤ (M' : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 := hbd'
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 * (M' : ℝ) := by ring
  have hstep := hmono.trans hdiv'
  rw [div_le_iff₀ hM_pos] at hstep
  linarith [show (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 * (M : ℝ) =
    (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 by ring]

end OffdiagMonotonicity

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
