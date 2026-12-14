import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionExpansionCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamFI

/-!
# Type II Dispersion: Reusable Bilinear Jacobi-Line Engine (PV, QLS, and Seam)

Provides the shared middle-range and large-`d`-flipped bilinear Jacobi-line machinery used by both
`TypeIIDispersionExpansionMidFI` and `TypeIIDispersionExpansionFI`:
1. Exact `d`-factorization `prod_localF2NonJac_sdiff_mul_jacWeight` using `jacWeightBig P₀ d`,
   completely decoupling `∏_{p ≤ P₀} localF2NonJac` from `d`.
2. Projective-line partition `lineRep m z` on primitive Gaussian integers, proving
   `(m : ℤ) ∣ gCross z₁ z₂ ↔ lineRep m z₁ = lineRep m z₂` with zero Cauchy-Schwarz loss in `m`.
3. Zero-loss `S₁` line-counting L² bound `(5 * D + 10 * D₁) * ∑ ‖β‖²` across all `1 ≤ D ≤ D₁`.
4. Unified bilinear Jacobi-line bounds `bilinear_jacobi_line_pv_FI`, `bilinear_jacobi_line_hb_FI`,
   and `bilinear_jacobi_line_seam_FI` (with 2-adic shift into `boxPrimOdd L` for even `z₂.re`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Exact `d`-Factorization via `jacWeightBig` -/

/-- Jacobi Euler weight restricted to primes `p > P₀` dividing `d`. -/
noncomputable def jacWeightBig (P₀ d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors \ oddPrimesLe P₀, (1 - 1 / (p : ℝ))

lemma jacWeightBig_bounds (P₀ d : ℕ) :
    0 ≤ jacWeightBig P₀ d ∧ jacWeightBig P₀ d ≤ 1 := by
  unfold jacWeightBig
  constructor
  · refine Finset.prod_nonneg fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
    have hinv : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hp1
    linarith
  · refine (Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)).trans_eq Finset.prod_const_one
    · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hinv : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hp1
      linarith
    · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith

/-- For every `d ∈ (qClean z₁ z₂).divisors`, the `d`-dependent product
`∏_{p ∈ oddPrimesLe P₀ \ d.primeFactors} localF2NonJac * jacWeight d` factors cleanly as
`(∏_{p ∈ oddPrimesLe P₀} localF2NonJac) * jacWeightBig P₀ d`. -/
lemma prod_localF2NonJac_sdiff_mul_jacWeight {P₀ : ℕ} {z₁ z₂ : GaussianInt} {d : ℕ}
    (hcr : gCross z₁ z₂ ≠ 0) (hd : d ∈ (qClean z₁ z₂).divisors) :
    (∏ p ∈ oddPrimesLe P₀ \ d.primeFactors, localF2NonJac P₀ z₁ z₂ p) * jacWeight d =
      (∏ p ∈ oddPrimesLe P₀, localF2NonJac P₀ z₁ z₂ p) * jacWeightBig P₀ d := by
  set S := oddPrimesLe P₀
  set A := d.primeFactors ∩ S
  set B := d.primeFactors \ S
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_AB : A ∪ B = d.primeFactors := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hp : p ∈ S <;> simp [hp]
  have hA_sub_S : A ⊆ S := Finset.inter_subset_right
  have hS_sdiff : S \ d.primeFactors = S \ A := by
    ext p; simp only [A, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hlocal_A : ∀ p ∈ A, localF2NonJac P₀ z₁ z₂ p = 1 - 1 / (p : ℝ) := by
    intro p hp
    have hpd : p ∈ d.primeFactors := (Finset.mem_inter.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors hpd
    have hp_qc : p ∣ qClean z₁ z₂ := dvd_trans (Nat.dvd_of_mem_primeFactors hpd) (Nat.dvd_of_mem_divisors hd)
    set P_cl := (gCross z₁ z₂).natAbs.primeFactors.filter
      (fun q => Odd q ∧ padicValNat q (gCross z₁ z₂).natAbs = 1 ∧ ¬ (q : ℤ) ∣ z₁.re)
    have hp_Pcl : p ∈ P_cl := by
      have haux : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp only [Finset.prod_empty] at hT; exact absurd hT hpp.not_dvd_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha] at hT
          rcases hpp.dvd_mul.mp hT with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨q, hqs, hqd⟩ := ih h2
            exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
      rcases haux P_cl hp_qc with ⟨q, hq, hpq⟩
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
    have hcond := (Finset.mem_filter.mp hp_Pcl).2.2
    unfold localF2NonJac
    rw [if_pos hcond]
  unfold jacWeight jacWeightBig
  change (∏ p ∈ S \ d.primeFactors, localF2NonJac P₀ z₁ z₂ p) * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) =
    (∏ p ∈ S, localF2NonJac P₀ z₁ z₂ p) * (∏ p ∈ B, (1 - 1 / (p : ℝ)))
  rw [hS_sdiff, ← hunion_AB, Finset.prod_union hdisj_AB, ← mul_assoc]
  congr 1
  rw [← Finset.prod_congr rfl hlocal_A, Finset.prod_sdiff hA_sub_S]

/-- Quantitative proximity of `jacWeightBig P₀ d` to `1`:
`|jacWeightBig P₀ d - 1| ≤ d.primeFactors.card / P₀` for `1 ≤ P₀` and odd `d`. -/
lemma abs_jacWeightBig_sub_one_le {P₀ d : ℕ} (hP₀ : 1 ≤ P₀) (hodd : Odd d) :
    |jacWeightBig P₀ d - 1| ≤ (d.primeFactors.card : ℝ) / (P₀ : ℝ) := by
  have hb := jacWeightBig_bounds P₀ d
  rw [abs_of_nonpos (by linarith [hb.2]), neg_sub]
  set T := d.primeFactors \ oddPrimesLe P₀
  have h1_sub : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ Odd p ∧ P₀ < p) →
      1 - ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ ∑ p ∈ s, (1 / (p : ℝ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_s := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime ∧ Odd p ∧ P₀ < p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hih := ih hs'
      have hprod_nn : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp => by
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs' p hp).1.one_le
        have h2 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
        linarith
      have hprod_le1 : ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun p hp => by
          have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs' p hp).1.one_le
          have h2 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
          linarith) (fun p hp => by
          have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith)).trans_eq Finset.prod_const_one
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_nn : 0 ≤ 1 / (a : ℝ) := by positivity
      nlinarith
  have hT_spec : ∀ p ∈ T, p.Prime ∧ Odd p ∧ P₀ < p := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpf, hnot⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hp_odd : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hpf)
    have hgt : P₀ < p := by
      by_contra hle; push Not at hle
      exact hnot (mem_oddPrimesLe_iff.mpr ⟨hpp, hp_odd, hle⟩)
    exact ⟨hpp, hp_odd, hgt⟩
  have hsum_le : ∑ p ∈ T, (1 / (p : ℝ)) ≤ (T.card : ℝ) / (P₀ : ℝ) := by
    have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP₀
    calc ∑ p ∈ T, (1 / (p : ℝ))
        ≤ ∑ _p ∈ T, (1 / (P₀ : ℝ)) := Finset.sum_le_sum fun p hp => by
          have hgt : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT_spec p hp).2.2.le
          exact one_div_le_one_div_of_le hP0_pos hgt
      _ = (T.card : ℝ) * (1 / (P₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (T.card : ℝ) / (P₀ : ℝ) := by ring
  have hcard_le : (T.card : ℝ) ≤ (d.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  calc 1 - jacWeightBig P₀ d ≤ ∑ p ∈ T, (1 / (p : ℝ)) := h1_sub T hT_spec
    _ ≤ (T.card : ℝ) / (P₀ : ℝ) := hsum_le
    _ ≤ (d.primeFactors.card : ℝ) / (P₀ : ℝ) :=
        div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)

/-! ### Section 2: Projective Line Partition (`lineRep`) -/

/-- The projective line through `(z.re, z.im)` in `(ZMod m)^2`, represented as a `Finset` of
all primitive vectors collinear with `(z.re, z.im)` modulo `m`. -/
noncomputable def lineRep (m : ℕ) [NeZero m] (z : GaussianInt) : Finset (ZMod m × ZMod m) :=
  (Finset.univ : Finset (ZMod m × ZMod m)).filter (fun v =>
    (z.re : ZMod m) * v.2 - (z.im : ZMod m) * v.1 = 0 ∧
    ∃ a b : ZMod m, a * v.1 + b * v.2 = 1)

/-- Bezout representation in `ZMod m` for any primitive Gaussian integer `z`. -/
lemma exists_bezout_zmod {m : ℕ} {z : GaussianInt} (hz : IsPrimitive z) :
    ∃ a b : ZMod m, a * (z.re : ZMod m) + b * (z.im : ZMod m) = 1 := by
  have hg : IsCoprime z.re z.im := Int.isCoprime_iff_gcd_eq_one.mpr hz
  rcases hg with ⟨a, b, hab⟩
  refine ⟨(a : ZMod m), (b : ZMod m), ?_⟩
  have hcast := congrArg (fun k : ℤ => (k : ZMod m)) hab
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using hcast

/-- For primitive `z₁, z₂`, divisibility `(m : ℤ) ∣ gCross z₁ z₂` holds if and only if
`z₁` and `z₂` lie on the exact same projective line `lineRep m`. -/
lemma dvd_gCross_iff_lineRep_eq {m : ℕ} [NeZero m] {z₁ z₂ : GaussianInt}
    (h₁ : IsPrimitive z₁) (h₂ : IsPrimitive z₂) :
    (m : ℤ) ∣ gCross z₁ z₂ ↔ lineRep m z₁ = lineRep m z₂ := by
  have hbez₁ := exists_bezout_zmod (m := m) h₁
  have hbez₂ := exists_bezout_zmod (m := m) h₂
  have hdvd_iff : (m : ℤ) ∣ gCross z₁ z₂ ↔
      (z₁.re : ZMod m) * (z₂.im : ZMod m) - (z₁.im : ZMod m) * (z₂.re : ZMod m) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold gCross; push_cast; rfl
  rw [hdvd_iff]
  constructor
  · intro hcross
    rcases hbez₁ with ⟨a₁, b₁, hab₁⟩
    rcases hbez₂ with ⟨a₂, b₂, hab₂⟩
    ext v
    simp only [lineRep, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv₁, hv_prim⟩
      refine ⟨?_, hv_prim⟩
      have hid : (a₁ * (z₁.re : ZMod m) + b₁ * (z₁.im : ZMod m)) *
            ((z₂.re : ZMod m) * v.2 - (z₂.im : ZMod m) * v.1) =
          (a₁ * (z₂.re : ZMod m) + b₁ * (z₂.im : ZMod m)) *
            ((z₁.re : ZMod m) * v.2 - (z₁.im : ZMod m) * v.1) -
          ((z₁.re : ZMod m) * (z₂.im : ZMod m) - (z₁.im : ZMod m) * (z₂.re : ZMod m)) *
            (a₁ * v.1 + b₁ * v.2) := by ring
      rw [hab₁, one_mul, hv₁, hcross, mul_zero, zero_mul, sub_self] at hid
      exact hid
    · rintro ⟨hv₂, hv_prim⟩
      refine ⟨?_, hv_prim⟩
      have hid : (a₂ * (z₂.re : ZMod m) + b₂ * (z₂.im : ZMod m)) *
            ((z₁.re : ZMod m) * v.2 - (z₁.im : ZMod m) * v.1) =
          (a₂ * (z₁.re : ZMod m) + b₂ * (z₁.im : ZMod m)) *
            ((z₂.re : ZMod m) * v.2 - (z₂.im : ZMod m) * v.1) +
          ((z₁.re : ZMod m) * (z₂.im : ZMod m) - (z₁.im : ZMod m) * (z₂.re : ZMod m)) *
            (a₂ * v.1 + b₂ * v.2) := by ring
      rw [hab₂, one_mul, hv₂, hcross, mul_zero, zero_mul, add_zero] at hid
      exact hid
  · intro heq
    have hmem₂ : ((z₂.re : ZMod m), (z₂.im : ZMod m)) ∈ lineRep m z₂ := by
      simp only [lineRep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by ring, hbez₂⟩
    rw [← heq] at hmem₂
    exact (Finset.mem_filter.mp hmem₂).2.1

/-- Trivial cardinality bound `(S.image (lineRep m)).card ≤ m ^ 2`. -/
lemma card_image_lineRep_le {m : ℕ} [NeZero m] (S : Finset GaussianInt) :
    (S.image (lineRep m)).card ≤ m ^ 2 := by
  let f : ZMod m × ZMod m → Finset (ZMod m × ZMod m) := fun u =>
    (Finset.univ : Finset (ZMod m × ZMod m)).filter (fun v =>
      u.1 * v.2 - u.2 * v.1 = 0 ∧ ∃ a b : ZMod m, a * v.1 + b * v.2 = 1)
  have hsub : S.image (lineRep m) ⊆ (Finset.univ : Finset (ZMod m × ZMod m)).image f := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨z, _, rfl⟩
    exact Finset.mem_image.mpr ⟨((z.re : ZMod m), (z.im : ZMod m)), Finset.mem_univ _, rfl⟩
  calc (S.image (lineRep m)).card
      ≤ ((Finset.univ : Finset (ZMod m × ZMod m)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod m × ZMod m)).card := Finset.card_image_le
    _ = m ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-! ### Section 3: Exact Jacobi-Line Identity and Zero-Loss `S₁` Bound -/

/-- Exact identity expressing `1_{d ∣ gCross z₁ z₂} * (z₁.re * z₂.re / d)` as a sum over slopes
`t ∈ Finset.range d` of separated products `1_{d ∣ z₁.im - t * z₁.re} (z₁.re / d) * 1_{d ∣ z₂.im - t * z₂.re} (z₂.re / d)`. -/
lemma jacobi_dvd_gCross_eq_sum_range {d : ℕ} (hd : 1 ≤ d) (z₁ z₂ : GaussianInt) :
    (if (d : ℤ) ∣ gCross z₁ z₂ then (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0) =
      ∑ t ∈ Finset.range d,
        (if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then (jacobiSym z₁.re d : ℂ) else 0) *
        (if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then (jacobiSym z₂.re d : ℂ) else 0) := by
  haveI : NeZero d := ⟨by omega⟩
  rw [jacobiSym.mul_left]
  by_cases hj1 : jacobiSym z₁.re d = 0
  · simp [hj1]
  · by_cases hj2 : jacobiSym z₂.re d = 0
    · simp [hj2]
    · have hcop1 : Nat.Coprime z₁.re.natAbs d := by
        by_contra hnc
        apply hj1
        exact jacobiSym.eq_zero_iff_not_coprime.mpr (by
          rw [Int.gcd_def, Int.natAbs_natCast]; exact hnc)
      have hu1 : IsUnit (z₁.re : ZMod d) := by
        have hcopZ : IsCoprime z₁.re (d : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
          rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop1)
        rcases hcopZ with ⟨a, b, hab⟩
        refine isUnit_iff_exists_inv.mpr ⟨(a : ZMod d), ?_⟩
        have hcast := congrArg (fun k : ℤ => (k : ZMod d)) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at hcast
        simpa [mul_comm] using hcast
      rcases hu1 with ⟨u, hu⟩
      set t₀ : ℕ := ((z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val
      have ht₀_lt : t₀ < d := ZMod.val_lt _
      have ht₀_eq : (t₀ : ZMod d) = (z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) := ZMod.natCast_zmod_val _
      have hdvd1_iff : ∀ t ∈ Finset.range d,
          (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) ↔ t = t₀ := by
        intro t ht
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hu]
        constructor
        · intro hsub
          have h1 : (t : ZMod d) * (u : ZMod d) = (z₁.im : ZMod d) := (sub_eq_zero.mp hsub).symm
          have h2 : (t : ZMod d) = (t₀ : ZMod d) := by
            rw [ht₀_eq, ← h1, mul_assoc, Units.mul_inv, mul_one]
          have hlt : t < d := Finset.mem_range.mp ht
          rw [← ZMod.val_natCast_of_lt hlt, ← ZMod.val_natCast_of_lt ht₀_lt, h2]
        · rintro rfl
          rw [ht₀_eq, mul_assoc, Units.inv_mul, mul_one, sub_self]
      rw [Finset.sum_eq_single t₀]
      · rw [if_pos ((hdvd1_iff t₀ (Finset.mem_range.mpr ht₀_lt)).mpr rfl)]
        have hdvd2_iff : (d : ℤ) ∣ (z₂.im - (t₀ : ℤ) * z₂.re) ↔ (d : ℤ) ∣ gCross z₁ z₂ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          unfold gCross
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          rw [← hu, ht₀_eq]
          constructor
          · intro h2
            have h3 : (u : ZMod d) * ((z₂.im : ZMod d) - (z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) * (z₂.re : ZMod d)) = 0 := by
              rw [h2, mul_zero]
            have h4 : (u : ZMod d) * ((z₂.im : ZMod d) - (z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) * (z₂.re : ZMod d)) =
                (u : ZMod d) * (z₂.im : ZMod d) - (z₁.im : ZMod d) * (z₂.re : ZMod d) := by
              have hmul : (u : ZMod d) * ((z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) * (z₂.re : ZMod d)) =
                  (z₁.im : ZMod d) * (z₂.re : ZMod d) := by
                calc (u : ZMod d) * ((z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) * (z₂.re : ZMod d))
                    = ((u : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) * ((z₁.im : ZMod d) * (z₂.re : ZMod d)) := by ring
                  _ = 1 * ((z₁.im : ZMod d) * (z₂.re : ZMod d)) := by rw [Units.mul_inv]
                  _ = (z₁.im : ZMod d) * (z₂.re : ZMod d) := one_mul _
              rw [mul_sub, hmul]
            rwa [h4] at h3
          · intro hcross
            have h3 : (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (z₂.im : ZMod d) - (z₁.im : ZMod d) * (z₂.re : ZMod d)) = 0 := by
              rw [hcross, mul_zero]
            have h4 : (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (z₂.im : ZMod d) - (z₁.im : ZMod d) * (z₂.re : ZMod d)) =
                (z₂.im : ZMod d) - (z₁.im : ZMod d) * (u⁻¹ : (ZMod d)ˣ) * (z₂.re : ZMod d) := by
              rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul]; ring
            rwa [h4] at h3
        simp only [hdvd2_iff]
        split_ifs <;> simp
      · intro t ht hne
        rw [if_neg (by rwa [hdvd1_iff t ht]), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr ht₀_lt) hnot

/-- For primitive `z₁ ∈ gBoxAll D₀ D₁` (`D₁ ≤ 2 * D₀`) and ANY `m : ℤ`, at most `5` elements
`z₂ ∈ gBoxAll D₀ D₁` satisfy `gCross z₁ z₂ = m`. -/
lemma card_gBoxAll_gCross_eq_le {D₀ D₁ : ℕ} (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁₂ : D₁ ≤ 2 * D₀)
    {z₁ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (m : ℤ) :
    ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = m)).card ≤ 5 := by
  set S := (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = m)
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; omega
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hz₁_spec := mem_gBoxAll_iff.mp hz₁
  have hz₀_spec := mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz₀).1
  have hz₀_eq : gCross z₁ z₀ = m := (Finset.mem_filter.mp hz₀).2
  have hprim₁ : IsPrimitive z₁ := hz₁_spec.1
  have hnorm₁ : (D₀ : ℤ) ≤ z₁.norm := hz₁_spec.2.2.1
  have hnorm₁_pos : 0 < z₁.norm := lt_of_lt_of_le (by exact_mod_cast hD₀) hnorm₁
  let mapJ : ℤ → GaussianInt := fun j => ⟨z₀.re + j * z₁.re, z₀.im + j * z₁.im⟩
  have hsub : S ⊆ (Finset.Icc (-2 : ℤ) 2).image mapJ := by
    intro z₂ hz₂
    have hz₂_spec := mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz₂).1
    have hz₂_eq : gCross z₁ z₂ = m := (Finset.mem_filter.mp hz₂).2
    have hdiff_zero : z₁.re * (z₂.im - z₀.im) = z₁.im * (z₂.re - z₀.re) := by
      have hsub_eq : gCross z₁ z₂ - gCross z₁ z₀ = 0 := by rw [hz₂_eq, hz₀_eq, sub_self]
      unfold gCross at hsub_eq; linarith
    have hex_j : ∃ j : ℤ, z₂.re - z₀.re = j * z₁.re ∧ z₂.im - z₀.im = j * z₁.im := by
      by_cases hre0 : z₁.re = 0
      · have him1 : z₁.im.natAbs = 1 := by
          have hp1 : Int.gcd z₁.re z₁.im = 1 := hprim₁
          rw [hre0, Int.gcd_zero_left] at hp1; exact hp1
        have him_sq : z₁.im * z₁.im = 1 := by
          rcases Int.natAbs_eq_iff.mp him1 with h | h <;> rw [h] <;> norm_num
        have hre_diff : z₂.re - z₀.re = 0 := by
          rw [hre0, zero_mul] at hdiff_zero
          have him_ne : z₁.im ≠ 0 := by intro h0; rw [h0] at him1; simp at him1
          exact (mul_eq_zero.mp hdiff_zero.symm).resolve_left him_ne
        refine ⟨(z₂.im - z₀.im) * z₁.im, ?_, ?_⟩
        · rw [hre0, mul_zero]; exact hre_diff
        · rw [mul_assoc, him_sq, mul_one]
      · have hcop : IsCoprime z₁.re z₁.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim₁
        have hdvd_re : z₁.re ∣ (z₂.re - z₀.re) :=
          hcop.dvd_of_dvd_mul_left ⟨z₂.im - z₀.im, hdiff_zero.symm⟩
        rcases hdvd_re with ⟨j, hj_re⟩
        have hj_im : z₂.im - z₀.im = j * z₁.im := by
          have h1 : z₁.re * (z₂.im - z₀.im) = z₁.re * (j * z₁.im) := by
            rw [hdiff_zero, hj_re]; ring
          exact mul_left_cancel₀ hre0 h1
        exact ⟨j, by linarith, hj_im⟩
    rcases hex_j with ⟨j, hj_re, hj_im⟩
    have hj_sq_le : j ^ 2 * z₁.norm ≤ 8 * z₁.norm := by
      have h1 : j ^ 2 * z₁.norm = (z₂.re - z₀.re) ^ 2 + (z₂.im - z₀.im) ^ 2 := by
        rw [hj_re, hj_im, gnorm_eq]; ring
      have h2 : (z₂.re - z₀.re) ^ 2 + (z₂.im - z₀.im) ^ 2 ≤ 2 * (z₂.norm + z₀.norm) := by
        rw [gnorm_eq, gnorm_eq]
        nlinarith [sq_nonneg (z₂.re + z₀.re), sq_nonneg (z₂.im + z₀.im)]
      have h3 : z₂.norm ≤ (D₁ : ℤ) := hz₂_spec.2.2.2
      have h4 : z₀.norm ≤ (D₁ : ℤ) := hz₀_spec.2.2.2
      have h5 : (D₁ : ℤ) ≤ 2 * (D₀ : ℤ) := by exact_mod_cast hD₁₂
      nlinarith
    have hj_sq : j ^ 2 ≤ 8 := by nlinarith
    have hj_mem : j ∈ Finset.Icc (-2 : ℤ) 2 := by
      rw [Finset.mem_Icc]
      constructor <;> nlinarith
    rw [Finset.mem_image]
    refine ⟨j, hj_mem, ?_⟩
    dsimp only [mapJ]
    ext <;> dsimp only <;> linarith
  calc S.card ≤ ((Finset.Icc (-2 : ℤ) 2).image mapJ).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-2 : ℤ) 2).card := Finset.card_image_le
    _ = 5 := by decide

/-- **Zero-Loss `S₁` Line-Counting L² Bound**:
across the entire range `1 ≤ D` and `D₀ ≤ D₁ ≤ 2 * D₀`,
`∑_{d ∈ S_d} ∑_{t < d} ‖∑_{z₁ ∈ gBoxAll D₀ D₁, d ∣ z₁.im - t z₁.re} β z₁ * w_d d * (z₁.re / d)‖^2 ≤ (5 * D + 10 * D₁) * ∑ ‖β z₁‖^2`. -/
theorem S1_jacobi_line_l2_le {D T_τ D₀ D₁ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀)
    (hD₀₁ : D₀ ≤ D₁) (hD₁₂ : D₁ ≤ 2 * D₀)
    {S_d : Finset ℕ} (hSd : S_d ⊆ oddSqfDyadicDiv D T_τ)
    (w_d : ℕ → ℂ) (hw : ∀ d ∈ S_d, ‖w_d d‖ ≤ 1) (β : GaussianInt → ℂ) :
    (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        ‖∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ^ 2) ≤
      (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
  have hSd_Icc : ∀ d ∈ S_d, D ≤ d ∧ d ≤ 2 * D - 1 ∧ Odd d := fun d hd => by
    have hmem := hSd hd
    simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hmem
    exact ⟨hmem.2.1, hmem.1.1.2, hmem.1.2.1⟩
  have hSd_card : S_d.card ≤ D := by
    have hsub : S_d ⊆ Finset.Icc D (2 * D - 1) := fun d hd =>
      Finset.mem_Icc.mpr ⟨(hSd_Icc d hd).1, (hSd_Icc d hd).2.1⟩
    calc S_d.card ≤ (Finset.Icc D (2 * D - 1)).card := Finset.card_le_card hsub
      _ = 2 * D - 1 + 1 - D := Nat.card_Icc D (2 * D - 1)
      _ = D := by omega
  -- For each `d ∈ S_d`, bound `∑_{t < d} ‖∑_{z₁} ...‖^2 ≤ ∑_{z₁, z₂} 1_{d ∣ gCross z₁ z₂} ‖β z₁‖ ‖β z₂‖`!
  have hper_d : ∀ d ∈ S_d,
      (∑ t ∈ Finset.range d,
        ‖∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ^ 2) ≤
      ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ * ‖β z₂‖ else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := le_trans hD (hSd_Icc d hd).1
    have hwd1 : ‖w_d d‖ ≤ 1 := hw d hd
    -- Step A: For each `t`, bound `‖∑_{z₁} ...‖^2 ≤ (∑_{z₁ : d ∣ z₁.im - t z₁.re ∧ jac ≠ 0} ‖β z₁‖)^2`
    -- Wait: expanding `(∑ a_z)^2 = ∑_{z₁, z₂} a_{z₁} a_{z₂}` and summing over `t`:
    -- for fixed `z₁`, AT MOST ONE `t < d` satisfies `d ∣ z₁.im - t z₁.re ∧ jacobiSym z₁.re d ≠ 0`!
    let ind : ℕ → GaussianInt → ℝ := fun t z =>
      if (d : ℤ) ∣ (z.im - (t : ℤ) * z.re) ∧ jacobiSym z.re d ≠ 0 then 1 else 0
    have ht_le : ∀ t ∈ Finset.range d,
        ‖∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ^ 2 ≤
        ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          (ind t z₁ * ind t z₂) * (‖β z₁‖ * ‖β z₂‖) := by
      intro t _
      have h1 : ‖∑ z₁ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ≤
          ∑ z₁ ∈ gBoxAll D₀ D₁, ind t z₁ * ‖β z₁‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z₁ _ => ?_)
        dsimp only [ind]
        by_cases h1 : (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re)
        · by_cases h2 : jacobiSym z₁.re d ≠ 0
          · rw [if_pos h1, if_pos ⟨h1, h2⟩, one_mul, norm_mul, norm_mul]
            have hj : ‖(jacobiSym z₁.re d : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              rcases jacobiSym.trichotomy z₁.re d with h | h | h <;> rw [h] <;> norm_num
            calc ‖β z₁‖ * ‖w_d d‖ * ‖(jacobiSym z₁.re d : ℂ)‖
                ≤ ‖β z₁‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hwd1 (norm_nonneg _)) hj (norm_nonneg _) (by positivity)
              _ = ‖β z₁‖ := by ring
          · push Not at h2
            rw [if_pos h1, if_neg (fun h => h.2 h2), h2]; simp
        · rw [if_neg h1, if_neg (fun h => h1 h.1)]; simp
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine hsq.trans_eq ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => by ring
    calc ∑ t ∈ Finset.range d, _
        ≤ ∑ t ∈ Finset.range d, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            (ind t z₁ * ind t z₂) * (‖β z₁‖ * ‖β z₂‖) := Finset.sum_le_sum ht_le
      _ = ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            (∑ t ∈ Finset.range d, ind t z₁ * ind t z₂) * (‖β z₁‖ * ‖β z₂‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₂ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ * ‖β z₂‖ else 0 := by
          refine Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ => ?_
          -- Prove `∑ t ∈ range d, ind t z₁ * ind t z₂ ≤ if d ∣ gCross z₁ z₂ then 1 else 0`!
          have hind_le : (∑ t ∈ Finset.range d, ind t z₁ * ind t z₂) ≤
              if (d : ℤ) ∣ gCross z₁ z₂ then 1 else 0 := by
            by_cases hcr : (d : ℤ) ∣ gCross z₁ z₂
            · rw [if_pos hcr]
              by_cases hj1 : jacobiSym z₁.re d = 0
              · have h0 : ∀ t, ind t z₁ = 0 := fun t => by dsimp only [ind]; simp [hj1]
                simp [h0]
              · haveI : NeZero d := ⟨by omega⟩
                have hcop1 : Nat.Coprime z₁.re.natAbs d := by
                  by_contra hnc; apply hj1
                  exact jacobiSym.eq_zero_iff_not_coprime.mpr (by rw [Int.gcd_def, Int.natAbs_natCast]; exact hnc)
                have huniq : ∀ t₁ ∈ Finset.range d, ∀ t₂ ∈ Finset.range d,
                    ind t₁ z₁ ≠ 0 → ind t₂ z₁ ≠ 0 → t₁ = t₂ := by
                  intro t₁ ht₁ t₂ ht₂ h1 h2
                  have hd1 : (d : ℤ) ∣ (z₁.im - (t₁ : ℤ) * z₁.re) := by
                    dsimp only [ind] at h1; by_contra hn; exact h1 (if_neg fun h => hn h.1)
                  have hd2 : (d : ℤ) ∣ (z₁.im - (t₂ : ℤ) * z₁.re) := by
                    dsimp only [ind] at h2; by_contra hn; exact h2 (if_neg fun h => hn h.1)
                  have hsub : (d : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) * z₁.re := by
                    have hid : ((t₂ : ℤ) - (t₁ : ℤ)) * z₁.re = (z₁.im - (t₁ : ℤ) * z₁.re) - (z₁.im - (t₂ : ℤ) * z₁.re) := by ring
                    rw [hid]; exact dvd_sub hd1 hd2
                  have hd_diff : (d : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ) := by
                    have hcopZ : IsCoprime (d : ℤ) z₁.re := by
                      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]; exact hcop1.symm.gcd_eq_one
                    exact hcopZ.dvd_of_dvd_mul_right hsub
                  rcases hd_diff with ⟨q, hq⟩
                  have hlt1 : t₁ < d := Finset.mem_range.mp ht₁
                  have hlt2 : t₂ < d := Finset.mem_range.mp ht₂
                  have hq0 : q = 0 := by nlinarith
                  rw [hq0, mul_zero] at hq
                  omega
                by_cases hex : ∃ t₀ ∈ Finset.range d, ind t₀ z₁ ≠ 0
                · rcases hex with ⟨t₀, ht₀, hne₀⟩
                  rw [Finset.sum_eq_single t₀]
                  · dsimp only [ind]; split_ifs <;> norm_num
                  · intro t ht hne
                    have h0 : ind t z₁ = 0 := by by_contra h; exact hne (huniq t ht t₀ ht₀ h hne₀)
                    rw [h0, zero_mul]
                  · intro hnot; exact absurd ht₀ hnot
                · push Not at hex
                  have h0 : ∑ t ∈ Finset.range d, ind t z₁ * ind t z₂ = 0 :=
                    Finset.sum_eq_zero fun t ht => by rw [hex t ht, zero_mul]
                  linarith
            · rw [if_neg hcr]
              have h0 : ∑ t ∈ Finset.range d, ind t z₁ * ind t z₂ = 0 := by
                refine Finset.sum_eq_zero fun t _ => ?_
                dsimp only [ind]
                split_ifs with h1 h2
                · exfalso; apply hcr
                  have hid : gCross z₁ z₂ = z₁.re * (z₂.im - (t : ℤ) * z₂.re) - z₂.re * (z₁.im - (t : ℤ) * z₁.re) := by
                    unfold gCross; ring
                  rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right h2.1 _) (dvd_mul_of_dvd_right h1.1 _)
                · ring
                · ring
                · ring
              linarith
          split_ifs at hind_le ⊢
          · calc _ ≤ 1 * (‖β z₁‖ * ‖β z₂‖) := mul_le_mul_of_nonneg_right hind_le (by positivity)
              _ = ‖β z₁‖ * ‖β z₂‖ := one_mul _
          · calc _ ≤ 0 * (‖β z₁‖ * ‖β z₂‖) := mul_le_mul_of_nonneg_right hind_le (by positivity)
              _ = 0 := zero_mul _
  -- Step B: AM-GM `‖β z₁‖ * ‖β z₂‖ ≤ (‖β z₁‖^2 + ‖β z₂‖^2) / 2` and symmetry in `(z₁, z₂)`!
  have hamgm :
      (∑ d ∈ S_d, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ * ‖β z₂‖ else 0) ≤
      ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 *
        (∑ d ∈ S_d, (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ)) := by
    have h1 : ∀ d ∈ S_d,
        (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁, if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ * ‖β z₂‖ else 0) ≤
        ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ gCross z₁ z₂ then (‖β z₁‖ ^ 2 + ‖β z₂‖ ^ 2) / 2 else 0 := fun d _ =>
      Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ => by
        split_ifs
        · nlinarith [sq_nonneg (‖β z₁‖ - ‖β z₂‖)]
        · exact le_rfl
    have h2 : ∀ d ∈ S_d,
        (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ gCross z₁ z₂ then (‖β z₁‖ ^ 2 + ‖β z₂‖ ^ 2) / 2 else 0) =
        ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 *
          (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) := by
      intro d _
      have hsplit : ∀ z₁ z₂,
          (if (d : ℤ) ∣ gCross z₁ z₂ then (‖β z₁‖ ^ 2 + ‖β z₂‖ ^ 2) / 2 else 0) =
          (if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ ^ 2 / 2 else 0) +
          (if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₂‖ ^ 2 / 2 else 0) := fun z₁ z₂ => by split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsymm :
          (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁, if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₂‖ ^ 2 / 2 else 0) =
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁, if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ ^ 2 / 2 else 0 := by
        rw [Finset.sum_comm (s := gBoxAll D₀ D₁) (t := gBoxAll D₀ D₁)]
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        have hanti : (d : ℤ) ∣ gCross z₂ z₁ ↔ (d : ℤ) ∣ gCross z₁ z₂ := by
          have : gCross z₂ z₁ = -gCross z₁ z₂ := by unfold gCross; ring
          rw [this, dvd_neg]
        simp [hanti]
      rw [hsymm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ z₂,
          (if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ ^ 2 / 2 else 0) +
          (if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ ^ 2 / 2 else 0) =
          if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ ^ 2 else 0 := fun z₂ => by split_ifs <;> ring
      simp_rw [hcomb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ d ∈ S_d, _ ≤ ∑ d ∈ S_d, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 *
            (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) :=
          Finset.sum_le_sum fun d hd => (h1 d hd).trans_eq (h2 d hd)
      _ = ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ d ∈ S_d, ‖β z₁‖ ^ 2 *
            (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) := Finset.sum_comm
      _ = ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 *
            ∑ d ∈ S_d, (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) := by
          refine Finset.sum_congr rfl fun z₁ _ => (Finset.mul_sum _ _ _).symm
  -- Step C: For each `z₁ ∈ gBoxAll D₀ D₁`, bound `∑ d ∈ S_d, #{z₂ : d ∣ gCross z₁ z₂} ≤ 5 * D + 10 * D₁`!
  have hcount : ∀ z₁ ∈ gBoxAll D₀ D₁,
      ∑ d ∈ S_d, (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) ≤
        5 * (D : ℝ) + 10 * (D₁ : ℝ) := by
    intro z₁ hz₁
    have hper_d_cnt : ∀ d ∈ S_d,
        (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) ≤
          5 + 10 * ((D₁ / D : ℕ) : ℝ) := by
      intro d hd
      have hd_geD : D ≤ d := (hSd_Icc d hd).1
      have hd_pos : 0 < d := by omega
      set K : ℕ := D₁ / D
      set Mset : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun j => j * (d : ℤ))
      have hsub : (gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂) ⊆
          Mset.biUnion (fun m => (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = m)) := by
        intro z₂ hz₂
        rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, hdvd⟩
        rcases hdvd with ⟨j, hj⟩
        have hcr_le : |gCross z₁ z₂| ≤ (D₁ : ℤ) := by
          have hsq : gCross z₁ z₂ ^ 2 ≤ z₁.norm * z₂.norm := by
            unfold gCross; rw [gnorm_eq, gnorm_eq]
            nlinarith [sq_nonneg (z₁.re * z₂.re + z₁.im * z₂.im)]
          have hn1 : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
          have hn2 : z₂.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₂B).2.2.2
          have hnn1 : 0 ≤ z₁.norm := gnorm_nonneg z₁
          have hsq2 : gCross z₁ z₂ ^ 2 ≤ (D₁ : ℤ) ^ 2 := by nlinarith
          rw [abs_le]; constructor <;> nlinarith
        have hj_abs : j.natAbs ≤ K := by
          have hmul : j.natAbs * d ≤ D₁ := by
            have h1 : (j.natAbs * d : ℕ) = (gCross z₁ z₂).natAbs := by
              rw [hj, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
            have h2 : (gCross z₁ z₂).natAbs ≤ D₁ := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hcr_le)
            omega
          have hmulD : j.natAbs * D ≤ D₁ := le_trans (Nat.mul_le_mul_left _ hd_geD) hmul
          exact (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr hmulD
        have hj_mem : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          rw [Finset.mem_Icc]; omega
        refine Finset.mem_biUnion.mpr ⟨j * (d : ℤ), Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩,
          Finset.mem_filter.mpr ⟨hz₂B, by linarith⟩⟩
      have hcardN : ((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card ≤ (2 * K + 1) * 5 := by
        calc _ ≤ ∑ m ∈ Mset, ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = m)).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Mset, 5 := Finset.sum_le_sum fun m _ => card_gBoxAll_gCross_eq_le hD₀ hD₀₁ hD₁₂ hz₁ m
          _ = Mset.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card * 5 := Nat.mul_le_mul_right 5 Finset.card_image_le
          _ = (2 * K + 1) * 5 := by rw [Int.card_Icc]; omega
      have hcardR : (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ) ≤
          ((2 * K + 1) * 5 : ℕ) := by exact_mod_cast hcardN
      push_cast at hcardR; linarith
    have hD_mul_div : (D : ℝ) * ((D₁ / D : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
      exact_mod_cast Nat.mul_div_le D₁ D
    calc ∑ d ∈ S_d, (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ)
        ≤ ∑ _d ∈ S_d, (5 + 10 * ((D₁ / D : ℕ) : ℝ)) := Finset.sum_le_sum hper_d_cnt
      _ = (S_d.card : ℝ) * (5 + 10 * ((D₁ / D : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (5 + 10 * ((D₁ / D : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSd_card) (by positivity)
      _ = 5 * (D : ℝ) + 10 * ((D : ℝ) * ((D₁ / D : ℕ) : ℝ)) := by ring
      _ ≤ 5 * (D : ℝ) + 10 * (D₁ : ℝ) := by linarith
  calc ∑ d ∈ S_d, _
      ≤ ∑ d ∈ S_d, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ gCross z₁ z₂ then ‖β z₁‖ * ‖β z₂‖ else 0 := Finset.sum_le_sum hper_d
    _ ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 *
          (∑ d ∈ S_d, (((gBoxAll D₀ D₁).filter (fun z₂ => (d : ℤ) ∣ gCross z₁ z₂)).card : ℝ)) := hamgm
    _ ≤ ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 * (5 * (D : ℝ) + 10 * (D₁ : ℝ)) :=
        Finset.sum_le_sum fun z₁ hz₁ => mul_le_mul_of_nonneg_left (hcount z₁ hz₁) (sq_nonneg _)
    _ = (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]

/-! ### Section 4: Bilinear Jacobi-Line Cauchy-Schwarz Engine (PV, QLS, Seam) -/

/-- Master projective-line Cauchy-Schwarz wrapper: given any L² bound `B_S2` for the `z₂`-side
Jacobi line operator on `gBoxAll D₀ D₁`, bounds the bilinear form with arbitrary congruence
`(m : ℤ) ∣ gCross z₁ z₂` with ZERO loss in `m`. -/
theorem bilinear_jacobi_line_cs_general {m D T_τ D₀ D₁ : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁₂ : D₁ ≤ 2 * D₀)
    {S_d : Finset ℕ} (hSd : S_d ⊆ oddSqfDyadicDiv D T_τ)
    (w_d : ℕ → ℂ) (hw : ∀ d ∈ S_d, ‖w_d d‖ ≤ 1)
    {B_S2 : ℝ} (hB_nn : 0 ≤ B_S2)
    (hS2 : ∀ γ : GaussianInt → ℂ,
      (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
      B_S2 * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ z₂‖ ^ 2)
    (β α : GaussianInt → ℂ) :
    ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m : ℤ) ∣ gCross z₁ z₂ then
          β z₁ * α z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
        else 0‖ ≤
      Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt B_S2 *
        Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
        Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2) := by
  haveI : NeZero m := ⟨by omega⟩
  set Lines := (gBoxAll D₀ D₁).image (lineRep m)
  let β_L : Finset (ZMod m × ZMod m) → GaussianInt → ℂ := fun L z => if lineRep m z = L then β z else 0
  let α_L : Finset (ZMod m × ZMod m) → GaussianInt → ℂ := fun L z => if lineRep m z = L then α z else 0
  -- Step 1: Partition the double sum by projective line `L ∈ Lines` and expand `d ∣ gCross` into `t < d`!
  have hrew :
      (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m : ℤ) ∣ gCross z₁ z₂ then
          β z₁ * α z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
        else 0) =
      ∑ L ∈ Lines, ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        (∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
        (∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0) := by
    have hinner : ∀ L ∈ Lines,
        (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          (∑ z₁ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
          (∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0)) =
        ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          β_L L z₁ * α_L L z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0 := by
      intro L _
      have hexp_d : ∀ d ∈ S_d,
          (∑ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0)) =
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            β_L L z₁ * α_L L z₂ * (if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0) := by
        intro d hd
        have hd1 : 1 ≤ d := by
          have hmem := hSd hd; unfold oddSqfDyadicDiv at hmem
          have := (Finset.mem_filter.mp hmem).2.1; omega
        have hstep : ∀ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
            ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              β_L L z₁ * α_L L z₂ * w_d d *
                ((if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then (jacobiSym z₁.re d : ℂ) else 0) *
                 (if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then (jacobiSym z₂.re d : ℂ) else 0)) := by
          intro t _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [← Finset.mul_sum, ← jacobi_dvd_gCross_eq_sum_range hd1 z₁ z₂]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hexp_d, Finset.sum_comm (s := S_d) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm (s := S_d) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₂ _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm (s := Lines) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    rw [Finset.sum_comm (s := Lines) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
    have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
    simp only [dvd_gCross_iff_lineRep_eq hp₁ hp₂]
    have hL1 : lineRep m z₁ ∈ Lines := Finset.mem_image.mpr ⟨z₁, hz₁, rfl⟩
    rw [Finset.sum_eq_single (lineRep m z₁)]
    · dsimp only [β_L, α_L]
      rw [if_pos rfl]
      by_cases heq : lineRep m z₁ = lineRep m z₂
      · rw [if_pos heq, if_pos heq.symm]
      · rw [if_neg heq, if_neg (Ne.symm heq), mul_zero, zero_mul]
    · intro L _ hne
      dsimp only [β_L]; rw [if_neg (Ne.symm hne), zero_mul, zero_mul]
    · intro hnot; exact absurd hL1 hnot
  rw [hrew]
  -- Step 2: Cauchy-Schwarz over `(L, d, t)` (first inner over `(d, t)` then outer over `L`)!
  let A_L : Finset (ZMod m × ZMod m) → ℝ := fun L =>
    ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₁ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ^ 2
  let B_L : Finset (ZMod m × ZMod m) → ℝ := fun L =>
    ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₂ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2
  have hcs_L : ∀ L ∈ Lines,
      ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        (∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
        (∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0)‖ ≤
      Real.sqrt (A_L L) * Real.sqrt (B_L L) := by
    intro L _
    set Pairs := S_d.sigma (fun d => Finset.range d)
    have htri : ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          (∑ z₁ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
          (∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0)‖ ≤
        ∑ x ∈ Pairs,
          ‖∑ z₁ ∈ gBoxAll D₀ D₁,
            if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L L z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖ *
          ‖∑ z₂ ∈ gBoxAll D₀ D₁,
            if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖ := by
      have heq_s : ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L L z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
          ∑ x ∈ Pairs,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L L z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0) := by
        dsimp only [Pairs]; rw [Finset.sum_sigma]
      rw [heq_s]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
    refine htri.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Pairs
      (fun x => ‖∑ z₁ ∈ gBoxAll D₀ D₁,
        if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L L z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖)
      (fun x => ‖∑ z₂ ∈ gBoxAll D₀ D₁,
        if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖)
    have hAeq : ∑ x ∈ Pairs, ‖∑ z₁ ∈ gBoxAll D₀ D₁,
          if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L L z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖ ^ 2 = A_L L := by
      dsimp only [Pairs, A_L]; rw [Finset.sum_sigma]
    have hBeq : ∑ x ∈ Pairs, ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L L z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖ ^ 2 = B_L L := by
      dsimp only [Pairs, B_L]; rw [Finset.sum_sigma]
    rw [hAeq, hBeq] at hcs
    have hnnA : 0 ≤ A_L L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnnB : 0 ≤ B_L L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnnA]
    exact Real.le_sqrt_of_sq_le hcs
  have houter : (∑ L ∈ Lines, Real.sqrt (A_L L) * Real.sqrt (B_L L)) ≤
      Real.sqrt (∑ L ∈ Lines, A_L L) * Real.sqrt (∑ L ∈ Lines, B_L L) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Lines (fun L => Real.sqrt (A_L L)) (fun L => Real.sqrt (B_L L))
    have hsqA : ∀ L ∈ Lines, Real.sqrt (A_L L) ^ 2 = A_L L := fun L _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsqB : ∀ L ∈ Lines, Real.sqrt (B_L L) ^ 2 = B_L L := fun L _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_congr rfl hsqA, Finset.sum_congr rfl hsqB] at hcs
    have hnn1 : 0 ≤ ∑ L ∈ Lines, A_L L := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hcs
  -- Step 3: Bound `∑_L A_L` and `∑_L B_L` using disjointness of projective-line fibers!
  have hsum_β : ∑ L ∈ Lines, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L L z₁‖ ^ 2 = ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    rw [Finset.sum_eq_single (lineRep m z₁)]
    · dsimp only [β_L]; rw [if_pos rfl]
    · intro L _ hne; dsimp only [β_L]; rw [if_neg (Ne.symm hne)]; simp
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨z₁, hz₁, rfl⟩) hnot
  have hsum_α : ∑ L ∈ Lines, ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α_L L z₂‖ ^ 2 = ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
    rw [Finset.sum_eq_single (lineRep m z₂)]
    · dsimp only [α_L]; rw [if_pos rfl]
    · intro L _ hne; dsimp only [α_L]; rw [if_neg (Ne.symm hne)]; simp
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨z₂, hz₂, rfl⟩) hnot
  have hA_tot : ∑ L ∈ Lines, A_L L ≤ (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
    calc ∑ L ∈ Lines, A_L L
        ≤ ∑ L ∈ Lines, ((5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L L z₁‖ ^ 2) :=
          Finset.sum_le_sum fun L _ => S1_jacobi_line_l2_le hD hD₀ hD₀₁ hD₁₂ hSd w_d hw (β_L L)
      _ = (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ L ∈ Lines, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L L z₁‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by rw [hsum_β]
  have hB_tot : ∑ L ∈ Lines, B_L L ≤ B_S2 * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2 := by
    calc ∑ L ∈ Lines, B_L L
        ≤ ∑ L ∈ Lines, (B_S2 * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α_L L z₂‖ ^ 2) :=
          Finset.sum_le_sum fun L _ => hS2 (α_L L)
      _ = B_S2 * ∑ L ∈ Lines, ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α_L L z₂‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = B_S2 * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2 := by rw [hsum_α]
  have hsq1 : Real.sqrt (∑ L ∈ Lines, A_L L) ≤
      Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hA_tot
  have hsq2 : Real.sqrt (∑ L ∈ Lines, B_L L) ≤
      Real.sqrt B_S2 * Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2) := by
    rw [← Real.sqrt_mul hB_nn]
    exact Real.sqrt_le_sqrt hB_tot
  calc ‖∑ L ∈ Lines, _‖
      ≤ ∑ L ∈ Lines, ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d, _‖ := norm_sum_le _ _
    _ ≤ ∑ L ∈ Lines, Real.sqrt (A_L L) * Real.sqrt (B_L L) := Finset.sum_le_sum hcs_L
    _ ≤ Real.sqrt (∑ L ∈ Lines, A_L L) * Real.sqrt (∑ L ∈ Lines, B_L L) := houter
    _ ≤ (Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2)) *
        (Real.sqrt B_S2 * Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2)) :=
        mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt B_S2 *
        Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
        Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2) := by ring

/-- Helper embedding `gBoxAll D₀ D₁` into `Finset.Icc (-L) L ×ˢ Finset.Icc (-L) L` when `D₁ ≤ L ^ 2`. -/
lemma S2_gBoxAll_le_Icc {L D T_τ D₀ D₁ : ℕ} (hD₁L : D₁ ≤ L ^ 2)
    {S_d : Finset ℕ} (hSd : S_d ⊆ oddSqfDyadicDiv D T_τ)
    {B_tot : ℝ}
    (hBox : ∀ α : ℤ × ℤ → ℂ,
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2)
    (γ : GaussianInt → ℂ) :
    (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₂ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
    B_tot * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ z₂‖ ^ 2 := by
  set Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let α : ℤ × ℤ → ℂ := fun ab => if ⟨ab.1, ab.2⟩ ∈ gBoxAll D₀ D₁ then γ ⟨ab.1, ab.2⟩ else 0
  have himg_sub : (gBoxAll D₀ D₁).image (fun z => (z.re, z.im)) ⊆ Box := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨z, hz, rfl⟩
    have hhi : z.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz).2.2.2
    have hL2 : (D₁ : ℤ) ≤ (L : ℤ) ^ 2 := by exact_mod_cast hD₁L
    have hre2 : z.re ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.im]
    have him2 : z.im ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.re]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hinj : Set.InjOn (fun z : GaussianInt => (z.re, z.im)) (gBoxAll D₀ D₁ : Set GaussianInt) := by
    intro a _ b _ heq
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
    ext <;> assumption
  have hsum_eq : ∀ (d t : ℕ),
      (∑ z₂ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
      ∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0 := by
    intro d t
    rw [← Finset.sum_subset himg_sub (fun ab _ hnot => by
      have hnm : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ gBoxAll D₀ D₁ := fun hm =>
        hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, hm, rfl⟩)
      dsimp only [α]; rw [if_neg hnm]; simp)]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    dsimp only [α]; rw [if_pos hz]
  have hnorm_eq : ∑ ab ∈ Box, ‖α ab‖ ^ 2 = ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ z₂‖ ^ 2 := by
    rw [← Finset.sum_subset himg_sub (fun ab _ hnot => by
      have hnm : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ gBoxAll D₀ D₁ := fun hm =>
        hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, hm, rfl⟩)
      dsimp only [α]; rw [if_neg hnm]; simp)]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    dsimp only [α]; rw [if_pos hz]
  have hsub_sum :
      (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
      ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
    calc _ = ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
              ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by rw [hsum_eq d t]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSd fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hsub_sum.trans ((hBox α).trans_eq (by rw [hnorm_eq]))

/-- **Bilinear Jacobi-Line PV Bound** (`D_pv ≤ D ≤ L^(1/4)`). -/
theorem bilinear_jacobi_line_pv_FI {m L D T_τ D₀_pv D₀ D₁ : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hD₀_pv : 1 ≤ D₀_pv) (hD₀_le : D₀_pv ≤ 2 * D)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁₂ : D₁ ≤ 2 * D₀) (hD₁L : D₁ ≤ L ^ 2)
    {S_d : Finset ℕ} (hSd : S_d ⊆ oddSqfDyadicDiv D T_τ)
    (w_d : ℕ → ℂ) (hw : ∀ d ∈ S_d, ‖w_d d‖ ≤ 1)
    (β α : GaussianInt → ℂ) :
    let L_f := 2 * L + 2
    let M_pv : ℝ := (D₀_pv : ℝ) * (2 * (L : ℝ) + 1) +
      16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀_pv : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀_pv : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_pv
    ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m : ℤ) ∣ gCross z₁ z₂ then
          β z₁ * α z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
        else 0‖ ≤
      Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt B_tot *
        Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
        Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2) := by
  dsimp only
  have hlog_nn : 0 ≤ Real.log ((2 * (D : ℝ)) ^ 2) := by
    apply Real.log_nonneg
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    nlinarith
  have hB_nn : 0 ≤
      8 * (T_τ : ℝ) * ((2 / (D₀_pv : ℝ)) * (((2 * L + 2 : ℕ) : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * (((2 * L + 2 : ℕ) : ℝ) + 12 * (D : ℝ))) +
      4 * (((2 * L + 2 : ℕ) : ℝ) + (D₀_pv : ℝ) ^ 6 / (4 * ((2 * L + 2 : ℕ) : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) *
        ((D₀_pv : ℝ) * (2 * (L : ℝ) + 1) +
          16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)) := by
    positivity
  exact bilinear_jacobi_line_cs_general hm hD hD₀ hD₀₁ hD₁₂ hSd w_d hw hB_nn
    (fun γ => S2_gBoxAll_le_Icc hD₁L hSd (fun f => primal_jacobi_line_l2_pv_FI hD hD₀_pv hD₀_le f) γ) β α

/-- **Bilinear Jacobi-Line Heath-Brown QLS Bound** (`L^(1/4) ≤ D ≤ L^(99/100)`). -/
theorem bilinear_jacobi_line_hb_FI {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {m L D T_τ D₀_q D₀ D₁ : ℕ},
      1 ≤ m → 1 ≤ L → 1 ≤ D → 1 ≤ D₀_q → D₀_q ≤ 2 * D →
      1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      ∀ {S_d : Finset ℕ}, S_d ⊆ oddSqfDyadicDiv D T_τ →
      ∀ (w_d : ℕ → ℂ), (∀ d ∈ S_d, ‖w_d d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ),
        let L_f := 2 * L + 2
        let K : ℝ := ((L : ℝ) * (2 * (D : ℝ))) ^ ε
        let M_qls : ℝ := (D₀_q : ℝ) +
          4 * C * K * (4 * (D₀_q : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ : ℝ) * ((2 / (D₀_q : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
          4 * ((L_f : ℝ) + (D₀_q : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_qls
        ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m : ℤ) ∣ gCross z₁ z₂ then
              β z₁ * α z₂ * ∑ d ∈ S_d,
                if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
            else 0‖ ≤
          Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt B_tot *
            Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
            Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2) := by
  obtain ⟨C, hC, hHB⟩ := primal_jacobi_line_l2_heath_brown_FI hε
  refine ⟨C, hC, fun {m L D T_τ D₀_q D₀ D₁} hm hL hD hD₀_q hD₀_le hD₀ hD₀₁ hD₁₂ hD₁L S_d hSd w_d hw β α => ?_⟩
  dsimp only
  have hB_nn : 0 ≤
      8 * (T_τ : ℝ) * ((2 / (D₀_q : ℝ)) * (((2 * L + 2 : ℕ) : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * (((2 * L + 2 : ℕ) : ℝ) + 12 * (D : ℝ))) +
      4 * (((2 * L + 2 : ℕ) : ℝ) + (D₀_q : ℝ) ^ 6 / (4 * ((2 * L + 2 : ℕ) : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) *
        ((D₀_q : ℝ) + 4 * C * ((L : ℝ) * (2 * (D : ℝ))) ^ ε *
          (4 * (D₀_q : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))) := by
    positivity
  exact bilinear_jacobi_line_cs_general hm hD hD₀ hD₀₁ hD₁₂ hSd w_d hw hB_nn
    (fun γ => S2_gBoxAll_le_Icc hD₁L hSd (fun f => hHB hL hD hD₀_q hD₀_le f) γ) β α

/-- 2-adic shift bound for a single `s : ℕ`: embeds `{z ∈ gBoxAll D₀ D₁ : 2^s ∥ z.re}` into
`boxPrimOdd L` via `z ↦ (z.re / 2^s, z.im)`, permuting `t ↦ (t * 2^s) % d` on `Finset.range d`. -/
lemma S2_gBoxAll_exact_two_pow_le {L D T_τ D₀ D₁ s : ℕ}
    (hD : 1 ≤ D) (hD₁L : D₁ ≤ L ^ 2)
    {S_d : Finset ℕ} (hSd : S_d ⊆ oddSqfDyadicDiv D T_τ)
    {B_seam : ℝ}
    (hSeam : ∀ f : ℤ × ℤ → ℂ, (∀ z, ‖f z‖ ≤ 1) →
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L,
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤ B_seam)
    {M_α : ℝ} (hM : 0 < M_α) (γ : GaussianInt → ℂ) (hγ : ∀ z, ‖γ z‖ ≤ M_α) :
    (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z => z.re ≠ 0 ∧ padicValNat 2 z.re.natAbs = s),
        if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
    M_α ^ 2 * B_seam := by
  set A_s := (gBoxAll D₀ D₁).filter (fun z => z.re ≠ 0 ∧ padicValNat 2 z.re.natAbs = s)
  let shift : GaussianInt → ℤ × ℤ := fun z => (z.re / ((2 ^ s : ℕ) : ℤ), z.im)
  have h2s_dvd : ∀ z ∈ A_s, ((2 ^ s : ℕ) : ℤ) ∣ z.re := fun z hz => by
    rcases Finset.mem_filter.mp hz with ⟨_, hne, hval⟩
    have h1 : 2 ^ s ∣ z.re.natAbs := by
      have hfac : z.re.natAbs.factorization 2 = s := by
        rw [Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]; exact hval
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hne)).mpr hfac.ge
    exact Int.natCast_dvd.mpr h1
  have hre_eq : ∀ z ∈ A_s, z.re = ((2 ^ s : ℕ) : ℤ) * (shift z).1 := fun z hz =>
    (Int.mul_ediv_cancel' (h2s_dvd z hz)).symm
  have himg_sub : A_s.image shift ⊆ boxPrimOdd L := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨z, hz, rfl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzB, hne, hval⟩
    rcases mem_gBoxAll_iff.mp hzB with ⟨hprim, _, _, hhi⟩
    have hL2 : (D₁ : ℤ) ≤ (L : ℤ) ^ 2 := by exact_mod_cast hD₁L
    have hre2 : z.re ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.im]
    have him2 : z.im ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.re]
    have ha_abs : (shift z).1.natAbs ≤ z.re.natAbs := by
      have h1 := hre_eq z hz
      have h2 : z.re.natAbs = 2 ^ s * (shift z).1.natAbs := by
        have := congrArg Int.natAbs h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have h2pos : 0 < 2 ^ s := by positivity
      rw [h2]; exact Nat.le_mul_of_pos_left _ h2pos
    have ha_leL : -(L : ℤ) ≤ (shift z).1 ∧ (shift z).1 ≤ (L : ℤ) := by
      have hre_abs_Z : |z.re| ≤ (L : ℤ) := by rw [abs_le]; constructor <;> nlinarith
      have hreL : z.re.natAbs ≤ L := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hre_abs_Z)
      have haL : ((shift z).1.natAbs : ℤ) ≤ (L : ℤ) := by exact_mod_cast (ha_abs.trans hreL)
      rw [Int.natCast_natAbs] at haL; exact abs_le.mp haL
    have hgcd1 : Int.gcd (shift z).1 (shift z).2 = 1 := by
      have hdvd : (shift z).1 ∣ z.re := ⟨((2 ^ s : ℕ) : ℤ), by rw [mul_comm]; exact hre_eq z hz⟩
      have h1 : Int.gcd (shift z).1 z.im ∣ Int.gcd z.re z.im :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Int.natAbs_dvd_natAbs.mpr hdvd)) (Nat.gcd_dvd_right _ _)
      rw [hprim] at h1; exact Nat.dvd_one.mp h1
    have hodd_a : Odd (shift z).1.natAbs := by
      have h1 : z.re.natAbs = 2 ^ s * (shift z).1.natAbs := by
        have := congrArg Int.natAbs (hre_eq z hz)
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hnot2 : ¬ 2 ∣ (shift z).1.natAbs := by
        intro h2
        have h2s1 : 2 ^ (s + 1) ∣ z.re.natAbs := by
          rw [pow_succ, h1]; exact Nat.mul_dvd_mul_left (2 ^ s) h2
        have hge : s + 1 ≤ padicValNat 2 z.re.natAbs := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hne)).mp h2s1
        omega
      rw [Nat.odd_iff]; omega
    unfold boxPrimOdd
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha_leL,
      Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩, hgcd1, hodd_a⟩
  have hinj : Set.InjOn shift (A_s : Set GaussianInt) := by
    intro a ha b hb heq
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
    have hre : a.re = b.re := by rw [hre_eq a ha, hre_eq b hb]; dsimp only [shift]; rw [h1]
    ext <;> assumption
  let f : ℤ × ℤ → ℂ := fun ab =>
    if h : ∃ z ∈ A_s, shift z = ab then γ (Classical.choose h) / (M_α : ℂ) else 0
  have hf_le1 : ∀ ab, ‖f ab‖ ≤ 1 := fun ab => by
    dsimp only [f]
    split_ifs with h
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
      exact hγ _
    · simp
  have hf_at : ∀ z ∈ A_s, f (shift z) = γ z / (M_α : ℂ) := fun z hz => by
    dsimp only [f]
    have hex : ∃ z' ∈ A_s, shift z' = shift z := ⟨z, hz, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [hinj hspec.1 hz hspec.2]
  -- For each `d ∈ S_d`, `t ↦ (t * 2^s) % d` is a bijection on `Finset.range d`!
  have hper_d : ∀ d ∈ S_d,
      (∑ t ∈ Finset.range d,
        ‖∑ z₂ ∈ A_s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) =
      M_α ^ 2 * ∑ t' ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t' : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
    intro d hd
    have hmem := hSd hd
    simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hmem
    have hd_geD : D ≤ d := hmem.2.1
    have hd_odd : Odd d := hmem.1.2.1
    have hd_pos : 0 < d := by omega
    have hcop2 : Nat.Coprime (2 ^ s) d :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hd_odd with ⟨k, rfl⟩; omega)).pow_left s
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => (t * 2 ^ s) % d) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ < d := Finset.mem_range.mp ht₁
      have h2 : t₂ < d := Finset.mem_range.mp ht₂
      have hmodeq : t₁ * 2 ^ s ≡ t₂ * 2 ^ s [MOD d] := heq
      have hcancel : t₁ ≡ t₂ [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop2.symm hmodeq
      have h1m : t₁ % d = t₁ := Nat.mod_eq_of_lt h1
      have h2m : t₂ % d = t₂ := Nat.mod_eq_of_lt h2
      change t₁ % d = t₂ % d at hcancel
      omega
    · intro t' ht'
      haveI : NeZero d := ⟨hd_pos.ne'⟩
      have hu : IsUnit ((2 ^ s : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (2 ^ s) d).mpr hcop2
      rcases hu with ⟨u, hu⟩
      set t := ((t' : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val
      refine ⟨t, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hzmod : ((t * 2 ^ s : ℕ) : ZMod d) = (t' : ZMod d) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
      have hlt' : t' < d := Finset.mem_range.mp ht'
      have hval := congrArg ZMod.val hzmod
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt'] at hval
    · intro t _
      set t' := (t * 2 ^ s) % d
      have ht'_dvd : (d : ℤ) ∣ ((t : ℤ) * ((2 ^ s : ℕ) : ℤ) - (t' : ℤ)) := by
        have hdiv : d * ((t * 2 ^ s) / d) + t' = t * 2 ^ s := Nat.div_add_mod (t * 2 ^ s) d
        refine ⟨((t * 2 ^ s) / d : ℕ), ?_⟩
        have hZ : (d : ℤ) * (((t * 2 ^ s) / d : ℕ) : ℤ) + (t' : ℤ) = (t : ℤ) * ((2 ^ s : ℕ) : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hj2s_norm : ‖((jacobiSym (2 : ℤ) d ^ s : ℤ) : ℂ)‖ = 1 := by
        rw [Complex.norm_intCast, Int.cast_pow, abs_pow]
        have hcop2Z : Nat.Coprime (2 : ℤ).natAbs d :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hd_odd with ⟨k, rfl⟩; omega)
        have hsq : jacobiSym (2 : ℤ) d ^ 2 = 1 := jacobiSym.sq_one (by rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop2Z)
        have ha : |(jacobiSym (2 : ℤ) d : ℝ)| = 1 := by
          rcases jacobiSym.trichotomy (2 : ℤ) d with h | h | h
          · rw [h] at hsq; norm_num at hsq
          · rw [h]; norm_num
          · rw [h]; norm_num
        rw [ha, one_pow]
      have hsum_rel :
          (∑ z₂ ∈ A_s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
          (M_α : ℂ) * ((jacobiSym (2 : ℤ) d ^ s : ℤ) : ℂ) *
            ∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t' : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0 := by
        rw [← Finset.sum_subset himg_sub (fun ab _ hnot => by
          have hnex : ¬ ∃ z ∈ A_s, shift z = ab := fun ⟨z, hz, heq⟩ => hnot (Finset.mem_image.mpr ⟨z, hz, heq⟩)
          dsimp only [f]; rw [dif_neg hnex]; simp)]
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
        have hdvd_iff : (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) ↔ (d : ℤ) ∣ ((shift z₂).2 - (t' : ℤ) * (shift z₂).1) := by
          have hdiff : (z₂.im - (t : ℤ) * z₂.re) - ((shift z₂).2 - (t' : ℤ) * (shift z₂).1) =
              -(((t : ℤ) * ((2 ^ s : ℕ) : ℤ) - (t' : ℤ)) * (shift z₂).1) := by
            have hre := hre_eq z₂ hz₂
            change (z₂.im - (t : ℤ) * z₂.re) - (z₂.im - (t' : ℤ) * (shift z₂).1) = _
            rw [hre]; ring
          have hd_diff : (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) - ((shift z₂).2 - (t' : ℤ) * (shift z₂).1) := by
            rw [hdiff]; exact dvd_neg.mpr (dvd_mul_of_dvd_left ht'_dvd _)
          constructor
          · intro h1; have := dvd_sub h1 hd_diff; simpa using this
          · intro h2; have := dvd_add h2 hd_diff; simpa using this
        have hj_split : jacobiSym z₂.re d = jacobiSym (2 : ℤ) d ^ s * jacobiSym (shift z₂).1 d := by
          conv_lhs => rw [hre_eq z₂ hz₂]
          rw [jacobiSym.mul_left]
          congr 1
          have hpow : ∀ n : ℕ, jacobiSym (((2 ^ n : ℕ) : ℤ)) d = jacobiSym (2 : ℤ) d ^ n := fun n => by
            induction n with
            | zero => simp
            | succ k ih => rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, ih, pow_succ]
          exact hpow s
        simp only [hdvd_iff]
        split_ifs
        · rw [hf_at z₂ hz₂, hj_split]; push_cast
          have hMne : (M_α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
          field_simp [hMne]
        · ring
      rw [hsum_rel, norm_mul, norm_mul, hj2s_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hM.le, mul_pow]
  calc ∑ d ∈ S_d, _
      = M_α ^ 2 * ∑ d ∈ S_d, ∑ t' ∈ Finset.range d,
          ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t' : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
        rw [Finset.sum_congr rfl hper_d, ← Finset.mul_sum]
    _ ≤ M_α ^ 2 * ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t' ∈ Finset.range d,
          ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t' : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hSd fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _)
    _ ≤ M_α ^ 2 * B_seam := mul_le_mul_of_nonneg_left (hSeam f hf_le1) (sq_nonneg _)

/-- Cardinality of `{z ∈ gBoxAll D₀ D₁ : 2^S ∣ z.re}` is at most `16 * L^2 / 2^S` for `2 ≤ D₀`, `D₁ ≤ L^2`, `2^S ≤ L`. -/
lemma card_gBoxAll_re_dvd_two_pow_le {D₀ D₁ L S : ℕ} (hD₀ : 2 ≤ D₀) (hD₁L : D₁ ≤ L ^ 2)
    (h2S : 2 ^ S ≤ L) :
    (((gBoxAll D₀ D₁).filter (fun z => ((2 ^ S : ℕ) : ℤ) ∣ z.re)).card : ℝ) ≤
      16 * (L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ) := by
  have h2S_pos : 0 < 2 ^ S := by positivity
  set K : ℕ := L / 2 ^ S
  have hK_ge1 : 1 ≤ K := Nat.div_pos h2S h2S_pos
  set B := (gBoxAll D₀ D₁).filter (fun z => ((2 ^ S : ℕ) : ℤ) ∣ z.re)
  let pairMap : GaussianInt → ℤ × ℤ := fun z => (z.re / ((2 ^ S : ℕ) : ℤ), z.im)
  have hsub : B.image pairMap ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzB, hdvd⟩
    rcases mem_gBoxAll_iff.mp hzB with ⟨_, _, _, hhi⟩
    have hL2 : (D₁ : ℤ) ≤ (L : ℤ) ^ 2 := by exact_mod_cast hD₁L
    have hre2 : z.re ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.im]
    have him2 : z.im ^ 2 ≤ (L : ℤ) ^ 2 := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.re]
    have hre_abs_Z : |z.re| ≤ (L : ℤ) := by rw [abs_le]; constructor <;> nlinarith
    have hre_abs : z.re.natAbs ≤ L := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hre_abs_Z)
    have hq_abs : (z.re / ((2 ^ S : ℕ) : ℤ)).natAbs ≤ K := by
      have h1 : (z.re / ((2 ^ S : ℕ) : ℤ)).natAbs * 2 ^ S ≤ L := by
        have heq := Int.mul_ediv_cancel' hdvd
        have hna := congrArg Int.natAbs heq
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hna
        omega
      exact (Nat.le_div_iff_mul_le h2S_pos).mpr h1
    have hq_Icc : -(K : ℤ) ≤ z.re / ((2 ^ S : ℕ) : ℤ) ∧ z.re / ((2 ^ S : ℕ) : ℤ) ≤ (K : ℤ) := by
      have hqZ : ((z.re / ((2 ^ S : ℕ) : ℤ)).natAbs : ℤ) ≤ (K : ℤ) := by exact_mod_cast hq_abs
      rw [Int.natCast_natAbs] at hqZ; exact abs_le.mp hqZ
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hq_Icc,
      Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hinj : Set.InjOn pairMap (B : Set GaussianInt) := by
    intro a ha b hb heq
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
    have hda := (Finset.mem_filter.mp ha).2
    have hdb := (Finset.mem_filter.mp hb).2
    have hre : a.re = b.re := by
      rw [← Int.mul_ediv_cancel' hda, ← Int.mul_ediv_cancel' hdb, h1]
    ext <;> assumption
  have hcardN : B.card ≤ (2 * K + 1) * (2 * L + 1) := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    have h2 : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
    rw [h1, h2]
  have hcardR : (B.card : ℝ) ≤ (2 * (K : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hcardN
  have hKR : (K : ℝ) ≤ (L : ℝ) / ((2 ^ S : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self L (2 ^ S)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow S 2 (by norm_num)) h2S
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
  calc (B.card : ℝ) ≤ (2 * (K : ℝ) + 1) * (2 * (L : ℝ) + 1) := hcardR
    _ ≤ (3 * (K : ℝ)) * (3 * (L : ℝ)) := by nlinarith
    _ = 9 * (K : ℝ) * (L : ℝ) := by ring
    _ ≤ 9 * ((L : ℝ) / ((2 ^ S : ℕ) : ℝ)) * (L : ℝ) := by gcongr
    _ ≤ 16 * (L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ) := by
        have hnn : 0 ≤ (L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ) := by positivity
        linarith [show 9 * ((L : ℝ) / ((2 ^ S : ℕ) : ℝ)) * (L : ℝ) = 9 * ((L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ)) by ring,
          show 16 * (L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ) = 16 * ((L : ℝ) ^ 2 / ((2 ^ S : ℕ) : ℝ)) by ring]

set_option maxHeartbeats 1200000 in
/-- **Bilinear Jacobi-Line Seam Bound** (`L^(99/100) ≤ D ≤ L^(101/100)`):
combines `primal_jacobi_line_l2_seam_FI` (for `s < S_2`) with `S1_jacobi_line_l2_le` (for `2^{S_2} ∣ z₂.re`),
paying only a factor of `m` (from `Lines.card ≤ m^2`) against the power saving `L^(1/2000)`. -/
theorem bilinear_jacobi_line_seam_FI :
    ∃ L₀ : ℕ, ∀ {m L D T_τ D₀ D₁ S₂ : ℕ},
      1 ≤ m → L₀ ≤ L →
      (L : ℝ) ^ (99 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ T_τ → (T_τ : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      1 ≤ S₂ → 2 ^ S₂ ≤ L →
      ∀ {S_d : Finset ℕ}, S_d ⊆ oddSqfDyadicDiv D T_τ →
      ∀ (w_d : ℕ → ℂ), (∀ d ∈ S_d, ‖w_d d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ) {M_α : ℝ}, 0 < M_α → (∀ z, ‖α z‖ ≤ M_α) →
        ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m : ℤ) ∣ gCross z₁ z₂ then
              β z₁ * α z₂ * ∑ d ∈ S_d,
                if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
            else 0‖ ≤
          (m : ℝ) * Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) *
            Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
            Real.sqrt (((S₂ + 1 : ℕ) : ℝ) * M_α ^ 2 *
              (((S₂ : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) +
               (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)))) := by
  obtain ⟨L₀, hSeam⟩ := primal_jacobi_line_l2_seam_FI
  refine ⟨max L₀ 16, fun {m L D T_τ D₀ D₁ S₂} hm hL hDlo hDhi hT1 hThi hD₀ hD₀₁ hD₁₂ hD₁L hS₂ h2S₂ S_d hSd w_d hw β α M_α hM hα => ?_⟩
  haveI : NeZero m := ⟨by omega⟩
  have hL_ge : L₀ ≤ L := (le_max_left L₀ 16).trans hL
  have hL16 : 16 ≤ L := (le_max_right L₀ 16).trans hL
  have hD : 1 ≤ D := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have : (1 : ℝ) ≤ (D : ℝ) := h1.trans hDlo
    exact_mod_cast this
  set Lines := (gBoxAll D₀ D₁).image (lineRep m)
  let β_L : Finset (ZMod m × ZMod m) → GaussianInt → ℂ := fun Lf z => if lineRep m z = Lf then β z else 0
  let α_L : Finset (ZMod m × ZMod m) → GaussianInt → ℂ := fun Lf z => if lineRep m z = Lf then α z else 0
  -- Bound the `z₂`-side L² sum for ANY `γ` with `‖γ z‖ ≤ M_α` by splitting `s < S₂` vs `2^{S₂} ∣ z.re`!
  have hS2_unif : ∀ γ : GaussianInt → ℂ, (∀ z, ‖γ z‖ ≤ M_α) →
      (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
      ((S₂ + 1 : ℕ) : ℝ) * M_α ^ 2 *
        (((S₂ : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) +
         (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ))) := by
    intro γ hγ
    set A_tail := (gBoxAll D₀ D₁).filter (fun z => ((2 ^ S₂ : ℕ) : ℤ) ∣ z.re)
    let A_s : ℕ → Finset GaussianInt := fun s =>
      (gBoxAll D₀ D₁).filter (fun z => z.re ≠ 0 ∧ padicValNat 2 z.re.natAbs = s)
    -- Every `z ∈ gBoxAll D₀ D₁` lies in EXACTLY ONE of `A_s s` (`s < S₂`) or `A_tail`!
    have hsplit_z : ∀ (d t : ℕ),
        (∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
        (∑ s ∈ Finset.range S₂, ∑ z₂ ∈ A_s s,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) +
        (∑ z₂ ∈ A_tail,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) := by
      intro d t
      have hdisj_s : (Finset.range S₂ : Set ℕ).PairwiseDisjoint A_s := by
        intro s₁ _ s₂ _ hne
        change Disjoint (A_s s₁) (A_s s₂)
        rw [Finset.disjoint_left]; intro z h1 h2
        have v1 := (Finset.mem_filter.mp h1).2.2
        have v2 := (Finset.mem_filter.mp h2).2.2
        exact hne (v1.symm.trans v2)
      have hdisj_t : Disjoint ((Finset.range S₂).biUnion A_s) A_tail := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨s, hs, hzs⟩
        have hs_lt : s < S₂ := Finset.mem_range.mp hs
        rcases Finset.mem_filter.mp hzs with ⟨_, hne, hval⟩
        have hdvd : 2 ^ S₂ ∣ z.re.natAbs := Int.natCast_dvd.mp (Finset.mem_filter.mp h2).2
        have hge : S₂ ≤ padicValNat 2 z.re.natAbs := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hne)).mp hdvd
        omega
      have hunion : (Finset.range S₂).biUnion A_s ∪ A_tail = gBoxAll D₀ D₁ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, A_s, A_tail, Finset.mem_filter]
        constructor
        · rintro (⟨_, _, hz, _, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          by_cases hre0 : z.re = 0
          · exact Or.inr ⟨hz, by rw [hre0]; exact dvd_zero _⟩
          · by_cases hlt : padicValNat 2 z.re.natAbs < S₂
            · exact Or.inl ⟨padicValNat 2 z.re.natAbs, hlt, hz, hre0, rfl⟩
            · push Not at hlt
              have hdvd : 2 ^ S₂ ∣ z.re.natAbs :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hre0)).mpr
                  (by rw [Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]; exact hlt)
              exact Or.inr ⟨hz, Int.natCast_dvd.mpr hdvd⟩
      rw [← hunion, Finset.sum_union hdisj_t, Finset.sum_biUnion hdisj_s]
    -- Apply Cauchy-Schwarz over the `S₂ + 1` pieces!
    have hcs_dt : ∀ d ∈ S_d, ∀ t ∈ Finset.range d,
        ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2 ≤
        ((S₂ + 1 : ℕ) : ℝ) *
          ((∑ s ∈ Finset.range S₂,
              ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) +
           ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) := by
      intro d _ t _
      rw [hsplit_z d t]
      let g_fn : ℕ → ℝ := fun idx =>
        if idx < S₂ then
          ‖∑ z₂ ∈ A_s idx, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖
        else
          ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖
      have htri : ‖(∑ s ∈ Finset.range S₂, ∑ z₂ ∈ A_s s,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) +
          (∑ z₂ ∈ A_tail,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0)‖ ≤
          ∑ idx ∈ Finset.range (S₂ + 1), g_fn idx := by
        rw [Finset.sum_range_succ]
        have h1 : ∑ s ∈ Finset.range S₂, g_fn s =
            ∑ s ∈ Finset.range S₂,
              ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ :=
          Finset.sum_congr rfl fun s hs => by dsimp only [g_fn]; rw [if_pos (Finset.mem_range.mp hs)]
        have h2 : g_fn S₂ =
            ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ := by
          dsimp only [g_fn]; rw [if_neg (lt_irrefl S₂)]
        rw [h1, h2]
        exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (S₂ + 1)) (fun _ => (1 : ℝ)) g_fn
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
      have hsq_eq : ∑ idx ∈ Finset.range (S₂ + 1), g_fn idx ^ 2 =
          (∑ s ∈ Finset.range S₂,
              ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) +
           ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2 := by
        rw [Finset.sum_range_succ]
        congr 1
        · exact Finset.sum_congr rfl fun s hs => by dsimp only [g_fn]; rw [if_pos (Finset.mem_range.mp hs)]
        · dsimp only [g_fn]; rw [if_neg (lt_irrefl S₂)]
      rw [hsq_eq] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    -- Bound each `s < S₂` by `S2_gBoxAll_exact_two_pow_le` and `A_tail` by `S1_jacobi_line_l2_le`!
    have hper_s : ∀ s ∈ Finset.range S₂,
        (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
        M_α ^ 2 * ((L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) := fun s _ =>
      S2_gBoxAll_exact_two_pow_le hD hD₁L hSd (fun f hf => hSeam hL_ge hDlo hDhi hT1 hThi f hf) hM γ hγ
    have htail_bd :
        (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) ≤
        M_α ^ 2 * ((5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ))) := by
      let γ_t : GaussianInt → ℂ := fun z => if ((2 ^ S₂ : ℕ) : ℤ) ∣ z.re then γ z else 0
      have heq_t : ∀ (d t : ℕ),
          (∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
          ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ_t z₂ * (1 : ℂ) * (jacobiSym z₂.re d : ℂ) else 0 := by
        intro d t
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z₂ _ => by dsimp only [γ_t]; split_ifs <;> simp
      have h1 := S1_jacobi_line_l2_le hD (by omega : 1 ≤ D₀) hD₀₁ hD₁₂ hSd (fun _ => (1 : ℂ)) (fun _ _ => by simp) γ_t
      have h2 : ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ_t z₂‖ ^ 2 ≤ M_α ^ 2 * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)) := by
        have h3 : ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ_t z₂‖ ^ 2 = ∑ z₂ ∈ A_tail, ‖γ z₂‖ ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z₂ _ => by dsimp only [γ_t]; split_ifs <;> simp
        rw [h3]
        calc ∑ z₂ ∈ A_tail, ‖γ z₂‖ ^ 2
            ≤ ∑ _z₂ ∈ A_tail, M_α ^ 2 := Finset.sum_le_sum fun z₂ _ => pow_le_pow_left₀ (norm_nonneg _) (hγ z₂) 2
          _ = (A_tail.card : ℝ) * M_α ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)) * M_α ^ 2 :=
              mul_le_mul_of_nonneg_right (card_gBoxAll_re_dvd_two_pow_le hD₀ hD₁L h2S₂) (sq_nonneg _)
          _ = M_α ^ 2 * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)) := by ring
      have heq_sum :
          (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
            ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) =
          ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
            ‖∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ_t z₂ * (1 : ℂ) * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2 :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by rw [heq_t d t]
      rw [heq_sum]
      calc _ ≤ (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₂ ∈ gBoxAll D₀ D₁, ‖γ_t z₂‖ ^ 2 := h1
        _ ≤ (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (M_α ^ 2 * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M_α ^ 2 * ((5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ))) := by ring
    calc ∑ d ∈ S_d, ∑ t ∈ Finset.range d, _
        ≤ ∑ d ∈ S_d, ∑ t ∈ Finset.range d, (((S₂ + 1 : ℕ) : ℝ) *
            ((∑ s ∈ Finset.range S₂,
                ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) +
             ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun t ht => hcs_dt d hd t ht
      _ = ((S₂ + 1 : ℕ) : ℝ) *
            ((∑ s ∈ Finset.range S₂, ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
                ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) +
             (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
                ‖∑ z₂ ∈ A_tail, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1
          rw [Finset.sum_comm]
          have hsw : ∀ d ∈ S_d,
              (∑ t ∈ Finset.range d, ∑ s ∈ Finset.range S₂,
                ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2) =
              ∑ s ∈ Finset.range S₂, ∑ t ∈ Finset.range d,
                ‖∑ z₂ ∈ A_s s, if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then γ z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2 :=
            fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hsw, Finset.sum_comm]
      _ ≤ ((S₂ + 1 : ℕ) : ℝ) *
            ((∑ _s ∈ Finset.range S₂, M_α ^ 2 * ((L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ))) +
             M_α ^ 2 * ((5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum hper_s) htail_bd) (Nat.cast_nonneg _)
      _ = ((S₂ + 1 : ℕ) : ℝ) * M_α ^ 2 *
            (((S₂ : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) +
             (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Now run the projective-line Cauchy-Schwarz with `Lines.card ≤ m^2`!
  set B_unif : ℝ := ((S₂ + 1 : ℕ) : ℝ) * M_α ^ 2 *
    (((S₂ : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) +
     (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * (16 * (L : ℝ) ^ 2 / ((2 ^ S₂ : ℕ) : ℝ)))
  have hB_unif_nn : 0 ≤ B_unif := by positivity
  -- Partition by `L ∈ Lines` exactly as in `bilinear_jacobi_line_cs_general`:
  have hrew :
      (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m : ℤ) ∣ gCross z₁ z₂ then
          β z₁ * α z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0
        else 0) =
      ∑ Lf ∈ Lines, ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        (∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
        (∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0) := by
    have hinner : ∀ Lf ∈ Lines,
        (∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          (∑ z₁ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
          (∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0)) =
        ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          β_L Lf z₁ * α_L Lf z₂ * ∑ d ∈ S_d,
            if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0 := by
      intro Lf _
      have hexp_d : ∀ d ∈ S_d,
          (∑ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0)) =
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            β_L Lf z₁ * α_L Lf z₂ * (if (d : ℤ) ∣ gCross z₁ z₂ then w_d d * (jacobiSym (z₁.re * z₂.re) d : ℂ) else 0) := by
        intro d hd
        have hd1 : 1 ≤ d := by
          have hmem := hSd hd; unfold oddSqfDyadicDiv at hmem
          have := (Finset.mem_filter.mp hmem).2.1; omega
        have hstep : ∀ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
            ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
              β_L Lf z₁ * α_L Lf z₂ * w_d d *
                ((if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then (jacobiSym z₁.re d : ℂ) else 0) *
                 (if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then (jacobiSym z₂.re d : ℂ) else 0)) := by
          intro t _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [← Finset.mul_sum, ← jacobi_dvd_gCross_eq_sum_range hd1 z₁ z₂]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hexp_d, Finset.sum_comm (s := S_d) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm (s := S_d) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₂ _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm (s := Lines) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    rw [Finset.sum_comm (s := Lines) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
    have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
    simp only [dvd_gCross_iff_lineRep_eq hp₁ hp₂]
    have hL1 : lineRep m z₁ ∈ Lines := Finset.mem_image.mpr ⟨z₁, hz₁, rfl⟩
    rw [Finset.sum_eq_single (lineRep m z₁)]
    · dsimp only [β_L, α_L]
      rw [if_pos rfl]
      by_cases heq : lineRep m z₁ = lineRep m z₂
      · rw [if_pos heq, if_pos heq.symm]
      · rw [if_neg heq, if_neg (Ne.symm heq), mul_zero, zero_mul]
    · intro Lf _ hne; dsimp only [β_L]; rw [if_neg (Ne.symm hne), zero_mul, zero_mul]
    · intro hnot; exact absurd hL1 hnot
  rw [hrew]
  let A_L : Finset (ZMod m × ZMod m) → ℝ := fun Lf =>
    ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₁ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0‖ ^ 2
  let B_L : Finset (ZMod m × ZMod m) → ℝ := fun Lf =>
    ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
      ‖∑ z₂ ∈ gBoxAll D₀ D₁,
        if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0‖ ^ 2
  have hcs_L : ∀ Lf ∈ Lines,
      ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d,
        (∑ z₁ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
        (∑ z₂ ∈ gBoxAll D₀ D₁,
          if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0)‖ ≤
      Real.sqrt (A_L Lf) * Real.sqrt (B_L Lf) := by
    intro Lf _
    set Pairs := S_d.sigma (fun d => Finset.range d)
    have htri : ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d,
          (∑ z₁ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
          (∑ z₂ ∈ gBoxAll D₀ D₁,
            if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0)‖ ≤
        ∑ x ∈ Pairs,
          ‖∑ z₁ ∈ gBoxAll D₀ D₁,
            if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L Lf z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖ *
          ‖∑ z₂ ∈ gBoxAll D₀ D₁,
            if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖ := by
      have heq_s : ∑ d ∈ S_d, ∑ t ∈ Finset.range d,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₁.im - (t : ℤ) * z₁.re) then β_L Lf z₁ * w_d d * (jacobiSym z₁.re d : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (d : ℤ) ∣ (z₂.im - (t : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re d : ℂ) else 0) =
          ∑ x ∈ Pairs,
            (∑ z₁ ∈ gBoxAll D₀ D₁,
              if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L Lf z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0) *
            (∑ z₂ ∈ gBoxAll D₀ D₁,
              if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0) := by
        dsimp only [Pairs]; rw [Finset.sum_sigma]
      rw [heq_s]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
    refine htri.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Pairs
      (fun x => ‖∑ z₁ ∈ gBoxAll D₀ D₁,
        if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L Lf z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖)
      (fun x => ‖∑ z₂ ∈ gBoxAll D₀ D₁,
        if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖)
    have hAeq : ∑ x ∈ Pairs, ‖∑ z₁ ∈ gBoxAll D₀ D₁,
          if (x.1 : ℤ) ∣ (z₁.im - (x.2 : ℤ) * z₁.re) then β_L Lf z₁ * w_d x.1 * (jacobiSym z₁.re x.1 : ℂ) else 0‖ ^ 2 = A_L Lf := by
      dsimp only [Pairs, A_L]; rw [Finset.sum_sigma]
    have hBeq : ∑ x ∈ Pairs, ‖∑ z₂ ∈ gBoxAll D₀ D₁,
          if (x.1 : ℤ) ∣ (z₂.im - (x.2 : ℤ) * z₂.re) then α_L Lf z₂ * (jacobiSym z₂.re x.1 : ℂ) else 0‖ ^ 2 = B_L Lf := by
      dsimp only [Pairs, B_L]; rw [Finset.sum_sigma]
    rw [hAeq, hBeq] at hcs
    have hnnA : 0 ≤ A_L Lf := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnnA]
    exact Real.le_sqrt_of_sq_le hcs
  have houter : (∑ Lf ∈ Lines, Real.sqrt (A_L Lf) * Real.sqrt (B_L Lf)) ≤
      Real.sqrt (∑ Lf ∈ Lines, A_L Lf) * Real.sqrt (∑ Lf ∈ Lines, B_L Lf) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Lines (fun Lf => Real.sqrt (A_L Lf)) (fun Lf => Real.sqrt (B_L Lf))
    have hsqA : ∀ Lf ∈ Lines, Real.sqrt (A_L Lf) ^ 2 = A_L Lf := fun Lf _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsqB : ∀ Lf ∈ Lines, Real.sqrt (B_L Lf) ^ 2 = B_L Lf := fun Lf _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_congr rfl hsqA, Finset.sum_congr rfl hsqB] at hcs
    have hnn1 : 0 ≤ ∑ Lf ∈ Lines, A_L Lf := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_β : ∑ Lf ∈ Lines, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L Lf z₁‖ ^ 2 = ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    rw [Finset.sum_eq_single (lineRep m z₁)]
    · dsimp only [β_L]; rw [if_pos rfl]
    · intro Lf _ hne; dsimp only [β_L]; rw [if_neg (Ne.symm hne)]; simp
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨z₁, hz₁, rfl⟩) hnot
  have hA_tot : ∑ Lf ∈ Lines, A_L Lf ≤ (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by
    calc ∑ Lf ∈ Lines, A_L Lf
        ≤ ∑ Lf ∈ Lines, ((5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L Lf z₁‖ ^ 2) :=
          Finset.sum_le_sum fun Lf _ => S1_jacobi_line_l2_le hD (by omega : 1 ≤ D₀) hD₀₁ hD₁₂ hSd w_d hw (β_L Lf)
      _ = (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ Lf ∈ Lines, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β_L Lf z₁‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * ∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2 := by rw [hsum_β]
  have hB_tot : ∑ Lf ∈ Lines, B_L Lf ≤ (m : ℝ) ^ 2 * B_unif := by
    have hcard_L : (Lines.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast card_image_lineRep_le (gBoxAll D₀ D₁)
    calc ∑ Lf ∈ Lines, B_L Lf
        ≤ ∑ _Lf ∈ Lines, B_unif := Finset.sum_le_sum fun Lf _ =>
          hS2_unif (α_L Lf) (fun z => by dsimp only [α_L]; split_ifs; exact hα z; simp; exact hM.le)
      _ = (Lines.card : ℝ) * B_unif := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * B_unif := mul_le_mul_of_nonneg_right hcard_L hB_unif_nn
  have hsq1 : Real.sqrt (∑ Lf ∈ Lines, A_L Lf) ≤
      Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hA_tot
  have hsq2 : Real.sqrt (∑ Lf ∈ Lines, B_L Lf) ≤ (m : ℝ) * Real.sqrt B_unif := by
    calc Real.sqrt (∑ Lf ∈ Lines, B_L Lf)
        ≤ Real.sqrt ((m : ℝ) ^ 2 * B_unif) := Real.sqrt_le_sqrt hB_tot
      _ = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt B_unif := Real.sqrt_mul (sq_nonneg _) _
      _ = (m : ℝ) * Real.sqrt B_unif := by rw [Real.sqrt_sq (Nat.cast_nonneg m)]
  calc ‖∑ Lf ∈ Lines, _‖
      ≤ ∑ Lf ∈ Lines, ‖∑ d ∈ S_d, ∑ t ∈ Finset.range d, _‖ := norm_sum_le _ _
    _ ≤ ∑ Lf ∈ Lines, Real.sqrt (A_L Lf) * Real.sqrt (B_L Lf) := Finset.sum_le_sum hcs_L
    _ ≤ Real.sqrt (∑ Lf ∈ Lines, A_L Lf) * Real.sqrt (∑ Lf ∈ Lines, B_L Lf) := houter
    _ ≤ (Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2)) *
        ((m : ℝ) * Real.sqrt B_unif) := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    _ = (m : ℝ) * Real.sqrt (5 * (D : ℝ) + 10 * (D₁ : ℝ)) *
        Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) * Real.sqrt B_unif := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
