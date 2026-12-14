import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2

/-!
# Euler Ratio Squarefree Expansion and `psiMod` Local Sieve Orthogonality

This module establishes:
1. `qOdd_div_totient_eq_sum_sqf`: for every `n ≥ 1`,
   `(n : ℝ) / (Nat.totient n : ℝ) = ∑ g ∈ n.divisors.filter Squarefree, 1 / (Nat.totient g : ℝ)`.
2. `psiMod g w z := ∏ p ∈ g.primeFactors, if (p : ℤ) ∣ (w * z).im then (1 - (p : ℝ)) else 1`.
3. `psiMod_orthogonality_lcm`: exact orthogonality of `psiMod g₁ w₁ z / φ(g₁)` and
   `psiMod g₂ w₂ z / φ(g₂)` over `z ∈ (ℤ / lcm(g₁, g₂) ℤ)²`.
4. `psiMod_cross_avg`: exact average of `psiMod g w₁ (z₀ + 2 t · star w₂)` over `t ∈ [0, g)`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section EulerRatio

/-- For every `n ≥ 1`, `n / φ(n) = ∑_{g ∣ n, sqf} 1 / φ(g)`. -/
theorem qOdd_div_totient_eq_sum_sqf {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ g ∈ n.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [Nat.divisors_one, Finset.filter_singleton, ite_eq_left_iff.mpr (fun h => absurd isUnit_one.squarefree h)]
      simp
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
      set k := n.factorization p
      set pk := p ^ k
      set m := n / pk
      have hk_pos : 1 ≤ k := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hp_dvd
      have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
      have hnm : n = pk * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hcop_pm : Nat.Coprime pk m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < pk * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hnm.symm
      have hdiv_eq : (pk * m).divisors.filter Squarefree =
          (m.divisors.filter Squarefree) ∪ ((m.divisors.filter Squarefree).image (fun g => p * g)) := by
        ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hsqf⟩
          by_cases hpg : p ∣ g
          · right
            rcases hpg with ⟨g', rfl⟩
            refine ⟨g', ⟨⟨?_, by omega⟩, hsqf.squarefree_of_dvd (dvd_mul_left g' p)⟩, rfl⟩
            have hnotp : ¬ p ∣ g' := fun h => hp.not_isUnit (hsqf p (mul_dvd_mul_left p h))
            exact ((hp.coprime_iff_not_dvd.mpr hnotp).pow_left k).symm.dvd_of_dvd_mul_left
              (dvd_trans (dvd_mul_left g' p) hdvd)
          · left
            exact ⟨⟨((hp.coprime_iff_not_dvd.mpr hpg).pow_left k).symm.dvd_of_dvd_mul_left hdvd, by omega⟩, hsqf⟩
        · rintro (⟨⟨hgm, _⟩, hsqf⟩ | ⟨g', ⟨⟨hgm, _⟩, hsqf⟩, rfl⟩)
          · exact ⟨⟨dvd_mul_of_dvd_right hgm pk, by positivity⟩, hsqf⟩
          · refine ⟨⟨mul_dvd_mul (dvd_pow_self p (by omega)) hgm, by positivity⟩, ?_⟩
            have hcop_pg : Nat.Coprime p g' :=
              (hcop_pm.coprime_dvd_left (dvd_pow_self p (by omega))).coprime_dvd_right hgm
            exact (Nat.squarefree_mul hcop_pg).mpr ⟨hp.squarefree, hsqf⟩
      have hdisj : Disjoint (m.divisors.filter Squarefree)
          ((m.divisors.filter Squarefree).image (fun g => p * g)) := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        rcases Finset.mem_image.mp hg2 with ⟨g', _, rfl⟩
        have hgm := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg1).1).1
        exact Nat.not_dvd_ordCompl hp (by omega) (dvd_trans (dvd_mul_right p g') hgm)
      rw [hnm, Nat.totient_mul hcop_pm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
        ih m hm_lt hm_pos, hdiv_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hpk_ratio : (pk : ℝ) / (Nat.totient pk : ℝ) = 1 + (1 : ℝ) / (Nat.totient p : ℝ) := by
        have htot_pk : Nat.totient pk = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk_pos
        have htot_p : Nat.totient p = p - 1 := Nat.totient_prime hp
        have hpk_split : pk = p ^ (k - 1) * p := by
          dsimp only [pk]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have hp_ge2 : 2 ≤ p := hp.two_le
        have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
        have hpow_ne : ((p ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [htot_pk, htot_p, hpk_split, Nat.cast_mul, Nat.cast_mul]
        have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
        field_simp [hpm1_ne, hpow_ne]
        linarith
      have hsum_img : (∑ g ∈ m.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient (p * g) : ℝ)) =
          ((1 : ℝ) / (Nat.totient p : ℝ)) *
            ∑ g ∈ m.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hgm := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
        have hcop_pg : Nat.Coprime p g :=
          (hcop_pm.coprime_dvd_left (dvd_pow_self p (by omega))).coprime_dvd_right hgm
        rw [Nat.totient_mul hcop_pg, Nat.cast_mul]
        ring
      rw [hpk_ratio, hsum_img]
      ring

end EulerRatio

section PsiModOrthogonality

/-- Zero-mean local sieve character `psiMod g w z = ∏_{p ∣ g} (1 - p * 1_{p ∣ Im(w * z)})`. -/
noncomputable def psiMod (g : ℕ) (w z : GaussianInt) : ℝ :=
  ∏ p ∈ g.primeFactors, if (p : ℤ) ∣ (w * z).im then (1 - (p : ℝ)) else 1

lemma psiMod_one (w z : GaussianInt) : psiMod 1 w z = 1 := by
  simp [psiMod]

lemma psiMod_mul_of_coprime {g₁ g₂ : ℕ} (hcop : Nat.Coprime g₁ g₂) (w z : GaussianInt) :
    psiMod (g₁ * g₂) w z = psiMod g₁ w z * psiMod g₂ w z := by
  unfold psiMod
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

lemma psiMod_prime {p : ℕ} (hp : Nat.Prime p) (w z : GaussianInt) :
    psiMod p w z = if (p : ℤ) ∣ (w * z).im then (1 - (p : ℝ)) else 1 := by
  unfold psiMod
  rw [hp.primeFactors, Finset.prod_singleton]

lemma psiMod_mod_congr {g : ℕ} {w z₁ z₂ : GaussianInt}
    (hre : (g : ℤ) ∣ (z₁.re - z₂.re)) (him : (g : ℤ) ∣ (z₁.im - z₂.im)) :
    psiMod g w z₁ = psiMod g w z₂ := by
  unfold psiMod
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpg : (p : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hdiff : (p : ℤ) ∣ ((w * z₁).im - (w * z₂).im) := by
    have heq : (w * z₁).im - (w * z₂).im = w.re * (z₁.im - z₂.im) + w.im * (z₁.re - z₂.re) := by
      simp; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hpg him) _)
      (dvd_mul_of_dvd_right (dvd_trans hpg hre) _)
  have hiff : (p : ℤ) ∣ (w * z₁).im ↔ (p : ℤ) ∣ (w * z₂).im := by
    constructor
    · intro h1
      have : (w * z₂).im = (w * z₁).im - ((w * z₁).im - (w * z₂).im) := by ring
      rw [this]; exact dvd_sub h1 hdiff
    · intro h2
      have : (w * z₁).im = (w * z₂).im + ((w * z₁).im - (w * z₂).im) := by ring
      rw [this]; exact dvd_add h2 hdiff
  by_cases h1 : (p : ℤ) ∣ (w * z₁).im
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd (hiff.mp h1) h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr h1))]

private lemma sum_range_eq_sum_zmod {N : ℕ} [NeZero N] (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range N, f x) = ∑ x : ZMod N, f x.val := by
  refine Finset.sum_bij (fun x _ => (x : ZMod N)) (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    (fun y _ => ⟨y.val, Finset.mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩)
    (fun x hx => by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)])
  have h1 := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₁),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₂)] at h1

private lemma sum_zmod_mul_crt {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (f : ZMod (a * b) → ℝ) :
    (∑ x : ZMod (a * b), f x) =
      ∑ x₁ : ZMod a, ∑ x₂ : ZMod b, f ((ZMod.chineseRemainder hcop).symm (x₁, x₂)) := by
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv f
    (fun p => f ((ZMod.chineseRemainder hcop).symm p)) (fun x => by simp)

private lemma sum_psiMod_prime_zmod {p : ℕ} (hp : Nat.Prime p) {w : GaussianInt}
    (hprim : IsPrimitive w) :
    (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p, psiMod p w ⟨(x : ℤ), (y : ℤ)⟩) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnot_both : ¬ ((p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im) := by
    rintro ⟨hr, hi⟩
    have hd : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
    rw [hprim] at hd; exact hp.not_dvd_one hd
  have hcard_zero : (((Finset.range p ×ˢ Finset.range p).filter
      (fun xy => (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im)).card : ℝ) = (p : ℝ) := by
    have hnat : ((Finset.range p ×ˢ Finset.range p).filter
        (fun xy => (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im)).card = p := by
      by_cases hpr : (p : ℤ) ∣ w.re
      · have hpi : ¬ (p : ℤ) ∣ w.im := fun h => hnot_both ⟨hpr, h⟩
        have hwi_ne : (w.im : ZMod p) ≠ 0 := fun h0 => hpi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
        have hwr_eq : (w.re : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpr
        have hfilt : (Finset.range p ×ˢ Finset.range p).filter
            (fun xy => (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im) =
            (Finset.range p).image (fun y => (0, y)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, hy⟩, hdvd⟩
            have hz : ((w * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast, hwr_eq, zero_mul,
              zero_add] at hz
            have hx0 : (x : ZMod p) = 0 := (mul_eq_zero.mp hz).resolve_left hwi_ne
            have hxv : x = 0 := by have := congrArg ZMod.val hx0; simpa [ZMod.val_natCast_of_lt hx] using this
            exact ⟨y, hy, hxv.symm, rfl⟩
          · rintro ⟨y', hy', rfl, rfl⟩
            refine ⟨⟨hp.pos, hy'⟩, ?_⟩
            simp only [gmul_im, Nat.cast_zero, mul_zero, add_zero]
            exact dvd_mul_of_dvd_left hpr _
        rw [hfilt, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
      · have hwr_ne : (w.re : ZMod p) ≠ 0 := fun h0 => hpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
        have hfilt : (Finset.range p ×ˢ Finset.range p).filter
            (fun xy => (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im) =
            (Finset.range p).image (fun x : ℕ => (x, (-(w.im : ZMod p) * (x : ZMod p) * (w.re : ZMod p)⁻¹).val)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, hy⟩, hdvd⟩
            have hz : ((w * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hz
            have hy_eq : (y : ZMod p) = -(w.im : ZMod p) * (x : ZMod p) * (w.re : ZMod p)⁻¹ := by
              have h1 : (w.re : ZMod p) * (y : ZMod p) = -(w.im : ZMod p) * (x : ZMod p) := by
                linear_combination hz
              calc (y : ZMod p) = (w.re : ZMod p) * (y : ZMod p) * (w.re : ZMod p)⁻¹ := by
                      rw [mul_comm (w.re : ZMod p), mul_assoc, mul_inv_cancel₀ hwr_ne, mul_one]
                _ = -(w.im : ZMod p) * (x : ZMod p) * (w.re : ZMod p)⁻¹ := by rw [h1]
            have hyv : y = (-(w.im : ZMod p) * (x : ZMod p) * (w.re : ZMod p)⁻¹).val := by
              rw [← hy_eq, ZMod.val_natCast_of_lt hy]
            exact ⟨x, hx, rfl, hyv.symm⟩
          · rintro ⟨x', hx', rfl, rfl⟩
            refine ⟨⟨hx', ZMod.val_lt _⟩, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
            have : (w.re : ZMod p) * (-(w.im : ZMod p) * (x' : ZMod p) * (w.re : ZMod p)⁻¹) =
                -((w.im : ZMod p) * (x' : ZMod p)) := by
              calc _ = -(w.im : ZMod p) * (x' : ZMod p) * ((w.re : ZMod p)⁻¹ * (w.re : ZMod p)) := by ring
                _ = -((w.im : ZMod p) * (x' : ZMod p)) := by rw [inv_mul_cancel₀ hwr_ne]; ring
            rw [this, neg_add_cancel]
        rw [hfilt, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    exact_mod_cast hnat
  have hsum : (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p, psiMod p w ⟨(x : ℤ), (y : ℤ)⟩) =
      ∑ xy ∈ Finset.range p ×ˢ Finset.range p,
        ((1 : ℝ) - (if (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im then (p : ℝ) else 0)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [psiMod_prime hp]
    split_ifs <;> ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_product, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  have h2 : (∑ xy ∈ Finset.range p ×ˢ Finset.range p,
      if (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im then (p : ℝ) else 0) =
      (p : ℝ) * (((Finset.range p ×ˢ Finset.range p).filter
        (fun xy => (p : ℤ) ∣ (w * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h2, hcard_zero, sub_self]

private lemma sum_psiMod_prime_prod_zmod {p : ℕ} (hp : Nat.Prime p) {w₁ w₂ : GaussianInt}
    (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
        psiMod p w₁ ⟨(x : ℤ), (y : ℤ)⟩ * psiMod p w₂ ⟨(x : ℤ), (y : ℤ)⟩) =
      if (p : ℤ) ∣ detIm w₁ w₂ then (p : ℝ) ^ 2 * ((p : ℝ) - 1) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hdet : (p : ℤ) ∣ detIm w₁ w₂
  · rw [ite_eq_left_iff.mpr (fun h => absurd hdet h)]
    have hiff : ∀ z : GaussianInt, (p : ℤ) ∣ (w₁ * z).im ↔ (p : ℤ) ∣ (w₂ * z).im := by
      have hnot1 : ¬ ((p : ℤ) ∣ w₁.re ∧ (p : ℤ) ∣ w₁.im) := by
        rintro ⟨hr, hi⟩
        have hd : p ∣ Int.gcd w₁.re w₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
        rw [hprim₁] at hd; exact hp.not_dvd_one hd
      have hnot2 : ¬ ((p : ℤ) ∣ w₂.re ∧ (p : ℤ) ∣ w₂.im) := by
        rintro ⟨hr, hi⟩
        have hd : p ∣ Int.gcd w₂.re w₂.im := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
        rw [hprim₂] at hd; exact hp.not_dvd_one hd
      have hdet_z : (w₁.im : ZMod p) * (w₂.re : ZMod p) = (w₁.re : ZMod p) * (w₂.im : ZMod p) := by
        have h0 : ((detIm w₁ w₂ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdet
        unfold detIm at h0; push_cast at h0; exact sub_eq_zero.mp h0
      obtain ⟨c, hc_ne, hc_re, hc_im⟩ : ∃ c : ZMod p, c ≠ 0 ∧
          (w₂.re : ZMod p) = c * (w₁.re : ZMod p) ∧ (w₂.im : ZMod p) = c * (w₁.im : ZMod p) := by
        by_cases hr1 : (w₁.re : ZMod p) = 0
        · have hi1 : (w₁.im : ZMod p) ≠ 0 := fun h0 => hnot1
            ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hr1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0⟩
          rw [hr1, zero_mul] at hdet_z
          have hr2 : (w₂.re : ZMod p) = 0 := (mul_eq_zero.mp hdet_z).resolve_left hi1
          have hi2 : (w₂.im : ZMod p) ≠ 0 := fun h0 => hnot2
            ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hr2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0⟩
          refine ⟨(w₂.im : ZMod p) * (w₁.im : ZMod p)⁻¹, mul_ne_zero hi2 (inv_ne_zero hi1), ?_, ?_⟩
          · rw [hr1, hr2, mul_zero]
          · rw [mul_assoc, inv_mul_cancel₀ hi1, mul_one]
        · have hr2 : (w₂.re : ZMod p) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hdet_z
            have hi2 : (w₂.im : ZMod p) = 0 := (mul_eq_zero.mp hdet_z.symm).resolve_left hr1
            exact hnot2 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0,
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi2⟩
          refine ⟨(w₂.re : ZMod p) * (w₁.re : ZMod p)⁻¹, mul_ne_zero hr2 (inv_ne_zero hr1), ?_, ?_⟩
          · rw [mul_assoc, inv_mul_cancel₀ hr1, mul_one]
          · calc (w₂.im : ZMod p) = (w₁.re : ZMod p) * (w₂.im : ZMod p) * (w₁.re : ZMod p)⁻¹ := by
                    rw [mul_comm (w₁.re : ZMod p), mul_assoc, mul_inv_cancel₀ hr1, mul_one]
              _ = (w₁.im : ZMod p) * (w₂.re : ZMod p) * (w₁.re : ZMod p)⁻¹ := by rw [← hdet_z]
              _ = (w₂.re : ZMod p) * (w₁.re : ZMod p)⁻¹ * (w₁.im : ZMod p) := by ring
      intro z
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [gmul_im, Int.cast_add, Int.cast_mul, hc_re, hc_im]
      have hfac : c * (w₁.re : ZMod p) * (z.im : ZMod p) + c * (w₁.im : ZMod p) * (z.re : ZMod p) =
          c * ((w₁.re : ZMod p) * (z.im : ZMod p) + (w₁.im : ZMod p) * (z.re : ZMod p)) := by ring
      rw [hfac, mul_eq_zero]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left hc_ne⟩
    have hsq : ∀ x y : ℕ, psiMod p w₁ ⟨(x : ℤ), (y : ℤ)⟩ * psiMod p w₂ ⟨(x : ℤ), (y : ℤ)⟩ =
        (2 - (p : ℝ)) * psiMod p w₁ ⟨(x : ℤ), (y : ℤ)⟩ + ((p : ℝ) - 1) := by
      intro x y
      rw [psiMod_prime hp, psiMod_prime hp]
      by_cases h1 : (p : ℤ) ∣ (w₁ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd ((hiff _).mp h1) h)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h (mt (hiff _).mpr h1))]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_psiMod_prime_zmod hp hprim₁, mul_zero, zero_add]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hdet)]
    have hdet_ne : ((detIm w₁ w₂ : ℤ) : ZMod p) ≠ 0 :=
      fun h0 => hdet ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    have hcard_both : (((Finset.range p ×ˢ Finset.range p).filter (fun xy =>
        (p : ℤ) ∣ (w₁ * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im ∧
        (p : ℤ) ∣ (w₂ * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im)).card : ℝ) = 1 := by
      have hfilt : (Finset.range p ×ˢ Finset.range p).filter (fun xy =>
          (p : ℤ) ∣ (w₁ * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im ∧
          (p : ℤ) ∣ (w₂ * (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).im) = {(0, 0)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, h1, h2⟩
          have hz1 : ((w₁ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
          have hz2 : ((w₂ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
          simp only [gmul_im, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hz1 hz2
          have hdet_x : ((detIm w₁ w₂ : ℤ) : ZMod p) * (x : ZMod p) = 0 := by
            unfold detIm; push_cast
            linear_combination (w₂.re : ZMod p) * hz1 - (w₁.re : ZMod p) * hz2
          have hdet_y : ((detIm w₁ w₂ : ℤ) : ZMod p) * (y : ZMod p) = 0 := by
            unfold detIm; push_cast
            linear_combination (w₁.im : ZMod p) * hz2 - (w₂.im : ZMod p) * hz1
          have hx0 : (x : ZMod p) = 0 := (mul_eq_zero.mp hdet_x).resolve_left hdet_ne
          have hy0 : (y : ZMod p) = 0 := (mul_eq_zero.mp hdet_y).resolve_left hdet_ne
          have hxv : x = 0 := by have := congrArg ZMod.val hx0; simpa [ZMod.val_natCast_of_lt hx] using this
          have hyv : y = 0 := by have := congrArg ZMod.val hy0; simpa [ZMod.val_natCast_of_lt hy] using this
          exact ⟨hxv, hyv⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hp.pos, hp.pos⟩, by simp [gmul_im], by simp [gmul_im]⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    have hexp : ∀ x y : ℕ, psiMod p w₁ ⟨(x : ℤ), (y : ℤ)⟩ * psiMod p w₂ ⟨(x : ℤ), (y : ℤ)⟩ =
        psiMod p w₁ ⟨(x : ℤ), (y : ℤ)⟩ + psiMod p w₂ ⟨(x : ℤ), (y : ℤ)⟩ - 1 +
          (if (p : ℤ) ∣ (w₁ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im ∧
              (p : ℤ) ∣ (w₂ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im
            then (p : ℝ) ^ 2 else 0) := by
      intro x y
      rw [psiMod_prime hp, psiMod_prime hp]
      by_cases h1 : (p : ℤ) ∣ (w₁ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im <;>
      by_cases h2 : (p : ℤ) ∣ (w₂ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2⟩ h)]; ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2),
          ite_eq_right_iff.mpr (fun h => absurd h.2 h2)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_right_iff.mpr (fun h => absurd h.1 h1)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
          ite_eq_right_iff.mpr (fun h => absurd h.1 h1)]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_psiMod_prime_zmod hp hprim₁, sum_psiMod_prime_zmod hp hprim₂]
    have hconst : (∑ _x ∈ Finset.range p, ∑ _y ∈ Finset.range p, (1 : ℝ)) = (p : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
    have hboth : (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
        if (p : ℤ) ∣ (w₁ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im ∧
           (p : ℤ) ∣ (w₂ * (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)).im
        then (p : ℝ) ^ 2 else 0) = (p : ℝ) ^ 2 := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_both, one_mul]
    rw [hconst, hboth]; ring

private lemma crt_symm_mod_left {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (x₁ : ZMod a) (x₂ : ZMod b) :
    (a : ℤ) ∣ ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℤ) - (x₁.val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  set z := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hz : (ZMod.chineseRemainder hcop) z = (x₁, x₂) := (ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂)
  have h1 : (z.val : ZMod a) = x₁ := by
    have hnat : (ZMod.chineseRemainder hcop) (z.val : ZMod (a * b)) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val, hz] at hnat
    exact (Prod.mk.inj hnat).1.symm
  rw [h1, ZMod.natCast_zmod_val, sub_self]

private lemma crt_symm_mod_right {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (x₁ : ZMod a) (x₂ : ZMod b) :
    (b : ℤ) ∣ ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℤ) - (x₂.val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  set z := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hz : (ZMod.chineseRemainder hcop) z = (x₁, x₂) := (ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂)
  have h2 : (z.val : ZMod b) = x₂ := by
    have hnat : (ZMod.chineseRemainder hcop) (z.val : ZMod (a * b)) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val, hz] at hnat
    exact (Prod.mk.inj hnat).2.symm
  rw [h2, ZMod.natCast_zmod_val, sub_self]

/-- **Exact orthogonality of `psiMod g w z / φ(g)` over `z ∈ (ℤ / lcm(g₁, g₂) ℤ)²`**. -/
theorem psiMod_orthogonality_lcm {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hsq₁ : Squarefree g₁) (hsq₂ : Squarefree g₂)
    {w₁ w₂ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    let L := Nat.lcm g₁ g₂
    (1 / (L : ℝ) ^ 2) *
      (∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
        (psiMod g₁ w₁ ⟨(x : ℤ), (y : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ w₂ ⟨(x : ℤ), (y : ℤ)⟩ / (Nat.totient g₂ : ℝ))) =
      if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g₁ : ℝ) else 0 := by
  dsimp only
  set L := Nat.lcm g₁ g₂
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hL_sqf : Squarefree L := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hfac := Nat.factorization_lcm (by omega : g₁ ≠ 0) (by omega : g₂ ≠ 0)
    have h2le : 2 ≤ L.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (by simpa [sq] using hpp)
    have hmax : L.factorization p = max (g₁.factorization p) (g₂.factorization p) := by
      change (Nat.lcm g₁ g₂).factorization p = _; rw [hfac]; rfl
    rw [hmax] at h2le
    rcases le_max_iff.mp h2le with h1 | h2
    · exact hp.not_isUnit (hsq₁ p (by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr h1))
    · exact hp.not_isUnit (hsq₂ p (by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr h2))
  suffices hcore : ∀ (M : ℕ) (a b : ℕ), 1 ≤ M → Squarefree M → a ∣ M → b ∣ M →
      (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
        psiMod a w₁ ⟨(x : ℤ), (y : ℤ)⟩ * psiMod b w₂ ⟨(x : ℤ), (y : ℤ)⟩) =
      if a = b ∧ (a : ℤ) ∣ detIm w₁ w₂ then (M : ℝ) ^ 2 * (Nat.totient a : ℝ) else 0 by
    have hraw := hcore L g₁ g₂ hL_pos hL_sqf (Nat.dvd_lcm_left g₁ g₂) (Nat.dvd_lcm_right g₁ g₂)
    have hpull : (∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
        (psiMod g₁ w₁ ⟨(x : ℤ), (y : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ w₂ ⟨(x : ℤ), (y : ℤ)⟩ / (Nat.totient g₂ : ℝ))) =
        (∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
          psiMod g₁ w₁ ⟨(x : ℤ), (y : ℤ)⟩ * psiMod g₂ w₂ ⟨(x : ℤ), (y : ℤ)⟩) /
        ((Nat.totient g₁ : ℝ) * (Nat.totient g₂ : ℝ)) := by
      simp_rw [div_mul_div_comm, ← Finset.sum_div]
    rw [hpull, hraw]
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have hphi1_ne : (Nat.totient g₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    split_ifs with hc
    · rcases hc with ⟨rfl, _⟩; field_simp [hL_ne, hphi1_ne]
    · simp
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro a b hM_pos hM_sqf haM hbM
    by_cases hM1 : M = 1
    · subst hM1
      have ha1 : a = 1 := Nat.dvd_one.mp haM
      have hb1 : b = 1 := Nat.dvd_one.mp hbM
      subst ha1; subst hb1; simp [psiMod_one]
    · obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hM1
      set M' := M / p
      have hMM' : M = p * M' := (Nat.mul_div_cancel' hpM).symm
      have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd (by omega) hpM) hp.pos
      have hnot_pM' : ¬ p ∣ M' := fun h => hp.not_isUnit (hM_sqf p (by rw [hMM']; exact mul_dvd_mul_left p h))
      have hcop_pM' : Nat.Coprime p M' := hp.coprime_iff_not_dvd.mpr hnot_pM'
      have hM'_sqf : Squarefree M' := hM_sqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hMM'⟩
      have hM'_lt : M' < M := by
        calc M' = 1 * M' := (one_mul M').symm
          _ < p * M' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = M := hMM'.symm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero M' := ⟨by omega⟩
      have : NeZero (p * M') := ⟨mul_ne_zero hp.ne_zero (by omega)⟩
      set a₁ := Nat.gcd a p
      set a₂ := Nat.gcd a M'
      set b₁ := Nat.gcd b p
      set b₂ := Nat.gcd b M'
      have ha_split : a = a₁ * a₂ ∧ a₁ ∣ p ∧ a₂ ∣ M' ∧ Nat.Coprime a₁ a₂ := by
        have hcop : Nat.Coprime a₁ a₂ :=
          (hcop_pM'.coprime_dvd_left (Nat.gcd_dvd_right a p)).coprime_dvd_right (Nat.gcd_dvd_right a M')
        have heq : a = a₁ * a₂ := by
          apply Nat.dvd_antisymm
          · have h1 : a ∣ a₁ * M' := by
              have h2 : a ∣ Nat.gcd (a * M') (p * M') := Nat.dvd_gcd (dvd_mul_right a M') (hMM' ▸ haM)
              rwa [Nat.gcd_mul_right] at h2
            have h2 : a ∣ Nat.gcd (a₁ * a) (a₁ * M') := Nat.dvd_gcd (dvd_mul_left a a₁) h1
            rwa [Nat.gcd_mul_left] at h2
          · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a p) (Nat.gcd_dvd_left a M')
        exact ⟨heq, Nat.gcd_dvd_right a p, Nat.gcd_dvd_right a M', hcop⟩
      have hb_split : b = b₁ * b₂ ∧ b₁ ∣ p ∧ b₂ ∣ M' ∧ Nat.Coprime b₁ b₂ := by
        have hcop : Nat.Coprime b₁ b₂ :=
          (hcop_pM'.coprime_dvd_left (Nat.gcd_dvd_right b p)).coprime_dvd_right (Nat.gcd_dvd_right b M')
        have heq : b = b₁ * b₂ := by
          apply Nat.dvd_antisymm
          · have h1 : b ∣ b₁ * M' := by
              have h2 : b ∣ Nat.gcd (b * M') (p * M') := Nat.dvd_gcd (dvd_mul_right b M') (hMM' ▸ hbM)
              rwa [Nat.gcd_mul_right] at h2
            have h2 : b ∣ Nat.gcd (b₁ * b) (b₁ * M') := Nat.dvd_gcd (dvd_mul_left b b₁) h1
            rwa [Nat.gcd_mul_left] at h2
          · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left b p) (Nat.gcd_dvd_left b M')
        exact ⟨heq, Nat.gcd_dvd_right b p, Nat.gcd_dvd_right b M', hcop⟩
      rw [hMM']
      have hper : ∀ x₁ x₂ y₁ y₂ : ℕ, ((p * M' : ℕ) : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ)) →
          ((p * M' : ℕ) : ℤ) ∣ ((y₁ : ℤ) - (y₂ : ℤ)) →
          psiMod a w₁ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ * psiMod b w₂ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ =
          psiMod a w₁ ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ * psiMod b w₂ ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ := by
        intro x₁ x₂ y₁ y₂ hx hy
        rw [psiMod_mod_congr (z₁ := ⟨(x₁ : ℤ), (y₁ : ℤ)⟩) (z₂ := ⟨(x₂ : ℤ), (y₂ : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr (hMM' ▸ haM)) hx)
              (dvd_trans (Int.natCast_dvd_natCast.mpr (hMM' ▸ haM)) hy),
            psiMod_mod_congr (z₁ := ⟨(x₁ : ℤ), (y₁ : ℤ)⟩) (z₂ := ⟨(x₂ : ℤ), (y₂ : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr (hMM' ▸ hbM)) hx)
              (dvd_trans (Int.natCast_dvd_natCast.mpr (hMM' ▸ hbM)) hy)]
      rw [sum_range_eq_sum_zmod (N := p * M') _]
      have hinner : ∀ x : ZMod (p * M'),
          (∑ y ∈ Finset.range (p * M'), psiMod a w₁ ⟨(x.val : ℤ), (y : ℤ)⟩ * psiMod b w₂ ⟨(x.val : ℤ), (y : ℤ)⟩) =
          ∑ y : ZMod (p * M'), psiMod a w₁ ⟨(x.val : ℤ), (y.val : ℤ)⟩ * psiMod b w₂ ⟨(x.val : ℤ), (y.val : ℤ)⟩ :=
        fun x => sum_range_eq_sum_zmod (N := p * M') _
      simp_rw [hinner]
      rw [sum_zmod_mul_crt hcop_pM']
      simp_rw [sum_zmod_mul_crt hcop_pM']
      have hfac : ∀ (x₁ y₁ : ZMod p) (x₂ y₂ : ZMod M'),
          psiMod a w₁ ⟨(((ZMod.chineseRemainder hcop_pM').symm (x₁, x₂)).val : ℤ),
                       (((ZMod.chineseRemainder hcop_pM').symm (y₁, y₂)).val : ℤ)⟩ *
          psiMod b w₂ ⟨(((ZMod.chineseRemainder hcop_pM').symm (x₁, x₂)).val : ℤ),
                       (((ZMod.chineseRemainder hcop_pM').symm (y₁, y₂)).val : ℤ)⟩ =
          (psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) *
          (psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩) := by
        intro x₁ y₁ x₂ y₂
        rw [ha_split.1, hb_split.1, psiMod_mul_of_coprime ha_split.2.2.2, psiMod_mul_of_coprime hb_split.2.2.2]
        have hxL := crt_symm_mod_left hcop_pM' x₁ x₂
        have hyL := crt_symm_mod_left hcop_pM' y₁ y₂
        have hxR := crt_symm_mod_right hcop_pM' x₁ x₂
        have hyR := crt_symm_mod_right hcop_pM' y₁ y₂
        set zx : ℤ := (((ZMod.chineseRemainder hcop_pM').symm (x₁, x₂)).val : ℤ)
        set zy : ℤ := (((ZMod.chineseRemainder hcop_pM').symm (y₁, y₂)).val : ℤ)
        rw [psiMod_mod_congr (z₁ := ⟨zx, zy⟩) (z₂ := ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr ha_split.2.1) hxL)
              (dvd_trans (Int.natCast_dvd_natCast.mpr ha_split.2.1) hyL),
            psiMod_mod_congr (z₁ := ⟨zx, zy⟩) (z₂ := ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr hb_split.2.1) hxL)
              (dvd_trans (Int.natCast_dvd_natCast.mpr hb_split.2.1) hyL),
            psiMod_mod_congr (z₁ := ⟨zx, zy⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr ha_split.2.2.1) hxR)
              (dvd_trans (Int.natCast_dvd_natCast.mpr ha_split.2.2.1) hyR),
            psiMod_mod_congr (z₁ := ⟨zx, zy⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
              (dvd_trans (Int.natCast_dvd_natCast.mpr hb_split.2.2.1) hxR)
              (dvd_trans (Int.natCast_dvd_natCast.mpr hb_split.2.2.1) hyR)]
        ring
      simp_rw [hfac]
      have hsep : (∑ x₁ : ZMod p, ∑ x₂ : ZMod M', ∑ y₁ : ZMod p, ∑ y₂ : ZMod M',
          (psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) *
          (psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)) =
          (∑ x₁ : ZMod p, ∑ y₁ : ZMod p,
            psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) *
          (∑ x₂ : ZMod M', ∑ y₂ : ZMod M',
            psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩) := by
        calc _ = ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod M', ∑ y₂ : ZMod M',
                  (psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) *
                  (psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x₁ : ZMod p, ∑ y₁ : ZMod p,
                (psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) *
                (∑ x₂ : ZMod M', ∑ y₂ : ZMod M',
                  psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                simp_rw [← Finset.mul_sum]
          _ = _ := by simp_rw [← Finset.sum_mul]
      rw [hsep]
      have hback1 : (∑ x₁ : ZMod p, ∑ y₁ : ZMod p,
          psiMod a₁ w₁ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁.val : ℤ), (y₁.val : ℤ)⟩) =
          ∑ x₁ ∈ Finset.range p, ∑ y₁ ∈ Finset.range p,
            psiMod a₁ w₁ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ := by
        symm
        rw [sum_range_eq_sum_zmod (N := p) _]
        refine Finset.sum_congr rfl fun x _ => sum_range_eq_sum_zmod (N := p) _
      have hback2 : (∑ x₂ : ZMod M', ∑ y₂ : ZMod M',
          psiMod a₂ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩) =
          ∑ x₂ ∈ Finset.range M', ∑ y₂ ∈ Finset.range M',
            psiMod a₂ w₁ ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ * psiMod b₂ w₂ ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ := by
        symm
        rw [sum_range_eq_sum_zmod (N := M') _]
        refine Finset.sum_congr rfl fun x _ => sum_range_eq_sum_zmod (N := M') _
      rw [hback1, hback2, ih M' hM'_lt a₂ b₂ hM'_pos hM'_sqf ha_split.2.2.1 hb_split.2.2.1]
      have hS1_eval : (∑ x₁ ∈ Finset.range p, ∑ y₁ ∈ Finset.range p,
          psiMod a₁ w₁ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ * psiMod b₁ w₂ ⟨(x₁ : ℤ), (y₁ : ℤ)⟩) =
          if a₁ = b₁ ∧ (a₁ : ℤ) ∣ detIm w₁ w₂ then (p : ℝ) ^ 2 * (Nat.totient a₁ : ℝ) else 0 := by
        rcases (Nat.dvd_prime hp).mp ha_split.2.1 with ha1 | ha1 <;>
        rcases (Nat.dvd_prime hp).mp hb_split.2.1 with hb1 | hb1
        · rw [ha1, hb1]; simp only [psiMod_one, mul_one, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Nat.cast_one, one_dvd, and_self, ↓reduceIte, Nat.totient_one]; ring
        · rw [ha1, hb1]; simp only [psiMod_one, one_mul, sum_psiMod_prime_zmod hp hprim₂]
          rw [ite_eq_right_iff.mpr (fun h => absurd h.1.symm hp.ne_one)]
        · rw [ha1, hb1]; simp only [psiMod_one, mul_one, sum_psiMod_prime_zmod hp hprim₁]
          rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hp.ne_one)]
        · rw [ha1, hb1, sum_psiMod_prime_prod_zmod hp hprim₁ hprim₂, Nat.totient_prime hp,
            Nat.cast_sub hp.one_lt.le, Nat.cast_one]; simp
      rw [hS1_eval]
      have hcond_iff : (a₁ = b₁ ∧ (a₁ : ℤ) ∣ detIm w₁ w₂) ∧ (a₂ = b₂ ∧ (a₂ : ℤ) ∣ detIm w₁ w₂) ↔
          a = b ∧ (a : ℤ) ∣ detIm w₁ w₂ := by
        constructor
        · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
          refine ⟨by rw [ha_split.1, hb_split.1, h1, h2], ?_⟩
          rw [ha_split.1, Nat.cast_mul]
          exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using ha_split.2.2.2)).mul_dvd hd1 hd2
        · rintro ⟨rfl, hd⟩
          exact ⟨⟨rfl, dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a p)) hd⟩,
            ⟨rfl, dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a M')) hd⟩⟩
      by_cases h1 : a₁ = b₁ ∧ (a₁ : ℤ) ∣ detIm w₁ w₂ <;>
      by_cases h2 : a₂ = b₂ ∧ (a₂ : ℤ) ∣ detIm w₁ w₂
      · have hboth := hcond_iff.mp ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_left_iff.mpr (fun h => absurd hboth h), ha_split.1, Nat.totient_mul ha_split.2.2.2]
        push_cast; ring
      · have hnot : ¬ (a = b ∧ (a : ℤ) ∣ detIm w₁ w₂) := fun h => h2 (hcond_iff.mpr h).2
        simp [h1, h2, hnot]
      · have hnot : ¬ (a = b ∧ (a : ℤ) ∣ detIm w₁ w₂) := fun h => h1 (hcond_iff.mpr h).1
        simp [h1, h2, hnot]
      · have hnot : ¬ (a = b ∧ (a : ℤ) ∣ detIm w₁ w₂) := fun h => h1 (hcond_iff.mpr h).1
        simp [h1, h2, hnot]

/-- **Exact cross-term average of `psiMod g w₁`** along `z₀ + 2 t · star w₂`:
when `Im(w₂ * z₀) = b₂²` with `gcd(b₂, g) = 1` and `g` is odd squarefree,
`(1 / g) * ∑_{t < g} psiMod g w₁ (z₀ + 2 t · star w₂) = 1` if `g ∣ detIm w₁ w₂`, else `0`. -/
theorem psiMod_cross_avg {g : ℕ} (hg : 1 ≤ g) (hodd : Odd g) (hsqf : Squarefree g)
    {w₁ w₂ z₀ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂)
    {b₂ : ℕ} (hcop_b : Nat.Coprime b₂ g) (him : (w₂ * z₀).im = (b₂ : ℤ) ^ 2) :
    (1 / (g : ℝ)) *
      (∑ t ∈ Finset.range g, psiMod g w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)) =
      if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0 := by
  have him_shift : ∀ t : ℕ, (w₁ * (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)).im =
      (w₁ * z₀).im + 2 * (t : ℤ) * detIm w₁ w₂ := by
    intro t
    unfold detIm
    simp
    ring
  suffices hsum : ∀ (m : ℕ), 1 ≤ m → Odd m → Squarefree m → Nat.Coprime b₂ m →
      (∑ t ∈ Finset.range m, psiMod m w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)) =
      if (m : ℤ) ∣ detIm w₁ w₂ then (m : ℝ) else 0 by
    rw [hsum g hg hodd hsqf hcop_b]
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    split_ifs <;> simp [hg_ne]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hodd_m hsqf_m hcop_m
    by_cases hm1 : m = 1
    · subst hm1; simp [psiMod_one]
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      set m' := m / p
      have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm).symm
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
      have hodd_p : Odd p := hodd_m.of_dvd_nat hpm
      have hodd_m' : Odd m' := hodd_m.of_dvd_nat ⟨p, by rw [mul_comm]; exact hmm'⟩
      have hnot_pm' : ¬ p ∣ m' := fun h => hp.not_isUnit (hsqf_m p (by rw [hmm']; exact mul_dvd_mul_left p h))
      have hcop_pm' : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hnot_pm'
      have hsqf_m' : Squarefree m' := hsqf_m.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hmm'⟩
      have hcop_bp : Nat.Coprime b₂ p := hcop_m.coprime_dvd_right hpm
      have hcop_bm' : Nat.Coprime b₂ m' := hcop_m.coprime_dvd_right ⟨p, by rw [mul_comm]; exact hmm'⟩
      have hm'_lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < p * m' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = m := hmm'.symm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m' := ⟨by omega⟩
      have : NeZero (p * m') := ⟨mul_ne_zero hp.ne_zero (by omega)⟩
      have hper_shift : ∀ {N : ℕ} (u v : ℕ), (N : ℤ) ∣ ((u : ℤ) - (v : ℤ)) →
          psiMod N w₁ (z₀ + (⟨2 * (u : ℤ), 0⟩ : GaussianInt) * star w₂) =
          psiMod N w₁ (z₀ + (⟨2 * (v : ℤ), 0⟩ : GaussianInt) * star w₂) := by
        intro N u v huv
        apply psiMod_mod_congr
        · have : (z₀ + (⟨2 * (u : ℤ), 0⟩ : GaussianInt) * star w₂).re -
              (z₀ + (⟨2 * (v : ℤ), 0⟩ : GaussianInt) * star w₂).re = 2 * ((u : ℤ) - (v : ℤ)) * w₂.re := by
            simp; ring
          rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv 2) _
        · have : (z₀ + (⟨2 * (u : ℤ), 0⟩ : GaussianInt) * star w₂).im -
              (z₀ + (⟨2 * (v : ℤ), 0⟩ : GaussianInt) * star w₂).im = -(2 * ((u : ℤ) - (v : ℤ)) * w₂.im) := by
            simp; ring
          rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv 2) _)
      rw [hmm', sum_range_eq_sum_zmod (N := p * m') _, sum_zmod_mul_crt hcop_pm']
      have hfac : ∀ (t₁ : ZMod p) (t₂ : ZMod m'),
          psiMod (p * m') w₁ (z₀ + (⟨2 * (((ZMod.chineseRemainder hcop_pm').symm (t₁, t₂)).val : ℤ), 0⟩ : GaussianInt) * star w₂) =
          psiMod p w₁ (z₀ + (⟨2 * (t₁.val : ℤ), 0⟩ : GaussianInt) * star w₂) *
          psiMod m' w₁ (z₀ + (⟨2 * (t₂.val : ℤ), 0⟩ : GaussianInt) * star w₂) := by
        intro t₁ t₂
        rw [psiMod_mul_of_coprime hcop_pm',
          hper_shift _ _ (crt_symm_mod_left hcop_pm' t₁ t₂),
          hper_shift _ _ (crt_symm_mod_right hcop_pm' t₁ t₂)]
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← sum_range_eq_sum_zmod (N := p) (fun t => psiMod p w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)),
        ← sum_range_eq_sum_zmod (N := m') (fun t => psiMod m' w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)),
        ih m' hm'_lt hm'_pos hodd_m' hsqf_m' hcop_bm']
      have hSp : (∑ t ∈ Finset.range p, psiMod p w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)) =
          if (p : ℤ) ∣ detIm w₁ w₂ then (p : ℝ) else 0 := by
        have : Fact p.Prime := ⟨hp⟩
        by_cases hpd : (p : ℤ) ∣ detIm w₁ w₂
        · rw [ite_eq_left_iff.mpr (fun h => absurd hpd h)]
          have hnot_z0 : ¬ ((p : ℤ) ∣ (w₁ * z₀).im) := by
            intro hd1
            have hnot1 : ¬ ((p : ℤ) ∣ w₁.re ∧ (p : ℤ) ∣ w₁.im) := by
              rintro ⟨hr, hi⟩
              have hd : p ∣ Int.gcd w₁.re w₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
              rw [hprim₁] at hd; exact hp.not_dvd_one hd
            have hdet_z : (w₁.im : ZMod p) * (w₂.re : ZMod p) = (w₁.re : ZMod p) * (w₂.im : ZMod p) := by
              have h0 : ((detIm w₁ w₂ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
              unfold detIm at h0; push_cast at h0; exact sub_eq_zero.mp h0
            have hz1 : ((w₁ * z₀).im : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1
            have hz2 : ((w₂ * z₀).im : ZMod p) = 0 := by
              by_cases hr1 : (w₁.re : ZMod p) = 0
              · have hi1 : (w₁.im : ZMod p) ≠ 0 := fun h0 => hnot1
                  ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hr1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0⟩
                rw [hr1, zero_mul] at hdet_z
                have hr2 : (w₂.re : ZMod p) = 0 := (mul_eq_zero.mp hdet_z).resolve_left hi1
                simp only [gmul_im, Int.cast_add, Int.cast_mul, hr1, hr2, zero_mul, zero_add] at hz1 ⊢
                have hzr : (z₀.re : ZMod p) = 0 := (mul_eq_zero.mp hz1).resolve_left hi1
                rw [hzr, mul_zero]
              · simp only [gmul_im, Int.cast_add, Int.cast_mul] at hz1 ⊢
                have hmul : (w₁.re : ZMod p) * ((w₂.re : ZMod p) * (z₀.im : ZMod p) + (w₂.im : ZMod p) * (z₀.re : ZMod p)) = 0 := by
                  calc _ = (w₂.re : ZMod p) * ((w₁.re : ZMod p) * (z₀.im : ZMod p) + (w₁.im : ZMod p) * (z₀.re : ZMod p)) +
                            ((w₁.re : ZMod p) * (w₂.im : ZMod p) - (w₁.im : ZMod p) * (w₂.re : ZMod p)) * (z₀.re : ZMod p) := by ring
                    _ = 0 := by rw [hz1, hdet_z, sub_self]; ring
                exact (mul_eq_zero.mp hmul).resolve_left hr1
            rw [him] at hz2
            have hp_b2 : (p : ℤ) ∣ (b₂ : ℤ) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz2
            have hp_b : p ∣ b₂ := hp.dvd_of_dvd_pow (Int.natCast_dvd.mp (by simpa using hp_b2))
            exact hp.not_dvd_one (hcop_bp.gcd_eq_one ▸ Nat.dvd_gcd hp_b dvd_rfl)
          have hall : ∀ t ∈ Finset.range p,
              psiMod p w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂) = 1 := by
            intro t _
            rw [psiMod_prime hp, him_shift t]
            apply ite_eq_right_iff.mpr
            intro hd
            exfalso; apply hnot_z0
            have : (w₁ * z₀).im = ((w₁ * z₀).im + 2 * (t : ℤ) * detIm w₁ w₂) - 2 * (t : ℤ) * detIm w₁ w₂ := by ring
            rw [this]; exact dvd_sub hd (dvd_mul_of_dvd_right hpd _)
          rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hpd)]
          have h2det_ne : ((2 * detIm w₁ w₂ : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have h2p : (2 : ZMod p) ≠ 0 := by
              intro h20
              have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
              have hle2 := Nat.le_of_dvd (by norm_num) this
              have hge2 := hp.two_le
              rcases hodd_p with ⟨k, hk⟩; omega
            have hdp : ((detIm w₁ w₂ : ℤ) : ZMod p) ≠ 0 :=
              fun h => hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
            push_cast at h0
            exact mul_ne_zero h2p hdp h0
          set t₀ := (-((w₁ * z₀).im : ZMod p) * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹).val
          have ht₀_lt : t₀ < p := ZMod.val_lt _
          have huniq : ∀ t ∈ Finset.range p,
              ((p : ℤ) ∣ (w₁ * (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)).im) ↔ t = t₀ := by
            intro t ht
            rw [him_shift t, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have ht_lt : t < p := Finset.mem_range.mp ht
            constructor
            · intro hz
              have h1 : ((2 * detIm w₁ w₂ : ℤ) : ZMod p) * (t : ZMod p) = -((w₁ * z₀).im : ZMod p) := by
                push_cast at hz ⊢; linear_combination hz
              have h2 : (t : ZMod p) = -((w₁ * z₀).im : ZMod p) * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹ := by
                calc (t : ZMod p) = ((2 * detIm w₁ w₂ : ℤ) : ZMod p) * (t : ZMod p) * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹ := by
                        rw [mul_comm ((2 * detIm w₁ w₂ : ℤ) : ZMod p), mul_assoc, mul_inv_cancel₀ h2det_ne, mul_one]
                  _ = _ := by rw [h1]
              dsimp only [t₀]; rw [← h2, ZMod.val_natCast_of_lt ht_lt]
            · rintro rfl
              push_cast
              have ht0_z : (t₀ : ZMod p) = -((w₁ * z₀).im : ZMod p) * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹ :=
                ZMod.natCast_zmod_val _
              rw [ht0_z]
              have hcalc : (2 : ZMod p) * (-((w₁ * z₀).im : ZMod p) * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹) *
                  ((detIm w₁ w₂ : ℤ) : ZMod p) = -((w₁ * z₀).im : ZMod p) := by
                have h2d : (2 : ZMod p) * ((detIm w₁ w₂ : ℤ) : ZMod p) = ((2 * detIm w₁ w₂ : ℤ) : ZMod p) := by
                  push_cast; ring
                calc _ = -((w₁ * z₀).im : ZMod p) * (((2 * detIm w₁ w₂ : ℤ) : ZMod p)⁻¹ * ((2 * detIm w₁ w₂ : ℤ) : ZMod p)) := by
                        rw [← h2d]; ring
                  _ = -((w₁ * z₀).im : ZMod p) := by rw [inv_mul_cancel₀ h2det_ne, mul_one]
              rw [hcalc, add_neg_cancel]
          have hrew : (∑ t ∈ Finset.range p, psiMod p w₁ (z₀ + (⟨2 * (t : ℤ), 0⟩ : GaussianInt) * star w₂)) =
              ∑ t ∈ Finset.range p, (1 - if t = t₀ then (p : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [psiMod_prime hp]
            by_cases hteq : t = t₀
            · rw [ite_eq_left_iff.mpr (fun h => absurd ((huniq t ht).mpr hteq) h),
                ite_eq_left_iff.mpr (fun h => absurd hteq h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h (mt (huniq t ht).mp hteq)),
                ite_eq_right_iff.mpr (fun h => absurd h hteq), sub_zero]
          rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mpr ht₀_lt) h),
            sub_self]
      rw [hSp]
      have hdvd_iff : ((p : ℤ) ∣ detIm w₁ w₂ ∧ (m' : ℤ) ∣ detIm w₁ w₂) ↔ ((p * m' : ℕ) : ℤ) ∣ detIm w₁ w₂ := by
        rw [Nat.cast_mul]
        exact ⟨fun ⟨h1, h2⟩ => (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_pm')).mul_dvd h1 h2,
          fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
      by_cases h1 : (p : ℤ) ∣ detIm w₁ w₂ <;> by_cases h2 : (m' : ℤ) ∣ detIm w₁ w₂
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_left_iff.mpr (fun h => absurd (hdvd_iff.mp ⟨h1, h2⟩) h), Nat.cast_mul]
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2),
          ite_eq_right_iff.mpr (fun h => absurd (hdvd_iff.mpr h).2 h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_right_iff.mpr (fun h => absurd (hdvd_iff.mpr h).1 h1), zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
          ite_eq_right_iff.mpr (fun h => absurd (hdvd_iff.mpr h).1 h1), zero_mul]

end PsiModOrthogonality

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
