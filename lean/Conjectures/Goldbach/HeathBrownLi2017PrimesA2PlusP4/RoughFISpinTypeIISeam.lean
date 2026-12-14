import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISeamCore

/-!
# Seam Range L² Bound for the 2D Jacobi Line Operator (Pod 4)

Closes the seam range `L^(99/100) ≤ D ≤ L^(101/100)` via:
1. Friedlander–Iwaniec (1998) Section 13 Principle of Enlarging Moduli (`d ↦ d * p^2`).
2. 2D Gauss lattice basis reduction on `Λ(p^2, t₀)` (`RoughFISpinTypeIISeamCore`).
3. Gaussian upper-bound smoothing + truncated Fourier inversion + square-box separation
   on `[-M', M']^2` + `seam_dyadic_jacobi_bilinear_le` + `primal_jacobi_line_l2_qls`.
4. Exports `primal_jacobi_line_l2_seam_HBLi` and `seam_dyadic_key_offdiag_le`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 1: Projective Equivalence Partition, Sign Cancellation & Squarefree Detection -/

/-- Projective congruence `Q ∣ z2Det p₁ p₂` is transitive on primitive vectors in `ℤ²`. -/
lemma z2Det_dvd_trans_of_prim {Q : ℕ} {p₁ p₂ p₃ : ℤ × ℤ}
    (hprim₂ : Int.gcd p₂.1 p₂.2 = 1)
    (h12 : (Q : ℤ) ∣ z2Det p₁ p₂) (h23 : (Q : ℤ) ∣ z2Det p₂ p₃) :
    (Q : ℤ) ∣ z2Det p₁ p₃ := by
  have hid1 : p₂.1 * z2Det p₁ p₃ = p₃.1 * z2Det p₁ p₂ + p₁.1 * z2Det p₂ p₃ := by
    unfold z2Det; ring
  have hid2 : p₂.2 * z2Det p₁ p₃ = p₃.2 * z2Det p₁ p₂ + p₁.2 * z2Det p₂ p₃ := by
    unfold z2Det; ring
  have hd1 : (Q : ℤ) ∣ p₂.1 * z2Det p₁ p₃ := by
    rw [hid1]; exact dvd_add (dvd_mul_of_dvd_right h12 _) (dvd_mul_of_dvd_right h23 _)
  have hd2 : (Q : ℤ) ∣ p₂.2 * z2Det p₁ p₃ := by
    rw [hid2]; exact dvd_add (dvd_mul_of_dvd_right h12 _) (dvd_mul_of_dvd_right h23 _)
  have hbez := Int.gcd_eq_gcd_ab p₂.1 p₂.2
  rw [hprim₂, Nat.cast_one] at hbez
  have hlin : z2Det p₁ p₃ = Int.gcdA p₂.1 p₂.2 * (p₂.1 * z2Det p₁ p₃) +
      Int.gcdB p₂.1 p₂.2 * (p₂.2 * z2Det p₁ p₃) := by
    calc z2Det p₁ p₃ = 1 * z2Det p₁ p₃ := (one_mul _).symm
      _ = (p₂.1 * Int.gcdA p₂.1 p₂.2 + p₂.2 * Int.gcdB p₂.1 p₂.2) * z2Det p₁ p₃ := by rw [← hbez]
      _ = _ := by ring
  rw [hlin]
  exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)

/-- Zero-loss equivalence partition of a primitive finset `S ⊆ ℤ²` by `Q ∣ z2Det p₁ p₂`. -/
theorem seam_det_equiv_partition (Q : ℕ) (S : Finset (ℤ × ℤ))
    (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1) :
    ∃ classes : Finset (Finset (ℤ × ℤ)),
      (∀ C ∈ classes, C ⊆ S) ∧
      (∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (classes.biUnion id = S) ∧
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, (Q : ℤ) ∣ z2Det p₁ p₂ ↔ ∃ C ∈ classes, p₁ ∈ C ∧ p₂ ∈ C) := by
  let cls (p : ℤ × ℤ) : Finset (ℤ × ℤ) := S.filter (fun q => (Q : ℤ) ∣ z2Det p q)
  set classes : Finset (Finset (ℤ × ℤ)) := S.image cls
  have hmem_self : ∀ p ∈ S, p ∈ cls p := fun p hp =>
    Finset.mem_filter.mpr ⟨hp, by unfold z2Det; rw [mul_comm p.1, sub_self]; exact dvd_zero _⟩
  have hcls_eq : ∀ p ∈ S, ∀ q ∈ S, (Q : ℤ) ∣ z2Det p q → cls p = cls q := by
    intro p hp q hq hpq
    ext x
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hpx⟩
      refine ⟨hx, z2Det_dvd_trans_of_prim (hprim p hp) ?_ hpx⟩
      have : z2Det q p = -z2Det p q := by unfold z2Det; ring
      rw [this]; exact dvd_neg.mpr hpq
    · rintro ⟨hx, hqx⟩
      exact ⟨hx, z2Det_dvd_trans_of_prim (hprim q hq) hpq hqx⟩
  refine ⟨classes, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
    exact Finset.filter_subset _ _
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨p₂, hp₂, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hxS : x ∈ S := (Finset.mem_filter.mp hx₁).1
    have h1 := hcls_eq p₁ hp₁ x hxS (Finset.mem_filter.mp hx₁).2
    have h2 := hcls_eq p₂ hp₂ x hxS (Finset.mem_filter.mp hx₂).2
    exact hne (h1.trans h2.symm)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, classes, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1
    · intro hx; exact ⟨cls x, ⟨x, hx, rfl⟩, hmem_self x hx⟩
  · intro p₁ hp₁ p₂ hp₂
    constructor
    · intro hd
      exact ⟨cls p₁, Finset.mem_image_of_mem cls hp₁, hmem_self p₁ hp₁,
        Finset.mem_filter.mpr ⟨hp₂, hd⟩⟩
    · rintro ⟨C, hC, h1, h2⟩
      rcases Finset.mem_image.mp hC with ⟨p₀, hp₀, rfl⟩
      have h01 := (Finset.mem_filter.mp h1).2
      have h02 := (Finset.mem_filter.mp h2).2
      have h10 : (Q : ℤ) ∣ z2Det p₁ p₀ := by
        have : z2Det p₁ p₀ = -z2Det p₀ p₁ := by unfold z2Det; ring
        rw [this]; exact dvd_neg.mpr h01
      exact z2Det_dvd_trans_of_prim (hprim p₀ hp₀) h10 h02

/-- When `z₁.1 % 4 = z₂.1 % 4` and `(0 < z₁.1) = (0 < z₂.1)` (both odd), and `g` is odd dividing both,
the `d`-dependent factors in `jacobiSym_seam_pair_flip` cancel identically to `+1`. -/
lemma seam_sign_d_cancel {a₁ a₂ : ℤ} {g d : ℕ}
    (ha1_odd : Odd a₁.natAbs) (ha2_odd : Odd a₂.natAbs)
    (hg_odd : Odd g) (_hd_odd : Odd d)
    (hg1 : (g : ℤ) ∣ a₁) (hg2 : (g : ℤ) ∣ a₂)
    (hmod4 : a₁ % 4 = a₂ % 4) (hsgn : (0 < a₁) ↔ (0 < a₂)) :
    let a₁' := a₁ / (g : ℤ)
    let a₂' := a₂ / (g : ℤ)
    (jacobiSym (intSign a₁') d * (if a₁'.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
    (jacobiSym (intSign a₂') d * (if a₂'.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) = 1 := by
  dsimp only
  have hg_pos : (0 : ℤ) < (g : ℤ) := by rcases hg_odd with ⟨k, hk⟩; omega
  have h1_mul : (g : ℤ) * (a₁ / (g : ℤ)) = a₁ := Int.mul_ediv_cancel' hg1
  have h2_mul : (g : ℤ) * (a₂ / (g : ℤ)) = a₂ := Int.mul_ediv_cancel' hg2
  have ha1_ne0 : a₁ ≠ 0 := by intro h0; rw [h0] at ha1_odd; simp at ha1_odd
  have ha2_ne0 : a₂ ≠ 0 := by intro h0; rw [h0] at ha2_odd; simp at ha2_odd
  have ha1'_ne0 : a₁ / (g : ℤ) ≠ 0 := by intro h0; rw [h0, mul_zero] at h1_mul; exact ha1_ne0 h1_mul.symm
  have ha2'_ne0 : a₂ / (g : ℤ) ≠ 0 := by intro h0; rw [h0, mul_zero] at h2_mul; exact ha2_ne0 h2_mul.symm
  have hsgn' : intSign (a₁ / (g : ℤ)) = intSign (a₂ / (g : ℤ)) := by
    unfold intSign
    have hiff1 : 0 ≤ a₁ / (g : ℤ) ↔ 0 < a₁ := by
      constructor
      · intro h; have : 0 < a₁ / (g : ℤ) := lt_of_le_of_ne h (Ne.symm ha1'_ne0); nlinarith
      · intro h; by_contra hlt; push Not at hlt; nlinarith
    have hiff2 : 0 ≤ a₂ / (g : ℤ) ↔ 0 < a₂ := by
      constructor
      · intro h; have : 0 < a₂ / (g : ℤ) := lt_of_le_of_ne h (Ne.symm ha2'_ne0); nlinarith
      · intro h; by_contra hlt; push Not at hlt; nlinarith
    have hiff : 0 ≤ a₁ / (g : ℤ) ↔ 0 ≤ a₂ / (g : ℤ) := hiff1.trans (hsgn.trans hiff2.symm)
    by_cases h : 0 ≤ a₁ / (g : ℤ)
    · simp [h, hiff.mp h]
    · simp [h, show ¬ 0 ≤ a₂ / (g : ℤ) from fun h2 => h (hiff.mpr h2)]
  have hmod4' : (a₁ / (g : ℤ)).natAbs % 4 = (a₂ / (g : ℤ)).natAbs % 4 := by
    have h1 : (g : ℤ) * (a₁ / (g : ℤ) - a₂ / (g : ℤ)) = a₁ - a₂ := by linarith
    have h4_sub : (4 : ℤ) ∣ (a₁ - a₂) := by omega
    have hcop : IsCoprime (4 : ℤ) (g : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
      exact (Nat.coprime_two_left.mpr hg_odd).pow_left 2
    have h4_diff : (4 : ℤ) ∣ (a₁ / (g : ℤ) - a₂ / (g : ℤ)) := by
      rw [← h1] at h4_sub
      exact hcop.dvd_of_dvd_mul_left h4_sub
    have hsame_sign : (0 ≤ a₁ / (g : ℤ) ∧ 0 ≤ a₂ / (g : ℤ)) ∨ (a₁ / (g : ℤ) < 0 ∧ a₂ / (g : ℤ) < 0) := by
      unfold intSign at hsgn'
      by_cases h1p : 0 ≤ a₁ / (g : ℤ) <;> by_cases h2p : 0 ≤ a₂ / (g : ℤ)
      · exact Or.inl ⟨h1p, h2p⟩
      · simp [h1p, h2p] at hsgn'
      · simp [h1p, h2p] at hsgn'
      · exact Or.inr ⟨by omega, by omega⟩
    rcases h4_diff with ⟨t, ht⟩
    rcases hsame_sign with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
    · have hna1 : ((a₁ / (g : ℤ)).natAbs : ℤ) = a₁ / (g : ℤ) := Int.natAbs_of_nonneg hp1
      have hna2 : ((a₂ / (g : ℤ)).natAbs : ℤ) = a₂ / (g : ℤ) := Int.natAbs_of_nonneg hp2
      omega
    · have hna1 : ((a₁ / (g : ℤ)).natAbs : ℤ) = -(a₁ / (g : ℤ)) := by
        linarith [Int.ofNat_natAbs_of_nonpos hn1.le]
      have hna2 : ((a₂ / (g : ℤ)).natAbs : ℤ) = -(a₂ / (g : ℤ)) := by
        linarith [Int.ofNat_natAbs_of_nonpos hn2.le]
      omega
  have hjs_sq : jacobiSym (intSign (a₁ / (g : ℤ))) d ^ 2 = 1 := by
    rw [sq, ← jacobiSym.mul_left, ← sq, intSign_sq, jacobiSym.one_left]
  rw [← hsgn', hmod4']
  have hite_sq : (if (a₂ / (g : ℤ)).natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hrew : (jacobiSym (intSign (a₁ / (g : ℤ))) d *
      (if (a₂ / (g : ℤ)).natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
      (jacobiSym (intSign (a₁ / (g : ℤ))) d *
      (if (a₂ / (g : ℤ)).natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) =
      jacobiSym (intSign (a₁ / (g : ℤ))) d ^ 2 *
      (if (a₂ / (g : ℤ)).natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) ^ 2 := by ring
  rw [hrew, hjs_sq, hite_sq, mul_one]

private lemma sum_divisors_moebius_int {s : ℕ} (hs : 1 ≤ s) :
    (∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℤ)) = if s = 1 then 1 else 0 := by
  have h1 := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) s
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : (∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℤ)) =
      ∑ x ∈ s.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) x.2 := by
    refine Finset.sum_bij (fun d _ => (d, s / d)) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), by omega⟩
    · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
    · rintro ⟨a, b⟩ hab
      rw [Nat.mem_divisorsAntidiagonal] at hab
      have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hab; omega)
      refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hab.1.symm⟩, by omega⟩, ?_⟩
      ext
      · rfl
      · show s / a = b; rw [← hab.1]; exact Nat.mul_div_cancel_left b ha_pos
    · intro d hd
      have hd_dvd : d ∣ s := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hdiv_pos : 0 < s / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
  exact h2.trans h1

/-- Exact Möbius squarefree indicator `∑_{k^2 ∣ m} μ(k) = 1_{Squarefree m}` for `m ≥ 1`. -/
lemma sum_moebius_sq_divisors_seam {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ m.divisors.filter (fun k => k ^ 2 ∣ m), (ArithmeticFunction.moebius k : ℂ)) =
      if Squarefree m then 1 else 0 := by
  set s : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hs_pos : 1 ≤ s := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hs_fac_eq : ∀ p : ℕ, s.factorization p = m.factorization p / 2 := by
    intro p
    dsimp only [s]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
      Finset.sum_apply']
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hz : q.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp h).symm)
        rw [hz, mul_zero]
      · intro hnp; exact absurd hp hnp
    · have hm0 : m.factorization p = 0 := by
        by_contra hnz; exact hp (Finsupp.mem_support_iff.mpr hnz)
      rw [hm0, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hz : q.factorization p = 0 := by
        by_cases hp_pr : Nat.Prime p
        · have hqp : q ≠ p := fun h => hp (h ▸ hq)
          exact Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp h).symm)
        · exact Nat.factorization_eq_zero_of_not_prime q hp_pr
      rw [hz, mul_zero]
  have hfilt : m.divisors.filter (fun k => k ^ 2 ∣ m) = s.divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hk2⟩
      refine ⟨?_, by omega⟩
      have hk_ne0 : k ≠ 0 := by intro h0; subst h0; simp at hk2; omega
      rw [← Nat.factorization_le_iff_dvd hk_ne0 (by omega)]
      intro p
      have h2 : 2 * k.factorization p ≤ m.factorization p := by
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk_ne0) (by omega)).mpr hk2 p
        simpa [Nat.factorization_pow] using hle
      rw [hs_fac_eq p]; omega
    · rintro ⟨hks, _⟩
      have hs2_dvd : s ^ 2 ∣ m := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)]
        intro p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hs_fac_eq p]; omega
      have hk2 : k ^ 2 ∣ m := dvd_trans (pow_dvd_pow_of_dvd hks 2) hs2_dvd
      exact ⟨⟨dvd_trans (dvd_pow_self k two_ne_zero) hk2, by omega⟩, hk2⟩
  rw [hfilt]
  have hs_iff : s = 1 ↔ Squarefree m := by
    constructor
    · intro hs1
      rw [Nat.squarefree_iff_factorization_le_one (by omega)]
      intro p
      have h := hs_fac_eq p
      rw [hs1, Nat.factorization_one, Finsupp.zero_apply] at h; omega
    · intro hsqf
      have hle1 := (Nat.squarefree_iff_factorization_le_one (by omega)).mp hsqf
      dsimp only [s]
      refine Finset.prod_eq_one fun p _ => ?_
      have : m.factorization p / 2 = 0 := by have := hle1 p; omega
      rw [this, pow_zero]
  have hcast : (∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℂ)) =
      ((∑ k ∈ s.divisors, (ArithmeticFunction.moebius k : ℤ) : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, sum_divisors_moebius_int hs_pos]
  by_cases h : s = 1
  · simp [h, hs_iff.mp h]
  · simp [h, show ¬ Squarefree m from fun h2 => h (hs_iff.mpr h2)]

/-- Exact Möbius coprimality indicator `∑_{ℓ ∣ gcd g m} μ(ℓ) = 1_{Coprime g m}` for `g ≥ 1, m ≥ 1`. -/
lemma sum_moebius_coprime_seam {g m : ℕ} (hg : 1 ≤ g) (_hm : 1 ≤ m) :
    (∑ ℓ ∈ g.divisors.filter (fun ℓ => ℓ ∣ m), (ArithmeticFunction.moebius ℓ : ℂ)) =
      if Nat.Coprime g m then 1 else 0 := by
  have hfilt : g.divisors.filter (fun ℓ => ℓ ∣ m) = (Nat.gcd g m).divisors := by
    ext ℓ
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hg_pos : Nat.gcd g m ≠ 0 := by
      have := Nat.gcd_pos_of_pos_left m (by omega : 0 < g); omega
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hg_pos⟩
    · rintro ⟨h, _⟩; exact ⟨⟨dvd_trans h (Nat.gcd_dvd_left g m), by omega⟩, dvd_trans h (Nat.gcd_dvd_right g m)⟩
  rw [hfilt]
  set d := Nat.gcd g m
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left m (by omega : 0 < g)
  have hcast : (∑ ℓ ∈ d.divisors, (ArithmeticFunction.moebius ℓ : ℂ)) =
      ((∑ ℓ ∈ d.divisors, (ArithmeticFunction.moebius ℓ : ℤ) : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, sum_divisors_moebius_int hd_pos]
  by_cases h : d = 1
  · have hcop : Nat.Coprime g m := Nat.coprime_iff_gcd_eq_one.mpr h
    simp [h, hcop]
  · have hncop : ¬ Nat.Coprime g m := fun hc => h (Nat.coprime_iff_gcd_eq_one.mp hc)
    simp [h, hncop]

/-- Upper-bound smoothing of the dyadic L² Jacobi line sum by `2 * exp(-(log(d/D))^2)` on
all odd squarefree `d ≤ 2 * L^2` with `p ∤ d`. -/
lemma seam_good_t0_gaussian_upper {L D T_τ p : ℕ} (hD : 1 ≤ D) (hD_le : 2 * D ≤ 2 * L ^ 2)
    {B : Finset (ℤ × ℤ)} (_hB : B ⊆ boxPrimOdd L) (α : ℤ × ℤ → ℂ) :
    (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d),
      ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      2 * ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d),
        Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) *
        ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
  have hsub : (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d) ⊆
      (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_dyad, hnd⟩
    rcases Finset.mem_filter.mp hd_dyad with ⟨hd_sqf, _, _⟩
    have hmem := mem_oddSqf_iff.mp hd_sqf
    exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hmem.1, by omega, hmem.2.2⟩, hnd⟩
  have hterm_le : ∀ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d),
      (∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      2 * Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) *
      (∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) := by
    intro d hd
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hd_dyad := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    have hd_lo : D ≤ d := hd_dyad.2.1
    have hd_hi : d ≤ 2 * D := (mem_oddSqf_iff.mp hd_dyad.1).2.1.trans (Nat.sub_le _ _)
    have hratio_ge1 : (1 : ℝ) ≤ (d : ℝ) / (D : ℝ) := (one_le_div hD_pos).mpr (by exact_mod_cast hd_lo)
    have hratio_le2 : (d : ℝ) / (D : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr (by exact_mod_cast hd_hi)
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) / (D : ℝ)) := Real.log_nonneg hratio_ge1
    have hlog_le : Real.log ((d : ℝ) / (D : ℝ)) ≤ Real.log 2 := Real.log_le_log (by linarith) hratio_le2
    have hsq_le : (Real.log ((d : ℝ) / (D : ℝ))) ^ 2 ≤ (1 : ℝ) / 2 := by
      have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      have h3 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (by simpa [one_div] using h2)
      exact h3.trans h1
    have hcoeff : (1 : ℝ) ≤ 2 * Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) := by linarith
    have hS_nn : 0 ≤ ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  calc _ ≤ ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d),
          2 * (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) *
            ∑ t ∈ Finset.range d,
              ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) :=
        Finset.sum_le_sum fun d hd => (hterm_le d hd).trans_eq (by ring)
    _ ≤ ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d),
          2 * (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) *
            ∑ t ∈ Finset.range d,
              ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ### Section 2: Complex Power MVT Approximation & Square-Box Fourier QLS Bound -/

/-- Elementary MVT Lipschitz bound for `x ↦ x^(I * ξ)` on `x > 0`:
`‖(a : ℂ)^(I * ξ) - (b : ℂ)^(I * ξ)‖ ≤ |ξ| * |a - b| / min a b`. -/
lemma norm_cpow_I_sub_le {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log a : ℂ)) -
     Complex.exp (Complex.I * (ξ : ℂ) * (Real.log b : ℂ))‖ ≤
      |ξ| * |a - b| / min a b := by
  have hexp_lip : ∀ θ₁ θ₂ : ℝ, ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have h1 : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1, norm_mul]
    have hn2 : ‖Complex.exp (Complex.I * (θ₂ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hn2, one_mul]
    have hreal : Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1 =
        (Real.cos (θ₁ - θ₂) - 1 : ℝ) + Complex.I * (Real.sin (θ₁ - θ₂) : ℝ) := by
      rw [mul_comm, Complex.exp_mul_I]; simp; ring
    have hnorm_sq : ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖ ^ 2 =
        (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
      rw [hreal, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul]
      have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
        have hsq := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
        rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
        linarith
      have hsin : Real.sin (θ₁ - θ₂) = 2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) := by
        have := Real.sin_two_mul ((θ₁ - θ₂) / 2)
        rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
        exact this
      have hsq := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      rw [hcos, hsin]
      nlinarith
    have hle_sin : |2 * Real.sin ((θ₁ - θ₂) / 2)| ≤ |θ₁ - θ₂| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith
    have hnorm_eq : ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖ = |2 * Real.sin ((θ₁ - θ₂) / 2)| := by
      have hnn := norm_nonneg (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1)
      nlinarith [sq_abs (2 * Real.sin ((θ₁ - θ₂) / 2)), abs_nonneg (2 * Real.sin ((θ₁ - θ₂) / 2))]
    rw [hnorm_eq]; exact hle_sin
  have hcast1 : Complex.I * (ξ : ℂ) * (Real.log a : ℂ) = Complex.I * ((ξ * Real.log a : ℝ) : ℂ) := by
    push_cast; ring
  have hcast2 : Complex.I * (ξ : ℂ) * (Real.log b : ℂ) = Complex.I * ((ξ * Real.log b : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast1, hcast2]
  refine (hexp_lip (ξ * Real.log a) (ξ * Real.log b)).trans ?_
  rw [← mul_sub, abs_mul]
  have hlog_lip : |Real.log a - Real.log b| ≤ |a - b| / min a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, ← Real.log_div hb.ne' ha.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have h2 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
      linarith
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)),
        abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha.ne' hb.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      have h2 : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
      linarith
  calc |ξ| * |Real.log a - Real.log b| ≤ |ξ| * (|a - b| / min a b) :=
        mul_le_mul_of_nonneg_left hlog_lip (abs_nonneg ξ)
    _ = |ξ| * |a - b| / min a b := by ring

set_option maxHeartbeats 800000 in
/-- Square-box approximation of `exp(I * ξ * log |z2Det p₁ p₂|)` inside a pair of squares
`B₁, B₂ ⊆ [-M, M]^2` of side at most `s_b`, when `Δ_min ≤ |z2Det p₁ p₂|` on `B₁ × B₂`:
pulls `|z2Det|^(I * ξ)` out as a constant of norm `1` plus an explicit Lipschitz error,
then applies `seam_det_equiv_partition` and `seam_dyadic_jacobi_bilinear_le`. -/
theorem seam_square_box_fourier_qls_le {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R T_τ D₀ Q_det g s_b Δ_min : ℕ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * R)
    (hg : 1 ≤ g) (hΔ : 1 ≤ Δ_min)
    (v₁ v₂ : ℤ × ℤ)
    {B₁ B₂ : Finset (ℤ × ℤ)}
    (hB₁_box : B₁ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hB₂_box : B₂ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hB₁_diam : ∀ p q, p ∈ B₁ → q ∈ B₁ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hB₂_diam : ∀ p q, p ∈ B₂ → q ∈ B₂ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hB₁_prim : ∀ p ∈ B₁, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hB₂_prim : ∀ p ∈ B₂, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hB_det_ge : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, Δ_min ≤ (z2Det p₁ p₂).natAbs)
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ r, ‖w r‖ ≤ 1) (ξ : ℝ) :
    let Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
    let L_f := 2 * M + 2
    let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
        ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
      if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0‖ ≤
      B_tot * Real.sqrt ((B₁.card : ℝ) * (B₂.card : ℝ)) +
      (4 * |ξ| * (M : ℝ) * (s_b : ℝ) / (Δ_min : ℝ)) *
        ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
  dsimp only
  set Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  set L_f := 2 * M + 2
  set K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
  set M_qls : ℝ := (D₀ : ℝ) +
    4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
  set B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
  have hB_nn : 0 ≤ B_tot := by positivity
  by_cases hne : B₁.Nonempty ∧ B₂.Nonempty
  · rcases hne with ⟨⟨p1_0, hp1_0⟩, ⟨p2_0, hp2_0⟩⟩
    set c₀ : ℂ := Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p1_0 p2_0).natAbs : ℝ) : ℂ))
    have hc₀_norm : ‖c₀‖ = 1 := by
      dsimp only [c₀]
      rw [Complex.norm_exp]
      have hre : (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p1_0 p2_0).natAbs : ℝ) : ℂ)).re = 0 := by
        have : Complex.I * (ξ : ℂ) * (Real.log ((z2Det p1_0 p2_0).natAbs : ℝ) : ℂ) =
            Complex.I * ((ξ * Real.log ((z2Det p1_0 p2_0).natAbs : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [this]; simp
      rw [hre, Real.exp_zero]
    -- Split into constant `c₀` part + Lipschitz error part
    have hsplit :
        (∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) =
        c₀ * (∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) +
        (∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
            (Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) - c₀) *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Part 1: Constant-phase part via `seam_det_equiv_partition` + `seam_dyadic_jacobi_bilinear_le`
      rw [norm_mul, hc₀_norm, one_mul]
      set S_all := B₁ ∪ B₂
      have hS_prim : ∀ p ∈ S_all, Int.gcd p.1 p.2 = 1 := fun p hp => by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact (hB₁_prim p h1).1
        · exact (hB₂_prim p h2).1
      obtain ⟨classes, hC_sub, hC_disj, hC_union, hC_iff⟩ := seam_det_equiv_partition Q_det S_all hS_prim
      have hpart_eq :
          (∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
            if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
              β₁ p₁ * β₂ p₂ *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0) =
          ∑ C ∈ classes, ∑ p₁ ∈ B₁ ∩ C, ∑ p₂ ∈ B₂ ∩ C,
            β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ) := by
        have hdisj1 : (classes : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun C => B₁ ∩ C) := by
          intro C₁ hC₁ C₂ hC₂ hne
          change Disjoint (B₁ ∩ C₁) (B₁ ∩ C₂)
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hC_disj C₁ hC₁ C₂ hC₂ hne)
        have hB1_eq : B₁ = classes.biUnion (fun C => B₁ ∩ C) := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro hp
            have hpS : p ∈ classes.biUnion id := by rw [hC_union]; exact Finset.mem_union_left _ hp
            rcases Finset.mem_biUnion.mp hpS with ⟨C, hC, hpC⟩
            exact ⟨C, hC, hp, hpC⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        conv_lhs => rw [hB1_eq, Finset.sum_biUnion hdisj1]
        refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hp₁B : p₁ ∈ B₁ := (Finset.mem_inter.mp hp₁).1
        have hp₁C : p₁ ∈ C := (Finset.mem_inter.mp hp₁).2
        have hfilt_eq : B₂.filter (fun p₂ => (Q_det : ℤ) ∣ z2Det p₁ p₂) = B₂ ∩ C := by
          ext p₂
          simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hp₂B, hd⟩
            obtain ⟨C', hC', h1', h2'⟩ := (hC_iff p₁ (Finset.mem_union_left _ hp₁B) p₂ (Finset.mem_union_right _ hp₂B)).mp hd
            have hCC' : C = C' := by
              by_contra hne
              exact Finset.disjoint_left.mp (hC_disj C hC C' hC' hne) hp₁C h1'
            exact ⟨hp₂B, hCC' ▸ h2'⟩
          · rintro ⟨hp₂B, hp₂C⟩
            exact ⟨hp₂B, (hC_iff p₁ (Finset.mem_union_left _ hp₁B) p₂ (Finset.mem_union_right _ hp₂B)).mpr ⟨C, hC, hp₁C, hp₂C⟩⟩
        rw [← Finset.sum_filter, hfilt_eq]
      rw [hpart_eq]
      refine (norm_sum_le _ _).trans ?_
      have hclass_bd : ∀ C ∈ classes,
          ‖∑ p₁ ∈ B₁ ∩ C, ∑ p₂ ∈ B₂ ∩ C,
            β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤
            B_tot * Real.sqrt (((B₁ ∩ C).card : ℝ) * ((B₂ ∩ C).card : ℝ)) := by
        intro C _
        exact seam_dyadic_jacobi_bilinear_le hC hε hPrimal hM hR hD₀ hD₀_le hg v₁ v₂
          (Finset.inter_subset_left.trans hB₁_box) (Finset.inter_subset_left.trans hB₂_box)
          (fun p hp => hB₁_prim p (Finset.mem_inter.mp hp).1)
          (fun p hp => hB₂_prim p (Finset.mem_inter.mp hp).1)
          hβ₁ hβ₂ hw
      refine (Finset.sum_le_sum hclass_bd).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hB_nn
      -- Cauchy–Schwarz on `∑_C √(|B₁ ∩ C| * |B₂ ∩ C|) ≤ √(|B₁| * |B₂|)`
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt classes
        (fun C => Real.sqrt ((B₁ ∩ C).card : ℝ)) (fun C => Real.sqrt ((B₂ ∩ C).card : ℝ))
      have hdisj1 : (classes : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun C => B₁ ∩ C) := by
        intro C₁ hC₁ C₂ hC₂ hne
        change Disjoint (B₁ ∩ C₁) (B₁ ∩ C₂)
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hC_disj C₁ hC₁ C₂ hC₂ hne)
      have hdisj2 : (classes : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun C => B₂ ∩ C) := by
        intro C₁ hC₁ C₂ hC₂ hne
        change Disjoint (B₂ ∩ C₁) (B₂ ∩ C₂)
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hC_disj C₁ hC₁ C₂ hC₂ hne)
      have hsum1 : ∑ C ∈ classes, (Real.sqrt ((B₁ ∩ C).card : ℝ)) ^ 2 = (B₁.card : ℝ) := by
        have h1 : ∀ C ∈ classes, (Real.sqrt ((B₁ ∩ C).card : ℝ)) ^ 2 = ((B₁ ∩ C).card : ℝ) :=
          fun C _ => Real.sq_sqrt (Nat.cast_nonneg _)
        rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← Finset.card_biUnion hdisj1]
        congr 2; ext p; simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          have hpS : p ∈ classes.biUnion id := by rw [hC_union]; exact Finset.mem_union_left _ hp
          rcases Finset.mem_biUnion.mp hpS with ⟨C, hC, hpC⟩
          exact ⟨C, hC, hp, hpC⟩
      have hsum2 : ∑ C ∈ classes, (Real.sqrt ((B₂ ∩ C).card : ℝ)) ^ 2 = (B₂.card : ℝ) := by
        have h1 : ∀ C ∈ classes, (Real.sqrt ((B₂ ∩ C).card : ℝ)) ^ 2 = ((B₂ ∩ C).card : ℝ) :=
          fun C _ => Real.sq_sqrt (Nat.cast_nonneg _)
        rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← Finset.card_biUnion hdisj2]
        congr 2; ext p; simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          have hpS : p ∈ classes.biUnion id := by rw [hC_union]; exact Finset.mem_union_right _ hp
          rcases Finset.mem_biUnion.mp hpS with ⟨C, hC, hpC⟩
          exact ⟨C, hC, hp, hpC⟩
      have hrew_sq : (∑ C ∈ classes, Real.sqrt (((B₁ ∩ C).card : ℝ) * ((B₂ ∩ C).card : ℝ))) =
          ∑ C ∈ classes, Real.sqrt ((B₁ ∩ C).card : ℝ) * Real.sqrt ((B₂ ∩ C).card : ℝ) :=
        Finset.sum_congr rfl fun C _ => Real.sqrt_mul (Nat.cast_nonneg _) _
      rw [hrew_sq]
      refine hcs.trans ?_
      rw [hsum1, hsum2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    · -- Part 2: Lipschitz error bound per pair `(p₁, p₂) ∈ B₁ × B₂`
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p₁ hp₁ => ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p₂ hp₂ => ?_
      split_ifs with hQ
      · have hdet_pos : (0 : ℝ) < ((z2Det p₁ p₂).natAbs : ℝ) := by
          have := hB_det_ge p₁ hp₁ p₂ hp₂; exact_mod_cast (by omega : 0 < (z2Det p₁ p₂).natAbs)
        have hdet0_pos : (0 : ℝ) < ((z2Det p1_0 p2_0).natAbs : ℝ) := by
          have := hB_det_ge p1_0 hp1_0 p2_0 hp2_0; exact_mod_cast (by omega : 0 < (z2Det p1_0 p2_0).natAbs)
        have hmin_ge : (Δ_min : ℝ) ≤ min ((z2Det p₁ p₂).natAbs : ℝ) ((z2Det p1_0 p2_0).natAbs : ℝ) :=
          le_min (by exact_mod_cast hB_det_ge p₁ hp₁ p₂ hp₂) (by exact_mod_cast hB_det_ge p1_0 hp1_0 p2_0 hp2_0)
        have hdiff_det : |((z2Det p₁ p₂).natAbs : ℝ) - ((z2Det p1_0 p2_0).natAbs : ℝ)| ≤ 4 * (M : ℝ) * (s_b : ℝ) := by
          have h1 : |((z2Det p₁ p₂).natAbs : ℝ) - ((z2Det p1_0 p2_0).natAbs : ℝ)| ≤
              |(z2Det p₁ p₂ : ℝ) - (z2Det p1_0 p2_0 : ℝ)| := by
            have ha : ((z2Det p₁ p₂).natAbs : ℝ) = |(z2Det p₁ p₂ : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            have hb : ((z2Det p1_0 p2_0).natAbs : ℝ) = |(z2Det p1_0 p2_0 : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [ha, hb]; exact abs_abs_sub_abs_le_abs_sub _ _
          have hid : (z2Det p₁ p₂ : ℝ) - (z2Det p1_0 p2_0 : ℝ) =
              ((p₁.1 : ℝ) - (p1_0.1 : ℝ)) * (p₂.2 : ℝ) + (p1_0.1 : ℝ) * ((p₂.2 : ℝ) - (p2_0.2 : ℝ)) -
              (((p₁.2 : ℝ) - (p1_0.2 : ℝ)) * (p₂.1 : ℝ) + (p1_0.2 : ℝ) * ((p₂.1 : ℝ) - (p2_0.1 : ℝ))) := by
            unfold z2Det; push_cast; ring
          have hb1 : |(p₁.1 : ℝ) - (p1_0.1 : ℝ)| ≤ (s_b : ℝ) := by
            have := (hB₁_diam p₁ p1_0 hp₁ hp1_0).1; exact_mod_cast this
          have hb2 : |(p₁.2 : ℝ) - (p1_0.2 : ℝ)| ≤ (s_b : ℝ) := by
            have := (hB₁_diam p₁ p1_0 hp₁ hp1_0).2; exact_mod_cast this
          have hb3 : |(p₂.1 : ℝ) - (p2_0.1 : ℝ)| ≤ (s_b : ℝ) := by
            have := (hB₂_diam p₂ p2_0 hp₂ hp2_0).1; exact_mod_cast this
          have hb4 : |(p₂.2 : ℝ) - (p2_0.2 : ℝ)| ≤ (s_b : ℝ) := by
            have := (hB₂_diam p₂ p2_0 hp₂ hp2_0).2; exact_mod_cast this
          have hm_coord : ∀ p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
              |(p.1 : ℝ)| ≤ (M : ℝ) ∧ |(p.2 : ℝ)| ≤ (M : ℝ) := fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            rcases Finset.mem_Icc.mp h1 with ⟨ha, hb⟩
            rcases Finset.mem_Icc.mp h2 with ⟨hc, hd⟩
            exact ⟨abs_le.mpr ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩,
                   abs_le.mpr ⟨by exact_mod_cast hc, by exact_mod_cast hd⟩⟩
          have hcm1 := hm_coord p1_0 (hB₁_box hp1_0)
          have hcm2 := hm_coord p₂ (hB₂_box hp₂)
          refine h1.trans ?_
          rw [hid]
          have htri : |((p₁.1 : ℝ) - (p1_0.1 : ℝ)) * (p₂.2 : ℝ) + (p1_0.1 : ℝ) * ((p₂.2 : ℝ) - (p2_0.2 : ℝ)) -
              (((p₁.2 : ℝ) - (p1_0.2 : ℝ)) * (p₂.1 : ℝ) + (p1_0.2 : ℝ) * ((p₂.1 : ℝ) - (p2_0.1 : ℝ)))| ≤
              |(p₁.1 : ℝ) - (p1_0.1 : ℝ)| * |(p₂.2 : ℝ)| + |(p1_0.1 : ℝ)| * |(p₂.2 : ℝ) - (p2_0.2 : ℝ)| +
              (|(p₁.2 : ℝ) - (p1_0.2 : ℝ)| * |(p₂.1 : ℝ)| + |(p1_0.2 : ℝ)| * |(p₂.1 : ℝ) - (p2_0.1 : ℝ)|) := by
            have h := (abs_sub _ _).trans (add_le_add
              (abs_add_le (((p₁.1 : ℝ) - (p1_0.1 : ℝ)) * (p₂.2 : ℝ)) ((p1_0.1 : ℝ) * ((p₂.2 : ℝ) - (p2_0.2 : ℝ))))
              (abs_add_le (((p₁.2 : ℝ) - (p1_0.2 : ℝ)) * (p₂.1 : ℝ)) ((p1_0.2 : ℝ) * ((p₂.1 : ℝ) - (p2_0.1 : ℝ)))))
            simpa only [abs_mul] using h
          have ht1 := mul_le_mul hb1 hcm2.2 (abs_nonneg _) (Nat.cast_nonneg _)
          have ht2 := mul_le_mul hcm1.1 hb4 (abs_nonneg _) (Nat.cast_nonneg _)
          have ht3 := mul_le_mul hb2 hcm2.1 (abs_nonneg _) (Nat.cast_nonneg _)
          have ht4 := mul_le_mul hcm1.2 hb3 (abs_nonneg _) (Nat.cast_nonneg _)
          linarith
        have hphase : ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) - c₀‖ ≤
            4 * |ξ| * (M : ℝ) * (s_b : ℝ) / (Δ_min : ℝ) := by
          refine (norm_cpow_I_sub_le hdet_pos hdet0_pos).trans ?_
          have hnum : |ξ| * |((z2Det p₁ p₂).natAbs : ℝ) - ((z2Det p1_0 p2_0).natAbs : ℝ)| ≤
              4 * |ξ| * (M : ℝ) * (s_b : ℝ) := by
            calc _ ≤ |ξ| * (4 * (M : ℝ) * (s_b : ℝ)) := mul_le_mul_of_nonneg_left hdiff_det (abs_nonneg ξ)
              _ = 4 * |ξ| * (M : ℝ) * (s_b : ℝ) := by ring
          exact div_le_div₀ (by positivity) hnum (by exact_mod_cast (by omega : 0 < Δ_min)) hmin_ge
        have hinner :
            ‖∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤ ((z2Det p₁ p₂).natAbs.divisors.card : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hsub_div : Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) ⊆
              (z2Det p₁ p₂).natAbs.divisors := by
            intro r hr
            have hd := (Finset.mem_filter.mp hr).2.1
            have hne0 : (z2Det p₁ p₂).natAbs ≠ 0 := by have := hB_det_ge p₁ hp₁ p₂ hp₂; omega
            exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd, hne0⟩
          have hterm : ∀ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              ‖w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤ 1 := by
            intro r _
            rw [norm_mul]
            have hj : ‖(jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤ 1 := by
              rcases jacobiSym.trichotomy (a' p₁ * a' p₂) r with h | h | h <;> rw [h] <;> norm_num
            have h1 := mul_le_mul (hw r) hj (norm_nonneg _) (by norm_num)
            linarith
          calc _ ≤ ∑ _r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs), (1 : ℝ) :=
                Finset.sum_le_sum hterm
            _ = ((Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs)).card : ℝ) := by simp
            _ ≤ ((z2Det p₁ p₂).natAbs.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_div
        rw [norm_mul, norm_mul, norm_mul]
        have hβ12 : ‖β₁ p₁‖ * ‖β₂ p₂‖ ≤ 1 := by
          have := mul_le_mul (hβ₁ p₁) (hβ₂ p₂) (norm_nonneg _) (by norm_num); linarith
        calc ‖β₁ p₁‖ * ‖β₂ p₂‖ *
              ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) - c₀‖ *
              ‖∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖
            ≤ 1 * (4 * |ξ| * (M : ℝ) * (s_b : ℝ) / (Δ_min : ℝ)) * ((z2Det p₁ p₂).natAbs.divisors.card : ℝ) :=
              mul_le_mul (mul_le_mul hβ12 hphase (norm_nonneg _) (by norm_num)) hinner (norm_nonneg _) (by positivity)
          _ = (4 * |ξ| * (M : ℝ) * (s_b : ℝ) / (Δ_min : ℝ)) * ((z2Det p₁ p₂).natAbs.divisors.card : ℝ) := by ring
      · simp
  · rw [not_and_or] at hne
    rcases hne with h1 | h2
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      simp only [h1, Finset.sum_empty, norm_zero, Finset.card_empty, Nat.cast_zero, zero_mul, Real.sqrt_zero,
        mul_zero, add_zero, le_refl]
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      simp only [h2, Finset.sum_empty, Finset.sum_const_zero, norm_zero, Finset.card_empty, Nat.cast_zero,
        mul_zero, Real.sqrt_zero, add_zero, le_refl]

/-! ### Section 3: Pre-Enlargement Tails (`p ∣ d`, `p ∣ a`, Bad `t₀`) and Bad-Pair Tails -/

/-- Upper bound `∑_{d ∈ oddSqf (2 L^2)} exp(-(log(d/D))^2) ≤ 10 * D` for `1 ≤ D`. -/
lemma sum_oddSqf_exp_neg_log_sq_le {N D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ oddSqf N, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2)) ≤ 10 * (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsub : oddSqf N ⊆ Finset.Icc 1 (8 * D) ∪ (Finset.Icc (8 * D + 1) N) := by
    intro d hd
    have hmem := mem_oddSqf_iff.mp hd
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  have hdisj : Disjoint (Finset.Icc 1 (8 * D)) (Finset.Icc (8 * D + 1) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [Finset.sum_union hdisj] at *
  have h1 : (∑ d ∈ Finset.Icc 1 (8 * D), Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2)) ≤ 8 * (D : ℝ) := by
    calc _ ≤ ∑ _d ∈ Finset.Icc 1 (8 * D), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (Real.log ((d : ℝ) / (D : ℝ)))]
      _ = ((Finset.Icc 1 (8 * D)).card : ℝ) := by simp
      _ = 8 * (D : ℝ) := by rw [Nat.card_Icc]; push_cast; ring
  have h2 : (∑ d ∈ Finset.Icc (8 * D + 1) N, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2)) ≤ 2 * (D : ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc (8 * D + 1) N,
        Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) ≤ ((D : ℝ) / (d : ℝ)) ^ 2 := by
      intro d hd
      have hd_ge : 8 * D + 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hrat : (8 : ℝ) ≤ (d : ℝ) / (D : ℝ) := (le_div_iff₀ hD_pos).mpr (by exact_mod_cast (by omega : 8 * D ≤ d))
      have hlog_ge2 : (2 : ℝ) ≤ Real.log ((d : ℝ) / (D : ℝ)) := by
        have he2 : Real.exp 2 ≤ 8 := by
          have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (he2.trans hrat)
      have hsq_ge : 2 * Real.log ((d : ℝ) / (D : ℝ)) ≤ (Real.log ((d : ℝ) / (D : ℝ))) ^ 2 := by nlinarith
      calc Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2)
          ≤ Real.exp (-(2 * Real.log ((d : ℝ) / (D : ℝ)))) := Real.exp_le_exp.mpr (by linarith)
        _ = ((d : ℝ) / (D : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_def_of_pos (div_pos hd_pos hD_pos)]; congr 1; ring
        _ = ((D : ℝ) / (d : ℝ)) ^ 2 := by
            rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
              Real.rpow_natCast, div_pow, inv_div, div_pow]
    refine (Finset.sum_le_sum hterm).trans ?_
    have htele : ∀ d ∈ Finset.Icc (8 * D + 1) N,
        ((D : ℝ) / (d : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 * ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) := by
      intro d hd
      have hd_ge : 8 * D + 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [div_pow, div_eq_mul_inv, show (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ) =
        1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) by
          rw [hcast]; field_simp [hd_pos.ne', (by linarith : (d : ℝ) - 1 ≠ 0)]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [one_div]
      exact inv_anti₀ (by positivity) (by rw [hcast]; nlinarith)
    refine (Finset.sum_le_sum htele).trans ?_
    rw [← Finset.mul_sum]
    have hsum_tele : ∀ k : ℕ,
        (∑ d ∈ Finset.Icc (8 * D + 1) (8 * D + k),
          ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ))) ≤ (1 : ℝ) / (8 * (D : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hEq : Finset.Icc (8 * D + 1) (8 * D + (k + 1)) =
            insert (8 * D + k + 1) (Finset.Icc (8 * D + 1) (8 * D + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hEq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hexact : ∀ m : ℕ,
            (∑ d ∈ Finset.Icc (8 * D + 1) (8 * D + m),
              ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ))) =
            (1 : ℝ) / ((8 * D : ℕ) : ℝ) - (1 : ℝ) / ((8 * D + m : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hE : Finset.Icc (8 * D + 1) (8 * D + (m + 1)) =
                insert (8 * D + m + 1) (Finset.Icc (8 * D + 1) (8 * D + m)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hE, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihm]
            have hsub : 8 * D + m + 1 - 1 = 8 * D + m := by omega
            have hadd : 8 * D + (m + 1) = 8 * D + m + 1 := by omega
            rw [hsub, hadd]; ring
        rw [hexact k]
        have hsub : 8 * D + k + 1 - 1 = 8 * D + k := by omega
        rw [hsub]
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((8 * D + k + 1 : ℕ) : ℝ) := by positivity
        have hcast8 : ((8 * D : ℕ) : ℝ) = 8 * (D : ℝ) := by push_cast; rfl
        rw [hcast8]; linarith
    by_cases hN : 8 * D + 1 ≤ N
    · have hNk : N = 8 * D + (N - 8 * D) := by omega
      rw [hNk]
      calc (D : ℝ) ^ 2 * _ ≤ (D : ℝ) ^ 2 * ((1 : ℝ) / (8 * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_tele (N - 8 * D)) (sq_nonneg _)
        _ = (D : ℝ) / 8 := by field_simp [hD_pos.ne']
        _ ≤ 2 * (D : ℝ) := by linarith
    · rw [Finset.Icc_eq_empty hN, Finset.sum_empty, mul_zero]; positivity
  linarith

/-- Generic divisor-weighted off-diagonal pair sum over `B ⊆ boxPrimOdd L` with `q ∣ z2Det z₁ z₂`:
at most `192 * L^4 / q` pairs times `M_τ`, where `M_τ` bounds `τ(|z2Det z₁ z₂|)`. -/
lemma sum_pairs_dvd_le_of_tau_cap {L q : ℕ} {M_τ : ℝ} (hL : 1 ≤ L) (hq : 1 ≤ q) (hMτ : 0 ≤ M_τ)
    {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L)
    (hτ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z2Det z₁ z₂ ≠ 0 → ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) ≤ M_τ) :
    (∑ z₁ ∈ B, ∑ z₂ ∈ B.filter (fun z₂ => z2Det z₁ z₂ ≠ 0 ∧ (q : ℤ) ∣ z2Det z₁ z₂),
        ((z2Det z₁ z₂).natAbs.divisors.card : ℝ)) ≤
      240 * (L : ℝ) ^ 4 * M_τ / (q : ℝ) := by
  have h1 : (∑ z₁ ∈ B, ∑ z₂ ∈ B.filter (fun z₂ => z2Det z₁ z₂ ≠ 0 ∧ (q : ℤ) ∣ z2Det z₁ z₂),
      ((z2Det z₁ z₂).natAbs.divisors.card : ℝ)) ≤
      M_τ * ((B ×ˢ B).filter (fun p => z2Det p.1 p.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det p.1 p.2)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun z₁ hz₁ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun z₂ hz₂ => ?_
    split_ifs with h
    · simpa using hτ z₁ hz₁ z₂ hz₂ h.1
    · simp
  refine h1.trans ?_
  -- Fiberwise partition by `k = (z2Det p.1 p.2).natAbs / q ∈ Icc 1 (2 * L^2 / q)`
  set S_q := (B ×ˢ B).filter (fun p => z2Det p.1 p.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det p.1 p.2)
  have hmaps : ∀ p ∈ S_q, (z2Det p.1 p.2).natAbs / q ∈ Finset.Icc 1 (2 * L ^ 2 / q) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpB, hne, hdvd⟩
    rcases Finset.mem_product.mp hpB with ⟨h1, h2⟩
    have hle := z2Det_natAbs_le_of_mem_boxPrimOdd (hB h1) (hB h2)
    have hq_dvd_na : q ∣ (z2Det p.1 p.2).natAbs := Int.natCast_dvd.mp hdvd
    have hpos_na : 0 < (z2Det p.1 p.2).natAbs := Int.natAbs_pos.mpr hne
    have hq_le_na : q ≤ (z2Det p.1 p.2).natAbs := Nat.le_of_dvd hpos_na hq_dvd_na
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hq_le_na hq, Nat.div_le_div_right hle⟩
  have hcard : S_q.card ≤ (2 * L ^ 2 / q) * (120 * L ^ 2) := by
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    calc _ ≤ ∑ _k ∈ Finset.Icc 1 (2 * L ^ 2 / q), (120 * L ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hsub : S_q.filter (fun p => (z2Det p.1 p.2).natAbs / q = k) ⊆
                (B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = k * q) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpS, hk_eq⟩
              rcases Finset.mem_filter.mp hpS with ⟨hpB, _, hdvd⟩
              have hq_dvd : q ∣ (z2Det p.1 p.2).natAbs := Int.natCast_dvd.mp hdvd
              exact Finset.mem_filter.mpr ⟨hpB, by rw [← hk_eq, Nat.div_mul_cancel hq_dvd]⟩
            exact (Finset.card_le_card hsub).trans (card_pairs_z2Det_eq_le hL hB)
      _ = (2 * L ^ 2 / q) * (120 * L ^ 2) := by rw [Finset.sum_const, Nat.card_Icc]; simp
  have hcardR : (S_q.card : ℝ) ≤ 240 * (L : ℝ) ^ 4 / (q : ℝ) := by
    have hdiv : ((2 * L ^ 2 / q : ℕ) : ℝ) ≤ (2 * (L : ℝ) ^ 2) / (q : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hq)]
      exact_mod_cast Nat.div_mul_le_self (2 * L ^ 2) q
    calc (S_q.card : ℝ) ≤ ((2 * L ^ 2 / q : ℕ) : ℝ) * (120 * (L : ℝ) ^ 2) := by exact_mod_cast hcard
      _ ≤ ((2 * (L : ℝ) ^ 2) / (q : ℝ)) * (120 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 240 * (L : ℝ) ^ 4 / (q : ℝ) := by ring
  calc M_τ * (S_q.card : ℝ) ≤ M_τ * (240 * (L : ℝ) ^ 4 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hcardR hMτ
    _ = 240 * (L : ℝ) ^ 4 * M_τ / (q : ℝ) := by ring

/-- Count of collinear pairs `(z₁, z₂) ∈ B × B` (`B ⊆ boxPrimOdd L`) with `z2Det z₁ z₂ = 0`:
since both vectors are primitive, `z₁ = z₂` or `z₁ = -z₂`, so at most `2 * B.card`. -/
lemma card_collinear_boxPrimOdd_le {L : ℕ} {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L) :
    ((B ×ˢ B).filter (fun p => z2Det p.1 p.2 = 0)).card ≤ 2 * B.card := by
  have h1 : ∀ z₁ ∈ B, (B.filter (fun z₂ => z2Det z₁ z₂ = 0)).card ≤ 2 := by
    intro z₁ hz₁
    have hsub : B.filter (fun z₂ => z2Det z₁ z₂ = 0) ⊆ ({z₁, (-z₁.1, -z₁.2)} : Finset (ℤ × ℤ)) := by
      intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, hdet0⟩
      have hpr1 : Int.gcd z₁.1 z₁.2 = 1 := (Finset.mem_filter.mp (hB hz₁)).2.1
      have hpr2 : Int.gcd z₂.1 z₂.2 = 1 := (Finset.mem_filter.mp (hB hz₂B)).2.1
      have hmul : z₁.1 * z₂.2 = z₁.2 * z₂.1 := by unfold z2Det at hdet0; linarith
      have hcop1 : IsCoprime z₁.1 z₁.2 := Int.isCoprime_iff_gcd_eq_one.mpr hpr1
      have hcop2 : IsCoprime z₂.1 z₂.2 := Int.isCoprime_iff_gcd_eq_one.mpr hpr2
      have hd12 : z₁.1 ∣ z₂.1 := hcop1.dvd_of_dvd_mul_left ⟨z₂.2, by linarith⟩
      have hd21 : z₂.1 ∣ z₁.1 := hcop2.dvd_of_dvd_mul_left ⟨z₁.2, by linarith⟩
      have hna : z₁.1.natAbs = z₂.1.natAbs :=
        Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hd12) (Int.natAbs_dvd_natAbs.mpr hd21)
      have ha1_ne0 : z₁.1 ≠ 0 := by
        have ho := (Finset.mem_filter.mp (hB hz₁)).2.2
        intro h0; rw [h0] at ho; simp at ho
      have hsign : z₂.1 = z₁.1 ∨ z₂.1 = -z₁.1 := Int.natAbs_eq_natAbs_iff.mp hna.symm
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hsign with he | hne
      · left
        have him : z₂.2 = z₁.2 := mul_left_cancel₀ ha1_ne0 (by rw [he] at hmul; linarith)
        exact Prod.ext he him
      · right
        have him : z₂.2 = -z₁.2 := mul_left_cancel₀ ha1_ne0 (by rw [hne] at hmul; linarith)
        exact Prod.ext hne him
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hfib : ((B ×ˢ B).filter (fun p => z2Det p.1 p.2 = 0)).card =
      ∑ z₁ ∈ B, (B.filter (fun z₂ => z2Det z₁ z₂ = 0)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfib]
  calc ∑ z₁ ∈ B, (B.filter (fun z₂ => z2Det z₁ z₂ = 0)).card
      ≤ ∑ _z₁ ∈ B, 2 := Finset.sum_le_sum h1
    _ = 2 * B.card := by simp [mul_comm]

/-- Elementary `p ∣ d` and `p ∣ a` pre-enlargement tail bound using ONLY `jacobi_line_l2_eq_pair_sum`
and `sum_pairs_dvd_le_of_tau_cap` (`≤ 36 * L^2 * D + 192 * L^4 * M_τ / p`). -/
lemma seam_l2_subset_dvd_bound {L D p : ℕ} {M_τ : ℝ} (hL : 1 ≤ L) (_hD : 1 ≤ D) (hp : 1 ≤ p) (hMτ : 0 ≤ M_τ)
    {Dsub : Finset ℕ} (hDsub_le : ∀ d ∈ Dsub, 1 ≤ d ∧ d ≤ 2 * D)
    {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L)
    (hdiv : ∀ d ∈ Dsub, ∀ z₁ ∈ B, ∀ z₂ ∈ B, (d : ℤ) ∣ z2Det z₁ z₂ → (p : ℤ) ∣ z2Det z₁ z₂)
    (hτ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z2Det z₁ z₂ ≠ 0 → ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) ≤ M_τ)
    (α : ℤ × ℤ → ℂ) (hα : ∀ z, ‖α z‖ ≤ 1) :
    (∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
      ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      36 * (L : ℝ) ^ 2 * (D : ℝ) + 240 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) := by
  -- Rewrite each `d`-term via `jacobi_line_l2_eq_pair_sum`, take norm, split `z2Det = 0` vs `z2Det ≠ 0`
  have hcast : ∀ d ∈ Dsub,
      ((∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ z₁ ∈ B, ∑ z₂ ∈ B,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 := by
    intro d hd
    have h := jacobi_line_l2_eq_pair_sum (hDsub_le d hd).1 B α
    simpa only [z2Det] using h
  have hnorm_sum :
      (∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
      ‖∑ d ∈ Dsub, ∑ z₁ ∈ B, ∑ z₂ ∈ B,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ := by
    have hnn : 0 ≤ ∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Complex.norm_of_nonneg hnn, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl hcast
  rw [hnorm_sum]
  -- Swap `d` inside `(z₁, z₂)` and bound each `(z₁, z₂)` by `# {d ∈ Dsub : d ∣ z2Det}`
  have hswap :
      (∑ d ∈ Dsub, ∑ z₁ ∈ B, ∑ z₂ ∈ B,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0) =
      ∑ z₁ ∈ B, ∑ z₂ ∈ B, ∑ d ∈ Dsub,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  have hpair_bd : ∀ z₁ ∈ B,
      ‖∑ z₂ ∈ B, ∑ d ∈ Dsub,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ ≤
      (∑ z₂ ∈ B.filter (fun z₂ => z2Det z₁ z₂ = 0), (2 * (D : ℝ))) +
      (∑ z₂ ∈ B.filter (fun z₂ => z2Det z₁ z₂ ≠ 0 ∧ (p : ℤ) ∣ z2Det z₁ z₂),
        ((z2Det z₁ z₂).natAbs.divisors.card : ℝ)) := by
    intro z₁ hz₁
    refine (norm_sum_le _ _).trans ?_
    have hsplit : ∀ z₂ ∈ B,
        ‖∑ d ∈ Dsub, if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ ≤
        (if z2Det z₁ z₂ = 0 then 2 * (D : ℝ) else 0) +
        (if z2Det z₁ z₂ ≠ 0 ∧ (p : ℤ) ∣ z2Det z₁ z₂ then ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) else 0) := by
      intro z₂ hz₂
      by_cases h0 : z2Det z₁ z₂ = 0
      · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
        refine (norm_sum_le _ _).trans ?_
        have hsub : Dsub ⊆ Finset.Icc 1 (2 * D) := fun d hd => Finset.mem_Icc.mpr (hDsub_le d hd)
        calc _ ≤ ∑ _d ∈ Dsub, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                split_ifs
                · rw [norm_mul, norm_mul, Complex.norm_conj]
                  have hj : ‖(jacobiSym (z₁.1 * z₂.1) d : ℂ)‖ ≤ 1 := by
                    rcases jacobiSym.trichotomy (z₁.1 * z₂.1) d with h | h | h <;> rw [h] <;> norm_num
                  have h12 : ‖α z₁‖ * ‖α z₂‖ ≤ 1 := by
                    have := mul_le_mul (hα z₁) (hα z₂) (norm_nonneg _) (by norm_num); linarith
                  have := mul_le_mul h12 hj (norm_nonneg _) (by norm_num); linarith
                · simp
          _ = (Dsub.card : ℝ) := by simp
          _ ≤ ((Finset.Icc 1 (2 * D)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = 2 * (D : ℝ) := by rw [Nat.card_Icc]; push_cast; ring
      · by_cases hpz : (p : ℤ) ∣ z2Det z₁ z₂
        · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, hpz, and_self, zero_add]
          refine (norm_sum_le _ _).trans ?_
          have hsub : Dsub.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z₁ z₂) ⊆ (z2Det z₁ z₂).natAbs.divisors := by
            intro d hd
            exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hd).2, Int.natAbs_ne_zero.mpr h0⟩
          calc _ ≤ ∑ d ∈ Dsub, if (d : ℤ) ∣ z2Det z₁ z₂ then (1 : ℝ) else 0 := Finset.sum_le_sum fun d _ => by
                  split_ifs
                  · rw [norm_mul, norm_mul, Complex.norm_conj]
                    have hj : ‖(jacobiSym (z₁.1 * z₂.1) d : ℂ)‖ ≤ 1 := by
                      rcases jacobiSym.trichotomy (z₁.1 * z₂.1) d with h | h | h <;> rw [h] <;> norm_num
                    have h12 : ‖α z₁‖ * ‖α z₂‖ ≤ 1 := by
                      have := mul_le_mul (hα z₁) (hα z₂) (norm_nonneg _) (by norm_num); linarith
                    have := mul_le_mul h12 hj (norm_nonneg _) (by norm_num); linarith
                  · simp
            _ = ((Dsub.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z₁ z₂)).card : ℝ) := by rw [← Finset.sum_filter]; simp
            _ ≤ ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, hpz, and_false, add_zero]
          have hzero : ∀ d ∈ Dsub,
              (if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0) = 0 := by
            intro d hd
            have hnd : ¬ (d : ℤ) ∣ z2Det z₁ z₂ := fun h => hpz (hdiv d hd z₁ hz₁ z₂ hz₂ h)
            simp [hnd]
          rw [Finset.sum_eq_zero hzero, norm_zero]
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  refine (Finset.sum_le_sum hpair_bd).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (sum_pairs_dvd_le_of_tau_cap hL hp hMτ hB hτ)
  have hdiag : (∑ z₁ ∈ B, ∑ _z₂ ∈ B.filter (fun z₂ => z2Det z₁ z₂ = 0), (2 * (D : ℝ))) =
      (((B ×ˢ B).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) * (2 * (D : ℝ)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    split_ifs <;> simp
  rw [hdiag]
  have hcardB : (B.card : ℝ) ≤ 9 * (L : ℝ) ^ 2 :=
    (by exact_mod_cast Finset.card_le_card hB : (B.card : ℝ) ≤ ((boxPrimOdd L).card : ℝ)).trans (card_boxPrimOdd_le hL)
  have hcol : (((B ×ˢ B).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) ≤ 18 * (L : ℝ) ^ 2 := by
    have h1 : (((B ×ˢ B).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) ≤ 2 * (B.card : ℝ) := by
      exact_mod_cast card_collinear_boxPrimOdd_le hB
    linarith
  nlinarith

/-- Total bad-`t₀` bound after enlarging moduli (`‖v₁‖² < p² / K²`). -/
lemma seam_bad_t0_total_bound {L D T_τ p K : ℕ} {M_τ : ℝ}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hp : p.Prime) (hp2L : p ^ 2 ≤ L) (hK : 1 ≤ K) (hKp : K ≤ p) (hMτ : 0 ≤ M_τ)
    (hτ : ∀ z₁ ∈ boxPrimOdd L, ∀ z₂ ∈ boxPrimOdd L, z2Det z₁ z₂ ≠ 0 →
      ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) ≤ M_τ)
    (α : ℤ × ℤ → ℂ) (hα : ∀ z, ‖α z‖ ≤ 1) :
    let badT0 := (Finset.range (p ^ 2)).filter (fun t₀ =>
      ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K : ℕ) : ℤ) ^ 2)
    (p : ℝ) ^ 2 * ∑ t₀ ∈ badT0,
      ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t₀ z),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
      1800 * (L : ℝ) ^ 2 * (D : ℝ) * (p : ℝ) ^ 2 / (K : ℝ) ^ 2 +
      22500 * (L : ℝ) ^ 4 * M_τ / (K : ℝ) ^ 2 := by
  dsimp only
  set badT0 := (Finset.range (p ^ 2)).filter (fun t₀ =>
    ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K : ℕ) : ℤ) ^ 2)
  set Dsub := (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d)
  have hsingle : ∀ t₀ ∈ badT0,
      (∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t₀ z),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 + 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4 := by
    intro t₀ _
    set S := (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t₀ z)
    have hS_sub : S ⊆ boxPrimOdd L := Finset.filter_subset _ _
    have hS_card : (S.card : ℝ) ≤ 50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      have hsub : S ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun v => InCongLattice (p ^ 2) t₀ v) := fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzB, _, hLat⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzB).1, hLat⟩
      have hp2_ge1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      have h1 : (S.card : ℝ) ≤ (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun v => InCongLattice (p ^ 2) t₀ v)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := card_congLattice_box_le (L := L) (q := p ^ 2) hp2_ge1 hp2L t₀
      push_cast at h2
      exact h1.trans h2
    -- Rewrite via `jacobi_line_l2_eq_pair_sum` and bound diagonal + off-diagonal trivially by `|S| * 2 D + |S|^2 * M_τ`
    have hDsub_le : ∀ d ∈ Dsub, 1 ≤ d ∧ d ≤ 2 * D := fun d hd => by
      have hm := mem_oddSqf_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      exact ⟨hm.1, hm.2.1.trans (Nat.sub_le _ _)⟩
    have hnorm_sum :
        (∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
        ‖∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ d ∈ Dsub,
          if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ := by
      have hnn : 0 ≤ ∑ d ∈ Dsub, ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Complex.norm_of_nonneg hnn, Complex.ofReal_sum]
      congr 1
      calc _ = ∑ d ∈ Dsub, ∑ z₁ ∈ S, ∑ z₂ ∈ S,
              if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 :=
            Finset.sum_congr rfl fun d hd => by simpa only [z2Det] using jacobi_line_l2_eq_pair_sum (hDsub_le d hd).1 S α
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hnorm_sum]
    refine (norm_sum_le _ _).trans ?_
    have hrow : ∀ z₁ ∈ S,
        ‖∑ z₂ ∈ S, ∑ d ∈ Dsub,
          if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ ≤
        (∑ _z₂ ∈ S.filter (fun z₂ => z2Det z₁ z₂ = 0), (2 * (D : ℝ))) + (S.card : ℝ) * M_τ := by
      intro z₁ hz₁
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ z₂ ∈ S,
          ‖∑ d ∈ Dsub, if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖ ≤
          (if z2Det z₁ z₂ = 0 then 2 * (D : ℝ) else 0) + M_τ := by
        intro z₂ hz₂
        by_cases h0 : z2Det z₁ z₂ = 0
        · simp only [h0, ↓reduceIte]
          refine (norm_sum_le _ _).trans ?_
          have hsub : Dsub ⊆ Finset.Icc 1 (2 * D) := fun d hd => Finset.mem_Icc.mpr (hDsub_le d hd)
          have h1 : (∑ d ∈ Dsub, ‖if (d : ℤ) ∣ (0 : ℤ) then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0‖) ≤
              2 * (D : ℝ) := by
            calc _ ≤ ∑ _d ∈ Dsub, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                    split_ifs
                    · rw [norm_mul, norm_mul, Complex.norm_conj]
                      have hj : ‖(jacobiSym (z₁.1 * z₂.1) d : ℂ)‖ ≤ 1 := by
                        rcases jacobiSym.trichotomy (z₁.1 * z₂.1) d with h | h | h <;> rw [h] <;> norm_num
                      have h12 : ‖α z₁‖ * ‖α z₂‖ ≤ 1 := by
                        have := mul_le_mul (hα z₁) (hα z₂) (norm_nonneg _) (by norm_num); linarith
                      have := mul_le_mul h12 hj (norm_nonneg _) (by norm_num); linarith
                    · simp
              _ = (Dsub.card : ℝ) := by simp
              _ ≤ ((Finset.Icc 1 (2 * D)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
              _ = 2 * (D : ℝ) := by rw [Nat.card_Icc]; push_cast; ring
          linarith
        · simp only [h0, ↓reduceIte, zero_add]
          refine (norm_sum_le _ _).trans ?_
          have hsub : Dsub.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z₁ z₂) ⊆ (z2Det z₁ z₂).natAbs.divisors :=
            fun d hd => Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hd).2, Int.natAbs_ne_zero.mpr h0⟩
          calc _ ≤ ∑ d ∈ Dsub, if (d : ℤ) ∣ z2Det z₁ z₂ then (1 : ℝ) else 0 := Finset.sum_le_sum fun d _ => by
                  split_ifs
                  · rw [norm_mul, norm_mul, Complex.norm_conj]
                    have hj : ‖(jacobiSym (z₁.1 * z₂.1) d : ℂ)‖ ≤ 1 := by
                      rcases jacobiSym.trichotomy (z₁.1 * z₂.1) d with h | h | h <;> rw [h] <;> norm_num
                    have h12 : ‖α z₁‖ * ‖α z₂‖ ≤ 1 := by
                      have := mul_le_mul (hα z₁) (hα z₂) (norm_nonneg _) (by norm_num); linarith
                    have := mul_le_mul h12 hj (norm_nonneg _) (by norm_num); linarith
                  · simp
            _ = ((Dsub.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z₁ z₂)).card : ℝ) := by rw [← Finset.sum_filter]; simp
            _ ≤ ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ ≤ M_τ := hτ z₁ (hS_sub hz₁) z₂ (hS_sub hz₂) h0
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdiag : (∑ z₁ ∈ S, ∑ _z₂ ∈ S.filter (fun z₂ => z2Det z₁ z₂ = 0), (2 * (D : ℝ))) =
        (((S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) * (2 * (D : ℝ)) := by
      conv_rhs => rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      split_ifs <;> simp
    rw [hdiag]
    have hcol : (((S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) ≤ 2 * (S.card : ℝ) := by
      exact_mod_cast card_collinear_boxPrimOdd_le hS_sub
    have h1 : (((S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) * (2 * (D : ℝ)) ≤
        200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 := by
      calc _ ≤ (2 * (S.card : ℝ)) * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right hcol (by positivity)
        _ ≤ (2 * (50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2)) * (2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_card (by norm_num)) (by positivity)
        _ = 200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 := by ring
    have h2 : (S.card : ℝ) * ((S.card : ℝ) * M_τ) ≤ 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4 := by
      have hsq : (S.card : ℝ) * (S.card : ℝ) ≤ (50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) * (50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) :=
        mul_le_mul hS_card hS_card (Nat.cast_nonneg _) (by positivity)
      calc _ = ((S.card : ℝ) * (S.card : ℝ)) * M_τ := by ring
        _ ≤ ((50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) * (50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2)) * M_τ :=
            mul_le_mul_of_nonneg_right hsq hMτ
        _ = 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4 := by ring
    linarith
  have hbad_card : (badT0.card : ℝ) ≤ 9 * (p : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
    have h1 : badT0.card ≤ 9 * (p / K) ^ 2 := card_bad_t0_prime_sq_le hp hK hKp
    have hdiv : ((p / K : ℕ) : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hK)]
      exact_mod_cast Nat.div_mul_le_self p K
    calc (badT0.card : ℝ) ≤ 9 * ((p / K : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ 9 * ((p : ℝ) / (K : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2) (by norm_num)
      _ = 9 * (p : ℝ) ^ 2 / (K : ℝ) ^ 2 := by ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  calc _ ≤ (p : ℝ) ^ 2 * ((badT0.card : ℝ) *
            (200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 + 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc _ ≤ ∑ _t₀ ∈ badT0, (200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 + 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4) :=
                Finset.sum_le_sum hsingle
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ 2 * ((9 * (p : ℝ) ^ 2 / (K : ℝ) ^ 2) *
            (200 * (L : ℝ) ^ 2 * (D : ℝ) / (p : ℝ) ^ 2 + 2500 * (L : ℝ) ^ 4 * M_τ / (p : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbad_card (by positivity)) (sq_nonneg _)
    _ = 1800 * (L : ℝ) ^ 2 * (D : ℝ) * (p : ℝ) ^ 2 / (K : ℝ) ^ 2 +
        22500 * (L : ℝ) ^ 4 * M_τ / (K : ℝ) ^ 2 := by
          field_simp [hp_pos.ne']; ring

/-! ### Section 4: Exact Pair Swap & Single-`t₀` Square-Box Fourier-QLS Bound -/

/-- Full sign cancellation in `jacobiSym_seam_pair_flip` when `z₁.1 % 4 = z₂.1 % 4` and `(0 < z₁.1) ↔ (0 < z₂.1)`:
ALL `d`-dependent, `r % 4`-dependent, and `intSign z_i`-vs-`r` cross terms cancel identically! -/
lemma seam_pair_flip_factored {z₁' z₂' : GaussianInt}
    (hz₁ : IsPrimitive z₁') (hz₂ : IsPrimitive z₂')
    (ha1_odd : Odd z₁'.re.natAbs) (ha2_odd : Odd z₂'.re.natAbs)
    (hcop_a : Nat.Coprime z₁'.re.natAbs z₂'.re.natAbs)
    (hmod4' : z₁'.re.natAbs % 4 = z₂'.re.natAbs % 4)
    (hsgn' : intSign z₁'.re = intSign z₂'.re)
    {d e m r : ℕ} (hd_odd : Odd d) (hm_odd : Odd m) (hr_odd : Odd r)
    (hfac : (gImDet z₁' z₂').natAbs = d * (2 ^ e * m ^ 2 * r))
    (hcop1 : Nat.Coprime (2 ^ e * m ^ 2 * r) z₁'.re.natAbs)
    (hcop2 : Nat.Coprime (2 ^ e * m ^ 2 * r) z₂'.re.natAbs) :
    let Δ' := gImDet z₁' z₂'
    let f₁ : ℤ :=
      jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * gSpin z₁'
    let f₂ : ℤ :=
      jacobiSym (intSign Δ') z₂'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂'
    let c₀ : ℤ := if z₁'.re.natAbs % 4 = 3 then -1 else 1
    jacobiSym (z₁'.re * z₂'.re) d = c₀ * f₁ * f₂ * jacobiSym (z₁'.re * z₂'.re) r := by
  dsimp only
  have hflip := jacobiSym_seam_pair_flip hz₁ hz₂ ha1_odd ha2_odd hcop_a hd_odd hm_odd hr_odd hfac hcop1 hcop2
  dsimp only at hflip
  rw [hflip]
  have hd_sq : jacobiSym (intSign z₁'.re) d ^ 2 = 1 := by
    rw [sq, ← jacobiSym.mul_left, ← sq, intSign_sq, jacobiSym.one_left]
  have hr_sq : jacobiSym (intSign z₁'.re) r ^ 2 = 1 := by
    rw [sq, ← jacobiSym.mul_left, ← sq, intSign_sq, jacobiSym.one_left]
  have hite_d_sq : (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hite_r_sq : (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hsgn_12 : jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs = 1 := by
    rw [← hsgn']
    unfold intSign
    by_cases hp : 0 ≤ z₁'.re
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hm1 : ∀ {n : ℕ}, Odd n → jacobiSym (-1) n = if n % 4 = 3 then -1 else 1 := fun {n} hn => by
        rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_eq_if_mod_four]
        have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
        split_ifs <;> omega
      rw [hm1 ha1_odd, hm1 ha2_odd, hmod4']
      split_ifs <;> norm_num
  rw [← hsgn', ← hmod4']
  simp only [and_self]
  have hsgn_12' : jacobiSym (intSign z₁'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs = 1 := by
    rwa [← hsgn'] at hsgn_12
  calc _ = (jacobiSym (intSign z₁'.re) d ^ 2) *
           (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) ^ 2 *
           (jacobiSym (intSign z₁'.re) r ^ 2) *
           (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) ^ 2 *
           (jacobiSym (intSign z₁'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs) *
           (if z₁'.re.natAbs % 4 = 3 then -1 else 1) *
           (jacobiSym (intSign (gImDet z₁' z₂')) z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * gSpin z₁') *
           (jacobiSym (intSign (gImDet z₁' z₂')) z₂'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂') *
           jacobiSym (z₁'.re * z₂'.re) r := by ring
    _ = _ := by rw [hd_sq, hite_d_sq, hr_sq, hite_r_sq, hsgn_12']; ring

/-- Odd squarefree decomposition `n = m^2 * r_sf` where `m = ∏ p^(v_p(n)/2)` and `r_sf = ∏ p^(v_p(n) % 2)`. -/
noncomputable def seamSqfRoot (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

noncomputable def seamSqfCore (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

lemma seamSqfRoot_sq_mul_core {n : ℕ} (hn : 1 ≤ n) :
    seamSqfRoot n ^ 2 * seamSqfCore n = n := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  conv_rhs => rw [← hprod]
  dsimp only [seamSqfRoot, seamSqfCore]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm (n.factorization p / 2) 2, Nat.div_add_mod]

lemma seamSqfCore_squarefree {n : ℕ} (_hn : 1 ≤ n) : Squarefree (seamSqfCore n) := by
  have hpos : 1 ≤ seamSqfCore n := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.squarefree_iff_factorization_le_one (by omega)]
  intro p
  dsimp only [seamSqfCore]
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
    Finset.sum_apply']
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]; omega
    · intro q hq hqp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp h).symm),
        mul_zero]
    · intro hnp; exact absurd hp hnp
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le 1
    · intro q hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      by_cases hp_pr : Nat.Prime p
      · have hqp : q ≠ p := fun h => hp (h ▸ hq)
        rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp h).symm),
          mul_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime q hp_pr, mul_zero]

lemma seamSqfRoot_core_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    Odd (seamSqfRoot n) ∧ Odd (seamSqfCore n) := by
  have heq := seamSqfRoot_sq_mul_core hn
  rw [← heq] at hodd
  have h1 := (Nat.odd_mul.mp hodd).1
  have h2 := (Nat.odd_mul.mp hodd).2
  rw [sq] at h1
  exact ⟨(Nat.odd_mul.mp h1).1, h2⟩

/-- Good-pair predicate for a pair `(z₁, z₂) ∈ Λ(p^2, t₀)^2` (`z₁, z₂ ∈ boxPrimOdd L`, `p ∤ z₁.1, z₂.1`):
non-collinear, `p^3 ∤ z2Det`, `|z2Det| / p^2 ≥ Δ_min`, `g = gcd(|z₁.1|, |z₂.1|) ≤ G_s`,
`2^e ≤ E₂`, and every square `s^2 ∣ q_odd` has `s ≤ B_s`. -/
def IsGoodSeamPair (p E₂ G_s B_s Δ_min : ℕ) (z₁ z₂ : ℤ × ℤ) : Prop :=
  z2Det z₁ z₂ ≠ 0 ∧
  ¬ ((p ^ 3 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧
  Δ_min ≤ (z2Det z₁ z₂).natAbs / p ^ 2 ∧
  Nat.gcd z₁.1.natAbs z₂.1.natAbs ≤ G_s ∧
  let g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
  let m₀ := (z2Det z₁ z₂).natAbs / (p ^ 2 * g)
  2 ^ (m₀.factorization 2) ≤ E₂ ∧
  ∀ s : ℕ, B_s < s → ¬ s ^ 2 ∣ (m₀ / 2 ^ (m₀.factorization 2))

set_option maxHeartbeats 800000 in
/-- Exact per-pair swap identity on a good pair `(z₁, z₂)` in a fixed `(c₄, s_pos)` slice:
swaps `∑_{d ∈ oddSqf (2 L^2), p ∤ d, d ∣ z2Det} exp(-(log(d/D))^2) (z₁.1 z₂.1 / d)`
to a sum over `m' ≤ B_s`, `k ≤ B_s`, `ℓ ∣ g`, `r_sf ∈ oddSqf (2 L^2)` (with `2^e * g * lcm(ℓ, k^2) * m'^2 * r_sf ∣ |Δ'|`)! -/
lemma seam_good_pair_swap_eq {L D p E₂ G_s B_s Δ_min : ℕ}
    (hD : 1 ≤ D) (hp : p.Prime) (hp_odd : Odd p)
    {t₀ : ℕ} {z₁ z₂ : ℤ × ℤ}
    (hz₁ : z₁ ∈ boxPrimOdd L) (hz₂ : z₂ ∈ boxPrimOdd L)
    (hp1 : ¬ (p : ℤ) ∣ z₁.1) (hp2 : ¬ (p : ℤ) ∣ z₂.1)
    (hLat1 : InCongLattice (p ^ 2) t₀ z₁) (hLat2 : InCongLattice (p ^ 2) t₀ z₂)
    (hmod4 : z₁.1 % 4 = z₂.1 % 4) (hsgn : (0 < z₁.1) ↔ (0 < z₂.1))
    (hgood : IsGoodSeamPair p E₂ G_s B_s Δ_min z₁ z₂) :
    let g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
    let Δ' : ℤ := z2Det z₁ z₂ / ((p ^ 2 : ℕ) : ℤ)
    let m₀ := Δ'.natAbs / g
    let e := m₀.factorization 2
    let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
    let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
    let c₀ : ℤ := if z₁'.re.natAbs % 4 = 3 then -1 else 1
    let f₁ : ℤ :=
      jacobiSym (intSign (gImDet z₁' z₂')) z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * gSpin z₁'
    let f₂ : ℤ :=
      jacobiSym (intSign (gImDet z₁' z₂')) z₂'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂'
    (∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
      (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)) =
    (c₀ : ℂ) * (f₁ : ℂ) * (f₂ : ℂ) *
      ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
        (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ'.natAbs ∧
        ¬ (2 ^ (e + 1) * g) ∣ Δ'.natAbs),
        (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
          (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ) := by
  dsimp only
  set g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
  have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ := by
    have hid : z2Det z₁ z₂ = z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) - z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
      unfold z2Det; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hLat2 _) (dvd_mul_of_dvd_right hLat1 _)
  set Δ' : ℤ := z2Det z₁ z₂ / ((p ^ 2 : ℕ) : ℤ)
  have hdet_eq : ((p ^ 2 : ℕ) : ℤ) * Δ' = z2Det z₁ z₂ := Int.mul_ediv_cancel' hp2_dvd
  have hdet_na : (z2Det z₁ z₂).natAbs = p ^ 2 * Δ'.natAbs := by
    have := congrArg Int.natAbs hdet_eq
    simpa [Int.natAbs_mul] using this.symm
  have hp_pos : 0 < p := hp.pos
  have hΔ'_na_eq : Δ'.natAbs = (z2Det z₁ z₂).natAbs / p ^ 2 := by
    rw [hdet_na, Nat.mul_div_cancel_left _ (by positivity)]
  have hdet_le : (z2Det z₁ z₂).natAbs ≤ 2 * L ^ 2 := z2Det_natAbs_le_of_mem_boxPrimOdd hz₁ hz₂
  have hΔ'_ne0 : Δ' ≠ 0 := by intro h0; rw [h0, mul_zero] at hdet_eq; exact hgood.1 hdet_eq.symm
  have hΔ'_pos : 1 ≤ Δ'.natAbs := Int.natAbs_pos.mpr hΔ'_ne0
  have ha1_odd : Odd z₁.1.natAbs := (Finset.mem_filter.mp hz₁).2.2
  have ha2_odd : Odd z₂.1.natAbs := (Finset.mem_filter.mp hz₂).2.2
  have hpr1 : Int.gcd z₁.1 z₁.2 = 1 := (Finset.mem_filter.mp hz₁).2.1
  have hpr2 : Int.gcd z₂.1 z₂.2 = 1 := (Finset.mem_filter.mp hz₂).2.1
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by rcases ha1_odd with ⟨k, hk⟩; omega)
  have hg_odd : Odd g := by
    have hd : g ∣ z₁.1.natAbs := Nat.gcd_dvd_left _ _
    rcases hd with ⟨k, hk⟩; rw [hk] at ha1_odd; exact (Nat.odd_mul.mp ha1_odd).1
  have hg1_Z : (g : ℤ) ∣ z₁.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg2_Z : (g : ℤ) ∣ z₂.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_dvd_det : (g : ℤ) ∣ z2Det z₁ z₂ := by
    unfold z2Det; exact dvd_sub (dvd_mul_of_dvd_left hg1_Z _) (dvd_mul_of_dvd_right hg2_Z _)
  have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun hd =>
    hp1 (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hg1_Z)
  have hg_dvd_Δ' : g ∣ Δ'.natAbs := by
    have h1 : g ∣ p ^ 2 * Δ'.natAbs := by rw [← hdet_na]; exact Int.natCast_dvd.mp hg_dvd_det
    exact (hcop_pg.pow_left 2).symm.dvd_of_dvd_mul_left h1
  set m₀ := Δ'.natAbs / g
  have hm₀_eq : m₀ = (z2Det z₁ z₂).natAbs / (p ^ 2 * g) := by
    rw [hdet_na, Nat.mul_div_mul_left _ _ (by positivity)]
  have hm₀_pos : 1 ≤ m₀ := Nat.div_pos (Nat.le_of_dvd hΔ'_pos hg_dvd_Δ') hg_pos
  have hΔ'_fac_g : g * m₀ = Δ'.natAbs := Nat.mul_div_cancel' hg_dvd_Δ'
  set e := m₀.factorization 2
  set q_odd := m₀ / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ m₀ := Nat.ordProj_dvd m₀ 2
  have hqo_pos : 1 ≤ q_odd := Nat.div_pos (Nat.le_of_dvd hm₀_pos h2e_dvd) (by positivity)
  have hqo_odd : Odd q_odd := by
    have hnd2 : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega : m₀ ≠ 0)
    exact Nat.odd_iff.mpr (by omega)
  have hm₀_fac : 2 ^ e * q_odd = m₀ := Nat.mul_div_cancel' h2e_dvd
  have h2e1_not_dvd : ¬ (2 ^ (e + 1) * g) ∣ Δ'.natAbs := by
    intro hd
    rw [← hΔ'_fac_g, mul_comm (2 ^ (e + 1)) g] at hd
    have hd' : 2 ^ (e + 1) ∣ m₀ := (Nat.mul_dvd_mul_iff_left (by omega : 0 < g)).mp hd
    have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega : m₀ ≠ 0)).mpr hd' 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one] at hle
    omega
  have hp_not_Δ' : ¬ p ∣ Δ'.natAbs := fun hd => hgood.2.1 (by
    rw [← hdet_eq, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.natCast_dvd.mpr hd))
  have hp_not_qo : ¬ p ∣ q_odd := fun hd => hp_not_Δ' (dvd_trans hd (dvd_trans ⟨2 ^ e, by rw [mul_comm, hm₀_fac]⟩ ⟨g, by rw [mul_comm, hΔ'_fac_g]⟩))
  -- Properties of `z₁', z₂'`
  set z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  set z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  have h1_mul : (g : ℤ) * z₁'.re = z₁.1 := Int.mul_ediv_cancel' hg1_Z
  have h2_mul : (g : ℤ) * z₂'.re = z₂.1 := Int.mul_ediv_cancel' hg2_Z
  have hz₁'_prim : IsPrimitive z₁' := by
    unfold IsPrimitive
    have h1 : Int.gcd z₁'.re z₁'.im ∣ Int.gcd z₁.1 z₁.2 := by
      have hd1 : (Int.gcd z₁'.re z₁'.im : ℤ) ∣ z₁.1 := by rw [← h1_mul]; exact dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
      have hd2 : (Int.gcd z₁'.re z₁'.im : ℤ) ∣ z₁.2 := Int.gcd_dvd_right _ _
      exact Int.natCast_dvd.mp (Int.dvd_coe_gcd hd1 hd2)
    rw [hpr1] at h1; exact Nat.dvd_one.mp h1
  have hz₂'_prim : IsPrimitive z₂' := by
    unfold IsPrimitive
    have h1 : Int.gcd z₂'.re z₂'.im ∣ Int.gcd z₂.1 z₂.2 := by
      have hd1 : (Int.gcd z₂'.re z₂'.im : ℤ) ∣ z₂.1 := by rw [← h2_mul]; exact dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
      have hd2 : (Int.gcd z₂'.re z₂'.im : ℤ) ∣ z₂.2 := Int.gcd_dvd_right _ _
      exact Int.natCast_dvd.mp (Int.dvd_coe_gcd hd1 hd2)
    rw [hpr2] at h1; exact Nat.dvd_one.mp h1
  have ha1'_odd : Odd z₁'.re.natAbs := by
    have := congrArg Int.natAbs h1_mul; rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [← this] at ha1_odd; exact (Nat.odd_mul.mp ha1_odd).2
  have ha2'_odd : Odd z₂'.re.natAbs := by
    have := congrArg Int.natAbs h2_mul; rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [← this] at ha2_odd; exact (Nat.odd_mul.mp ha2_odd).2
  have hcop_a' : Nat.Coprime z₁'.re.natAbs z₂'.re.natAbs := by
    have hna1 : g * z₁'.re.natAbs = z₁.1.natAbs := by
      have := congrArg Int.natAbs h1_mul; simpa [Int.natAbs_mul] using this
    have hna2 : g * z₂'.re.natAbs = z₂.1.natAbs := by
      have := congrArg Int.natAbs h2_mul; simpa [Int.natAbs_mul] using this
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmul_g : g * Nat.gcd z₁'.re.natAbs z₂'.re.natAbs = g * 1 := by
      rw [← Nat.gcd_mul_left, hna1, hna2, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_g
  have hdet'_eq : (g : ℤ) * gImDet z₁' z₂' = z2Det z₁ z₂ := by
    rw [gImDet_eq]
    unfold z2Det
    have hr1 : z₁'.im = z₁.2 := rfl
    have hr2 : z₂'.im = z₂.2 := rfl
    rw [hr1, hr2]
    linear_combination z₂.2 * h1_mul - z₁.2 * h2_mul
  have hdet'_na : (gImDet z₁' z₂').natAbs = p ^ 2 * (2 ^ e * q_odd) := by
    have h1 : g * (gImDet z₁' z₂').natAbs = g * (p ^ 2 * (2 ^ e * q_odd)) := by
      have h2 := congrArg Int.natAbs hdet'_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast, hdet_na, ← hΔ'_fac_g, ← hm₀_fac] at h2
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  -- Same mod-4 & sign for `z₁'.re` and `z₂'.re`
  have hsgn_mod4 : intSign z₁'.re = intSign z₂'.re ∧ z₁'.re.natAbs % 4 = z₂'.re.natAbs % 4 := by
    have hg_posZ : (0 : ℤ) < (g : ℤ) := by omega
    have ha1_ne0 : z₁.1 ≠ 0 := by intro h0; rw [h0] at ha1_odd; simp at ha1_odd
    have ha2_ne0 : z₂.1 ≠ 0 := by intro h0; rw [h0] at ha2_odd; simp at ha2_odd
    have ha1'_ne0 : z₁'.re ≠ 0 := by intro h0; rw [h0, mul_zero] at h1_mul; exact ha1_ne0 h1_mul.symm
    have ha2'_ne0 : z₂'.re ≠ 0 := by intro h0; rw [h0, mul_zero] at h2_mul; exact ha2_ne0 h2_mul.symm
    have hsgn' : intSign z₁'.re = intSign z₂'.re := by
      unfold intSign
      have hiff1 : 0 ≤ z₁'.re ↔ 0 < z₁.1 := ⟨fun h => by nlinarith [lt_of_le_of_ne h (Ne.symm ha1'_ne0)],
        fun h => by by_contra hlt; push Not at hlt; nlinarith⟩
      have hiff2 : 0 ≤ z₂'.re ↔ 0 < z₂.1 := ⟨fun h => by nlinarith [lt_of_le_of_ne h (Ne.symm ha2'_ne0)],
        fun h => by by_contra hlt; push Not at hlt; nlinarith⟩
      have hiff : 0 ≤ z₁'.re ↔ 0 ≤ z₂'.re := hiff1.trans (hsgn.trans hiff2.symm)
      by_cases h : 0 ≤ z₁'.re
      · simp [h, hiff.mp h]
      · simp [h, show ¬ 0 ≤ z₂'.re from fun h2 => h (hiff.mpr h2)]
    have hcop4g : IsCoprime (4 : ℤ) (g : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
      exact (Nat.coprime_two_left.mpr hg_odd).pow_left 2
    have h4diff : (4 : ℤ) ∣ (z₁'.re - z₂'.re) := by
      have hsub : (4 : ℤ) ∣ ((g : ℤ) * (z₁'.re - z₂'.re)) := by
        have : (g : ℤ) * (z₁'.re - z₂'.re) = z₁.1 - z₂.1 := by linarith
        rw [this]; omega
      exact hcop4g.dvd_of_dvd_mul_left hsub
    have hmod4' : z₁'.re.natAbs % 4 = z₂'.re.natAbs % 4 := by
      rcases h4diff with ⟨t, ht⟩
      unfold intSign at hsgn'
      by_cases hp1' : 0 ≤ z₁'.re <;> by_cases hp2' : 0 ≤ z₂'.re
      · have hna1 : (z₁'.re.natAbs : ℤ) = z₁'.re := Int.natAbs_of_nonneg hp1'
        have hna2 : (z₂'.re.natAbs : ℤ) = z₂'.re := Int.natAbs_of_nonneg hp2'
        omega
      · simp [hp1', hp2'] at hsgn'
      · simp [hp1', hp2'] at hsgn'
      · have hna1 : (z₁'.re.natAbs : ℤ) = -z₁'.re := by linarith [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp1')]
        have hna2 : (z₂'.re.natAbs : ℤ) = -z₂'.re := by linarith [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp2')]
        omega
    exact ⟨hsgn', hmod4'⟩
  -- Step 1: Restrict LHS to `d ∣ q_odd` (`Coprime g d` from `jacobiSym (g^2) d = 0` otherwise)
  have hlhs_eq :
      (∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
        (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)) =
      ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime g d),
        (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁'.re * z₂'.re) d : ℂ) := by
    have hzero_ncop : ∀ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
        ¬ Nat.Coprime g d → (jacobiSym (z₁.1 * z₂.1) d : ℂ) = 0 := by
      intro d hd hncop
      have hd1 : d ≠ 0 := by have := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).1; omega
      have hgcd_ne1 : Int.gcd (z₁.1 * z₂.1) d ≠ 1 := by
        intro h1
        have hgd : Nat.gcd g d = 1 := by
          have hdvd_g : Nat.gcd g d ∣ Int.gcd (z₁.1 * z₂.1) d := by
            refine Int.natCast_dvd.mp (Int.dvd_coe_gcd ?_ (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right g d)))
            exact dvd_mul_of_dvd_left (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g d)) hg1_Z) _
          rw [h1] at hdvd_g; exact Nat.dvd_one.mp hdvd_g
        exact hncop (Nat.coprime_iff_gcd_eq_one.mpr hgd)
      rw [jacobiSym.eq_zero_iff.mpr ⟨hd1, hgcd_ne1⟩]; simp
    have hfilt1 :
        (∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
          (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)) =
        ∑ d ∈ ((oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂)).filter (fun d => Nat.Coprime g d),
          (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      split_ifs with hc
      · rfl
      · rw [hzero_ncop d hd hc, mul_zero]
    rw [hfilt1]
    have hset_eq : ((oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂)).filter (fun d => Nat.Coprime g d) =
        q_odd.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime g d) := by
      ext d
      simp only [Finset.mem_filter, mem_oddSqf_iff, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hd1, _, hd_odd, hd_sqf⟩, hnd_p, hd_det⟩, hcop_gd⟩
        have hd_na : d ∣ p ^ 2 * (g * (2 ^ e * q_odd)) := by
          rw [hm₀_fac, hΔ'_fac_g, ← hdet_na]; exact Int.natCast_dvd.mp hd_det
        have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnd_p).symm
        have hd_g2q : d ∣ g * (2 ^ e * q_odd) := (hcop_dp.pow_right 2).dvd_of_dvd_mul_left hd_na
        have hd_2q : d ∣ 2 ^ e * q_odd := hcop_gd.symm.dvd_of_dvd_mul_left hd_g2q
        have hd_qo : d ∣ q_odd := ((Nat.coprime_two_right.mpr hd_odd).pow_right e).dvd_of_dvd_mul_left hd_2q
        exact ⟨⟨hd_qo, by omega⟩, hd_sqf, hcop_gd⟩
      · rintro ⟨⟨hd_qo, _⟩, hd_sqf, hcop_gd⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_qo (by omega : 0 < q_odd)
        have hd_odd : Odd d := by rcases hd_qo with ⟨t, ht⟩; rw [ht] at hqo_odd; exact (Nat.odd_mul.mp hqo_odd).1
        have hd_det_na : d ∣ (z2Det z₁ z₂).natAbs := by
          rw [hdet_na, ← hΔ'_fac_g, ← hm₀_fac]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd_qo _) _) _
        have hd_le : d ≤ 2 * L ^ 2 := (Nat.le_of_dvd (Int.natAbs_pos.mpr hgood.1) hd_det_na).trans hdet_le
        have hnd_p : ¬ p ∣ d := fun hpd => hp_not_qo (dvd_trans hpd hd_qo)
        exact ⟨⟨⟨hd1, hd_le, hd_odd, hd_sqf⟩, hnd_p, Int.natCast_dvd.mpr hd_det_na⟩, hcop_gd⟩
    rw [hset_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hcop_gd : Nat.Coprime g d := (Finset.mem_filter.mp hd).2.2
    have hmul_z : z₁.1 * z₂.1 = ((g : ℤ) ^ 2) * (z₁'.re * z₂'.re) := by
      calc z₁.1 * z₂.1 = ((g : ℤ) * z₁'.re) * ((g : ℤ) * z₂'.re) := by rw [h1_mul, h2_mul]
        _ = (g : ℤ) ^ 2 * (z₁'.re * z₂'.re) := by ring
    have hg2_js : jacobiSym ((g : ℤ) ^ 2) d = 1 := by
      rw [sq, jacobiSym.mul_left, ← sq]
      exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_gd)
    rw [hmul_z, jacobiSym.mul_left, hg2_js, one_mul]
  rw [hlhs_eq]
  -- Step 2: Bijection `d ↦ r = q_odd / d`, flip via `seam_pair_flip_factored`, expand Möbius on `Squarefree d` & `Coprime g d`
  have hbij_r :
      (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime g d),
        (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁'.re * z₂'.re) d : ℂ)) =
      (if z₁'.re.natAbs % 4 = 3 then (-1 : ℂ) else 1) *
      (jacobiSym (intSign (gImDet z₁' z₂')) z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
        jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * gSpin z₁' : ℂ) *
      (jacobiSym (intSign (gImDet z₁' z₂')) z₂'.re.natAbs *
        jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂' : ℂ) *
      ∑ r ∈ q_odd.divisors.filter (fun r => Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r)),
        (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
          (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => q_odd / d) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sqf, hd_cop⟩
      have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
      have hdiv_back : q_odd / (q_odd / d) = d := Nat.div_div_self hd_dvd (by omega)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩,
        by rwa [hdiv_back], by rwa [hdiv_back]⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have h2 : d₂ ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      rw [← Nat.div_div_self h1 (by omega), ← Nat.div_div_self h2 (by omega), heq]
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_div, hr_sqf, hr_cop⟩
      have hr_dvd : r ∣ q_odd := Nat.dvd_of_mem_divisors hr_div
      refine ⟨q_odd / r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr_dvd, by omega⟩,
        hr_sqf, hr_cop⟩, Nat.div_div_self hr_dvd (by omega)⟩
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, _, _⟩
      have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
      set r := q_odd / d
      have hdr : d * r = q_odd := Nat.mul_div_cancel' hd_dvd
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hqo_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
      have hd_odd : Odd d := by rw [← hdr] at hqo_odd; exact (Nat.odd_mul.mp hqo_odd).1
      have hr_odd : Odd r := by rw [← hdr] at hqo_odd; exact (Nat.odd_mul.mp hqo_odd).2
      set m' := seamSqfRoot r
      set r_sf := seamSqfCore r
      have hr_fac : m' ^ 2 * r_sf = r := seamSqfRoot_sq_mul_core hr_pos
      have hm'_odd : Odd m' := (seamSqfRoot_core_odd hr_pos hr_odd).1
      have hrsf_odd : Odd r_sf := (seamSqfRoot_core_odd hr_pos hr_odd).2
      have hfac_det : (gImDet z₁' z₂').natAbs = d * (2 ^ e * (p * m') ^ 2 * r_sf) := by
        rw [hdet'_na, ← hdr, ← hr_fac]; ring
      have hcop_all : Nat.Coprime (2 ^ e * (p * m') ^ 2 * r_sf) z₁'.re.natAbs ∧
          Nat.Coprime (2 ^ e * (p * m') ^ 2 * r_sf) z₂'.re.natAbs := by
        have hfac_eq' : (z₁.1 / (g : ℤ) * z₂.2 - z₂.1 / (g : ℤ) * z₁.2).natAbs =
            d * (2 ^ e * (p * m') ^ 2 * r_sf) := by
          have h1 := hfac_det
          rw [gImDet_eq] at h1
          simpa only [z₁', z₂', mul_comm (z₂.1 / (g : ℤ)) z₁.2] using h1
        have hz1_ne0 : (⟨z₁.1, z₁.2⟩ : GaussianInt).re ≠ 0 := by
          intro h0; change z₁.1 = 0 at h0; rw [h0] at ha1_odd; simp at ha1_odd
        have h := coprime_quot_det_of_gcd_re (z₁ := (⟨z₁.1, z₁.2⟩ : GaussianInt)) (z₂ := (⟨z₂.1, z₂.2⟩ : GaussianInt))
          hpr1 hpr2 hz1_ne0 (d := d) (k := 2 ^ e * (p * m') ^ 2 * r_sf) hfac_eq'
        simpa only [z₁', z₂', g] using h
      have hflip := seam_pair_flip_factored hz₁'_prim hz₂'_prim ha1'_odd ha2'_odd hcop_a'
        hsgn_mod4.2 hsgn_mod4.1 hd_odd (hp_odd.mul hm'_odd) hrsf_odd hfac_det hcop_all.1 hcop_all.2
      dsimp only at hflip
      have hratio : (d : ℝ) / (D : ℝ) = (Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ) := by
        have hnat : Δ'.natAbs = 2 ^ e * g * r * d := by
          rw [← hΔ'_fac_g, ← hm₀_fac, ← hdr]; ring
        have hpos_den : (0 : ℝ) < ((2 ^ e * g * r : ℕ) : ℝ) := by positivity
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
        rw [hnat]; push_cast; field_simp [hpos_den.ne', hD_pos.ne']
      rw [hratio, hflip]
      have hcast_c0 : ((if z₁'.re.natAbs % 4 = 3 then (-1 : ℤ) else 1 : ℤ) : ℂ) =
          if z₁'.re.natAbs % 4 = 3 then (-1 : ℂ) else 1 := by split_ifs <;> simp
      simp only [Int.cast_mul, hcast_c0]
      ring
  rw [hbij_r]
  have hc0_cast : ((if z₁'.re.natAbs % 4 = 3 then (-1 : ℤ) else 1 : ℤ) : ℂ) =
      if z₁'.re.natAbs % 4 = 3 then (-1 : ℂ) else 1 := by split_ifs <;> simp
  simp only [Int.cast_mul]
  rw [← hc0_cast]
  congr 1
  -- Step 3: Replace `Squarefree (q_odd / r) ∧ Coprime g (q_odd / r)` by Möbius sums and reindex `r = m'^2 * r_sf`
  have hmob : ∀ r ∈ q_odd.divisors,
      (if Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r) then (1 : ℂ) else 0) =
      ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
        if Nat.lcm ℓ (k ^ 2) * r ∣ q_odd then 1 else 0 := by
    intro r hr
    have hr_dvd : r ∣ q_odd := Nat.dvd_of_mem_divisors hr
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    set d := q_odd / r
    have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hqo_pos hr_dvd) hr_pos
    have hd_odd : Odd d := by
      have hdr : d * r = q_odd := Nat.div_mul_cancel hr_dvd
      rw [← hdr] at hqo_odd; exact (Nat.odd_mul.mp hqo_odd).1
    have h1 := sum_moebius_coprime_seam hg_pos hd_pos
    have h2 := sum_moebius_sq_divisors_seam hd_pos
    have hmul : (if Squarefree d ∧ Nat.Coprime g d then (1 : ℂ) else 0) =
        (if Nat.Coprime g d then (1 : ℂ) else 0) * (if Squarefree d then (1 : ℂ) else 0) := by
      by_cases h1 : Squarefree d <;> by_cases h2 : Nat.Coprime g d <;> simp [h1, h2]
    rw [hmul, ← h1, ← h2]
    have hfilt_k : d.divisors.filter (fun k => k ^ 2 ∣ d) =
        ((Finset.Icc 1 B_s).filter Odd).filter (fun k => k ^ 2 ∣ d) := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk_d, _⟩, hk2⟩
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_d (by omega)
        have hk_odd : Odd k := by rcases hk_d with ⟨t, ht⟩; rw [ht] at hd_odd; exact (Nat.odd_mul.mp hd_odd).1
        have hk_le : k ≤ B_s := by
          by_contra hgt; push Not at hgt
          have hk2_qo : k ^ 2 ∣ q_odd := dvd_trans hk2 (Nat.div_dvd_of_dvd hr_dvd)
          have hbad := hgood.2.2.2.2.2 k hgt
          rw [← hm₀_eq] at hbad; exact hbad hk2_qo
        exact ⟨⟨⟨hk1, hk_le⟩, hk_odd⟩, hk2⟩
      · rintro ⟨⟨⟨hk1, _⟩, _⟩, hk2⟩
        exact ⟨⟨dvd_trans (dvd_pow_self k two_ne_zero) hk2, by omega⟩, hk2⟩
    rw [hfilt_k, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : (ℓ ∣ d ∧ k ^ 2 ∣ d) ↔ Nat.lcm ℓ (k ^ 2) * r ∣ q_odd := by
      rw [← Nat.lcm_dvd_iff]
      have hmul_eq : d * r = q_odd := Nat.div_mul_cancel hr_dvd
      constructor
      · intro h; rw [← hmul_eq]; exact Nat.mul_dvd_mul_right h r
      · intro h; rw [← hmul_eq] at h; exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < r)).mp h
    by_cases hℓ : ℓ ∣ d <;> by_cases hk : k ^ 2 ∣ d
    · have hlcm : Nat.lcm ℓ (k ^ 2) * r ∣ q_odd := hiff.mp ⟨hℓ, hk⟩
      simp only [hℓ, hk, hlcm, ↓reduceIte]; ring
    · have hlcm : ¬ Nat.lcm ℓ (k ^ 2) * r ∣ q_odd := fun h => hk (hiff.mpr h).2
      simp only [hℓ, hk, hlcm, ↓reduceIte]; ring
    · have hlcm : ¬ Nat.lcm ℓ (k ^ 2) * r ∣ q_odd := fun h => hℓ (hiff.mpr h).1
      simp only [hℓ, hk, hlcm, ↓reduceIte]; ring
    · have hlcm : ¬ Nat.lcm ℓ (k ^ 2) * r ∣ q_odd := fun h => hℓ (hiff.mpr h).1
      simp only [hℓ, hk, hlcm, ↓reduceIte]; ring
  -- Rewrite LHS `r`-sum using `hmob`, swap `(ℓ, k)` outside, and reindex `r ↔ (m', r_sf)`
  have hstep_r :
      (∑ r ∈ q_odd.divisors.filter (fun r => Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r)),
        (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
          (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ)) =
      ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
      ∑ r ∈ q_odd.divisors.filter (fun r => Nat.lcm ℓ (k ^ 2) * r ∣ q_odd),
        (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
          (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ) := by
    rw [Finset.sum_filter]
    have h1 : ∀ r ∈ q_odd.divisors,
        (if Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r) then
          (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
            (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ) else 0) =
        ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
          (if Nat.lcm ℓ (k ^ 2) * r ∣ q_odd then
            (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ) else 0) := by
      intro r hr
      have hm := hmob r hr
      have hmul_val :
          (if Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r) then
            (Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ) else 0) =
          (if Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r) then (1 : ℂ) else 0) *
            ((Real.exp (-(Real.log ((Δ'.natAbs : ℝ) / ((2 ^ e * g * r * D : ℕ) : ℝ))) ^ 2) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) (seamSqfCore r) : ℂ)) := by split_ifs <;> ring
      rw [hmul_val, hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_filter]
  rw [hstep_r]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  -- Bijection `r ∈ q_odd.divisors.filter (lcm * r ∣ q_odd)` ↔ `(m', r_sf)`
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun r _ => ⟨seamSqfRoot r, seamSqfCore r⟩) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_div, hlcm_r⟩
    have hr_dvd : r ∣ q_odd := Nat.dvd_of_mem_divisors hr_div
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have hr_odd : Odd r := by rcases hr_dvd with ⟨t, ht⟩; rw [ht] at hqo_odd; exact (Nat.odd_mul.mp hqo_odd).1
    have hfac := seamSqfRoot_sq_mul_core hr_pos
    have hodd_rc := seamSqfRoot_core_odd hr_pos hr_odd
    have hm'_pos : 1 ≤ seamSqfRoot r := by rcases hodd_rc.1 with ⟨t, ht⟩; omega
    have hm'_le : seamSqfRoot r ≤ B_s := by
      by_contra hgt; push Not at hgt
      have hm2 : seamSqfRoot r ^ 2 ∣ q_odd := dvd_trans ⟨seamSqfCore r, hfac.symm⟩ hr_dvd
      have hbad := hgood.2.2.2.2.2 (seamSqfRoot r) hgt
      rw [← hm₀_eq] at hbad; exact hbad hm2
    have hrsf_pos : 1 ≤ seamSqfCore r := by rcases hodd_rc.2 with ⟨t, ht⟩; omega
    have hrsf_le : seamSqfCore r ≤ 2 * L ^ 2 := by
      have hd1 : seamSqfCore r ∣ q_odd := dvd_trans ⟨seamSqfRoot r ^ 2, by rw [mul_comm, hfac]⟩ hr_dvd
      have hd2 : q_odd ∣ (z2Det z₁ z₂).natAbs := by
        rw [hdet_na, ← hΔ'_fac_g, ← hm₀_fac]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left q_odd _) _) _
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hgood.1) (dvd_trans hd1 hd2)).trans hdet_le
    have hdvd_Δ' : 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * seamSqfRoot r ^ 2 * seamSqfCore r ∣ Δ'.natAbs := by
      rw [← hΔ'_fac_g, ← hm₀_fac]
      have h1 : 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * seamSqfRoot r ^ 2 * seamSqfCore r =
          g * (2 ^ e * (Nat.lcm ℓ (k ^ 2) * r)) := by
        calc 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * seamSqfRoot r ^ 2 * seamSqfCore r
            = g * (2 ^ e * (Nat.lcm ℓ (k ^ 2) * (seamSqfRoot r ^ 2 * seamSqfCore r))) := by ring
          _ = g * (2 ^ e * (Nat.lcm ℓ (k ^ 2) * r)) := by rw [hfac]
      rw [h1]
      exact Nat.mul_dvd_mul_left g (Nat.mul_dvd_mul_left (2 ^ e) hlcm_r)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hodd_rc.1⟩,
      Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hrsf_pos, hrsf_le, hodd_rc.2, seamSqfCore_squarefree hr_pos⟩,
        hdvd_Δ', h2e1_not_dvd⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := seamSqfRoot_sq_mul_core (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₁).1) (by omega))
    have h2 := seamSqfRoot_sq_mul_core (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₂).1) (by omega))
    have hf1 : seamSqfRoot r₁ = seamSqfRoot r₂ := congrArg Sigma.fst heq
    have hf2 : seamSqfCore r₁ = seamSqfCore r₂ := by simpa [heq] using congrArg Sigma.snd heq
    rw [← h1, ← h2, hf1, hf2]
  · rintro ⟨m', r_sf⟩ hmr
    rcases Finset.mem_sigma.mp hmr with ⟨hm', hrsf⟩
    rcases Finset.mem_filter.mp hm' with ⟨hm'_Icc, hm'_odd⟩
    rcases Finset.mem_filter.mp hrsf with ⟨hrsf_os, hdvd_Δ', _⟩
    have hrsf_m := mem_oddSqf_iff.mp hrsf_os
    have hm'_pos : 1 ≤ m' := (Finset.mem_Icc.mp hm'_Icc).1
    have hlcm_dvd : Nat.lcm ℓ (k ^ 2) * (m' ^ 2 * r_sf) ∣ q_odd := by
      have h1 : g * (2 ^ e * (Nat.lcm ℓ (k ^ 2) * (m' ^ 2 * r_sf))) ∣ g * (2 ^ e * q_odd) := by
        rw [hm₀_fac, hΔ'_fac_g]
        have hrew : g * (2 ^ e * (Nat.lcm ℓ (k ^ 2) * (m' ^ 2 * r_sf))) =
            2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf := by ring
        rwa [hrew]
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ e)).mp
        ((Nat.mul_dvd_mul_iff_left (by omega : 0 < g)).mp h1)
    have hr_dvd : m' ^ 2 * r_sf ∣ q_odd := dvd_trans (dvd_mul_left _ _) hlcm_dvd
    refine ⟨m' ^ 2 * r_sf, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, by omega⟩, hlcm_dvd⟩, ?_⟩
    -- Uniqueness of `(seamSqfRoot, seamSqfCore)` for `m' ^ 2 * r_sf`
    have hr_pos : 1 ≤ m' ^ 2 * r_sf := Nat.mul_pos (by positivity) hrsf_m.1
    have hfac_eq : seamSqfRoot (m' ^ 2 * r_sf) ^ 2 * seamSqfCore (m' ^ 2 * r_sf) = m' ^ 2 * r_sf :=
      seamSqfRoot_sq_mul_core hr_pos
    have huniq_fac : ∀ p : ℕ, (seamSqfRoot (m' ^ 2 * r_sf)).factorization p = m'.factorization p ∧
        (seamSqfCore (m' ^ 2 * r_sf)).factorization p = r_sf.factorization p := by
      intro p
      have hne1 : seamSqfRoot (m' ^ 2 * r_sf) ≠ 0 := by
        have := (seamSqfRoot_core_odd hr_pos ((hm'_odd.pow).mul hrsf_m.2.2.1)).1
        rcases this with ⟨t, ht⟩; omega
      have hne2 : seamSqfCore (m' ^ 2 * r_sf) ≠ 0 := by
        have := (seamSqfRoot_core_odd hr_pos ((hm'_odd.pow).mul hrsf_m.2.2.1)).2
        rcases this with ⟨t, ht⟩; omega
      have hne3 : m' ≠ 0 := by omega
      have hne4 : r_sf ≠ 0 := Nat.ne_of_gt hrsf_m.1
      have hfeq := congrArg (fun x => x.factorization p) hfac_eq
      rw [Nat.factorization_mul (pow_ne_zero 2 hne1) hne2, Nat.factorization_mul (pow_ne_zero 2 hne3) hne4,
        Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfeq
      have hle1 : (seamSqfCore (m' ^ 2 * r_sf)).factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hne2).mp (seamSqfCore_squarefree hr_pos) p
      have hle2 : r_sf.factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hne4).mp hrsf_m.2.2.2 p
      omega
    have hm_eq : seamSqfRoot (m' ^ 2 * r_sf) = m' := by
      have hne1 : seamSqfRoot (m' ^ 2 * r_sf) ≠ 0 := by
        have := (seamSqfRoot_core_odd hr_pos ((hm'_odd.pow).mul hrsf_m.2.2.1)).1
        rcases this with ⟨t, ht⟩; omega
      exact Nat.eq_of_factorization_eq hne1 (by omega) (fun p => (huniq_fac p).1)
    have hr_eq : seamSqfCore (m' ^ 2 * r_sf) = r_sf := by
      have hne2 : seamSqfCore (m' ^ 2 * r_sf) ≠ 0 := by
        have := (seamSqfRoot_core_odd hr_pos ((hm'_odd.pow).mul hrsf_m.2.2.1)).2
        rcases this with ⟨t, ht⟩; omega
      exact Nat.eq_of_factorization_eq hne2 (Nat.ne_of_gt hrsf_m.1) (fun p => (huniq_fac p).2)
    exact Sigma.ext hm_eq (heq_of_eq hr_eq)
  · intro r hr
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1) (by omega)
    have hfac := seamSqfRoot_sq_mul_core hr_pos
    have hrew : 2 ^ e * g * r * D = 2 ^ e * g * seamSqfRoot r ^ 2 * seamSqfCore r * D := by
      calc 2 ^ e * g * r * D = 2 ^ e * g * (seamSqfRoot r ^ 2 * seamSqfCore r) * D := by rw [hfac]
        _ = 2 ^ e * g * seamSqfRoot r ^ 2 * seamSqfCore r * D := by ring
    rw [hrew]

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
