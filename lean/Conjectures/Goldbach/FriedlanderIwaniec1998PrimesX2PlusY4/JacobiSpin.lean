import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MainTermAsymptotic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianFactorization

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- The Friedlander-Iwaniec spin symbol of a Gaussian integer w: jacobiSym w.im |w.re|. -/
def gSpin (w : GaussianInt) : ℤ :=
  jacobiSym w.im w.re.natAbs

/-- For a primitive Gaussian integer w, its spin squares to 1. -/
lemma gSpin_sq_eq_one {w : GaussianInt} (hprim : IsPrimitive w) : gSpin w ^ 2 = 1 := by
  unfold gSpin
  apply jacobiSym.sq_one
  have hgcd : Int.gcd w.im w.re.natAbs = 1 := by
    have h1 : Int.gcd w.re w.im = 1 := hprim
    have h2 : Int.gcd w.im w.re = 1 := by rwa [Int.gcd_comm]
    rw [Int.gcd_def] at h2 ⊢
    simpa [Int.natAbs_abs] using h2
  exact hgcd

/-- Fundamental Friedlander-Iwaniec spin relation:
if w is primitive, (w * z).im = b^2, and gcd(b, |w.re|) = 1, then
jacobiSym z.re |w.re| = gSpin w. -/
theorem spin_eq_jacobi_of_mul_im_eq_sq {w z : GaussianInt} {b : ℕ}
    (hprim : IsPrimitive w) (him : (w * z).im = (b : ℤ) ^ 2)
    (hcop_b : Int.gcd (b : ℤ) w.re.natAbs = 1) :
    jacobiSym z.re w.re.natAbs = gSpin w := by
  have hmod : (w.im * z.re) % (w.re.natAbs : ℤ) = ((b : ℤ) ^ 2) % (w.re.natAbs : ℤ) := by
    rw [← him, gmul_im]
    have hdvd : (w.re.natAbs : ℤ) ∣ w.re * z.im := by
      have h1 : (w.re.natAbs : ℤ) ∣ w.re := Int.natAbs_dvd_self
      exact dvd_mul_of_dvd_left h1 z.im
    rcases hdvd with ⟨k, hk⟩
    have heq : w.re * z.im + w.im * z.re = w.im * z.re + (w.re.natAbs : ℤ) * k := by
      rw [hk]; ring
    rw [heq, Int.add_mul_emod_self_left]
  have hj_eq : jacobiSym (w.im * z.re) w.re.natAbs = jacobiSym ((b : ℤ) ^ 2) w.re.natAbs :=
    jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop_b] at hj_eq
  have hsq : gSpin w ^ 2 = 1 := gSpin_sq_eq_one hprim
  unfold gSpin at hsq ⊢
  calc jacobiSym z.re w.re.natAbs
      = 1 * jacobiSym z.re w.re.natAbs := (one_mul _).symm
    _ = (jacobiSym w.im w.re.natAbs ^ 2) * jacobiSym z.re w.re.natAbs := by rw [hsq]
    _ = jacobiSym w.im w.re.natAbs * (jacobiSym w.im w.re.natAbs * jacobiSym z.re w.re.natAbs) := by
        ring
    _ = jacobiSym w.im w.re.natAbs * 1 := by rw [hj_eq]
    _ = jacobiSym w.im w.re.natAbs := mul_one _

/-- General Cauchy-Schwarz bound for a bilinear form. -/
theorem bilinear_sq_le_cauchy_schwarz {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (α : ι → ℝ) (β : κ → ℝ) (K : ι → κ → ℝ) :
    (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 2 ≤
      (∑ m ∈ S, α m ^ 2) *
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, |β n₁ * β n₂| * |∑ m ∈ S, K m n₁ * K m n₂| := by
  have h1 : (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) =
      ∑ m ∈ S, α m * (∑ n ∈ T, β n * K m n) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S α (fun m => ∑ n ∈ T, β n * K m n)
  have hexpand : (∑ m ∈ S, (∑ n ∈ T, β n * K m n) ^ 2) =
      ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂) := by
    have hsq : ∀ m ∈ S, (∑ n ∈ T, β n * K m n) ^ 2 =
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (K m n₁ * K m n₂) := by
      intro m _
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro n₁ _
      apply Finset.sum_congr rfl
      intro n₂ _
      ring
    rw [Finset.sum_congr rfl hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n₂ _
    rw [Finset.mul_sum]
  have hle_abs : (∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂)) ≤
      ∑ n₁ ∈ T, ∑ n₂ ∈ T, |β n₁ * β n₂| * |∑ m ∈ S, K m n₁ * K m n₂| := by
    apply Finset.sum_le_sum
    intro n₁ _
    apply Finset.sum_le_sum
    intro n₂ _
    rw [← abs_mul]
    exact le_abs_self _
  have hα_nonneg : 0 ≤ ∑ m ∈ S, α m ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc (∑ m ∈ S, α m * ∑ n ∈ T, β n * K m n) ^ 2
      ≤ (∑ m ∈ S, α m ^ 2) * ∑ m ∈ S, (∑ n ∈ T, β n * K m n) ^ 2 := hcs
    _ = (∑ m ∈ S, α m ^ 2) *
          ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * ∑ m ∈ S, K m n₁ * K m n₂ := by rw [hexpand]
    _ ≤ (∑ m ∈ S, α m ^ 2) *
          ∑ n₁ ∈ T, ∑ n₂ ∈ T, |β n₁ * β n₂| * |∑ m ∈ S, K m n₁ * K m n₂| :=
        mul_le_mul_of_nonneg_left hle_abs hα_nonneg

/-- Double Cauchy-Schwarz fourth-moment bound for a general bilinear form. -/
theorem bilinear_fourth_le_double_cs {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (α : ι → ℝ) (β : κ → ℝ) (K : ι → κ → ℝ) :
    (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 4 ≤
      (∑ m ∈ S, α m ^ 2) ^ 2 * (∑ n ∈ T, β n ^ 2) ^ 2 *
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, K m₁ n * K m₂ n) ^ 2 := by
  have hstep1 : (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 2 ≤
      (∑ m ∈ S, α m ^ 2) *
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂) := by
    have h1 : (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) =
        ∑ m ∈ S, α m * (∑ n ∈ T, β n * K m n) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [h1]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S α (fun m => ∑ n ∈ T, β n * K m n)
    have hexpand : (∑ m ∈ S, (∑ n ∈ T, β n * K m n) ^ 2) =
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂) := by
      have hsq : ∀ m ∈ S, (∑ n ∈ T, β n * K m n) ^ 2 =
          ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (K m n₁ * K m n₂) := by
        intro m _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro n₁ _
        apply Finset.sum_congr rfl
        intro n₂ _
        ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₂ _
      rw [Finset.mul_sum]
    rwa [hexpand] at hcs
  have hstep2 : (∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂)) ^ 2 ≤
      (∑ n ∈ T, β n ^ 2) ^ 2 *
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, K m₁ n * K m₂ n) ^ 2 := by
    have hprod : (∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂)) =
        ∑ p ∈ T ×ˢ T, (β p.1 * β p.2) * (∑ m ∈ S, K m p.1 * K m p.2) := by
      rw [Finset.sum_product]
    rw [hprod]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (T ×ˢ T)
      (fun p => β p.1 * β p.2) (fun p => ∑ m ∈ S, K m p.1 * K m p.2)
    have hβ_sq : (∑ p ∈ T ×ˢ T, (β p.1 * β p.2) ^ 2) = (∑ n ∈ T, β n ^ 2) ^ 2 := by
      rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro n₁ _
      apply Finset.sum_congr rfl
      intro n₂ _
      ring
    have hK_sq : (∑ p ∈ T ×ˢ T, (∑ m ∈ S, K m p.1 * K m p.2) ^ 2) =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, K m₁ n * K m₂ n) ^ 2 := by
      rw [Finset.sum_product]
      have hinner : ∀ n₁ ∈ T, ∀ n₂ ∈ T, (∑ m ∈ S, K m n₁ * K m n₂) ^ 2 =
          ∑ m₁ ∈ S, ∑ m₂ ∈ S, (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
        intro n₁ _ n₂ _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro m₁ _
        apply Finset.sum_congr rfl
        intro m₂ _
        ring
      have hrew : (∑ n₁ ∈ T, ∑ n₂ ∈ T, (∑ m ∈ S, K m n₁ * K m n₂) ^ 2) =
          ∑ n₁ ∈ T, ∑ n₂ ∈ T, ∑ m₁ ∈ S, ∑ m₂ ∈ S, (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
        apply Finset.sum_congr rfl
        intro n₁ hn₁
        apply Finset.sum_congr rfl
        intro n₂ hn₂
        exact hinner n₁ hn₁ n₂ hn₂
      rw [hrew]
      have hswap1 : (∑ n₁ ∈ T, ∑ n₂ ∈ T, ∑ m₁ ∈ S, ∑ m₂ ∈ S,
            (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂)) =
          ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ n₁ ∈ T, ∑ n₂ ∈ T,
            (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
        calc (∑ n₁ ∈ T, ∑ n₂ ∈ T, ∑ m₁ ∈ S, ∑ m₂ ∈ S,
              (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂))
            = ∑ n₁ ∈ T, ∑ m₁ ∈ S, ∑ n₂ ∈ T, ∑ m₂ ∈ S,
                (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
              apply Finset.sum_congr rfl; intro n₁ _; rw [Finset.sum_comm]
          _ = ∑ m₁ ∈ S, ∑ n₁ ∈ T, ∑ n₂ ∈ T, ∑ m₂ ∈ S,
                (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := Finset.sum_comm
          _ = ∑ m₁ ∈ S, ∑ n₁ ∈ T, ∑ m₂ ∈ S, ∑ n₂ ∈ T,
                (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
              apply Finset.sum_congr rfl; intro m₁ _
              apply Finset.sum_congr rfl; intro n₁ _
              rw [Finset.sum_comm]
          _ = ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ n₁ ∈ T, ∑ n₂ ∈ T,
                (K m₁ n₁ * K m₂ n₁) * (K m₁ n₂ * K m₂ n₂) := by
              apply Finset.sum_congr rfl; intro m₁ _; rw [Finset.sum_comm]
      rw [hswap1]
      apply Finset.sum_congr rfl
      intro m₁ _
      apply Finset.sum_congr rfl
      intro m₂ _
      rw [sq, Finset.sum_mul_sum]
    rw [hβ_sq, hK_sq] at hcs2
    exact hcs2
  have hpow4 : (∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 4 =
      ((∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 2) ^ 2 := by ring
  rw [hpow4]
  have hsq_le : ((∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 2) ^ 2 ≤
      ((∑ m ∈ S, α m ^ 2) *
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hstep1 2
  rw [mul_pow] at hsq_le
  have hα_sq_nonneg : 0 ≤ (∑ m ∈ S, α m ^ 2) ^ 2 := sq_nonneg _
  calc ((∑ m ∈ S, ∑ n ∈ T, α m * β n * K m n) ^ 2) ^ 2
      ≤ (∑ m ∈ S, α m ^ 2) ^ 2 *
          (∑ n₁ ∈ T, ∑ n₂ ∈ T, (β n₁ * β n₂) * (∑ m ∈ S, K m n₁ * K m n₂)) ^ 2 := hsq_le
    _ ≤ (∑ m ∈ S, α m ^ 2) ^ 2 *
          ((∑ n ∈ T, β n ^ 2) ^ 2 * ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, K m₁ n * K m₂ n) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 hα_sq_nonneg
    _ = (∑ m ∈ S, α m ^ 2) ^ 2 * (∑ n ∈ T, β n ^ 2) ^ 2 *
          ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, K m₁ n * K m₂ n) ^ 2 := by ring

/-- Specialization of the fourth-moment double Cauchy-Schwarz bound to the Jacobi symbol. -/
theorem jacobi_bilinear_fourth_le (S : Finset ℤ) (T : Finset ℕ) (α : ℤ → ℝ) (β : ℕ → ℝ) :
    (∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym m n : ℝ)) ^ 4 ≤
      (∑ m ∈ S, α m ^ 2) ^ 2 * (∑ n ∈ T, β n ^ 2) ^ 2 *
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, (jacobiSym (m₁ * m₂) n : ℝ)) ^ 2 := by
  have h := bilinear_fourth_le_double_cs S T α β (fun m n => (jacobiSym m n : ℝ))
  have hrew : (∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, (jacobiSym m₁ n : ℝ) * (jacobiSym m₂ n : ℝ)) ^ 2) =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, (∑ n ∈ T, (jacobiSym (m₁ * m₂) n : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro m₁ _
    apply Finset.sum_congr rfl
    intro m₂ _
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [jacobiSym.mul_left, Int.cast_mul]
  rwa [hrew] at h

/-- Squarefree core of a natural number n >= 1: product of primes dividing n with odd exponent. -/
def sqfCore (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

/-- Every n >= 1 factors as sqfCore n * k^2 for some k >= 1. -/
lemma eq_sqfCore_mul_sq {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, n = sqfCore n * k ^ 2 := by
  set k := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨k, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  rw [hsupp] at hprod
  have hk2 : k ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2)) := by
    dsimp only [k]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, mul_comm]
  have hcore : sqfCore n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    unfold sqfCore
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hodd : Odd (n.factorization p)
    · have hmod : n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
      simp [hodd, hmod]
    · have hmod : n.factorization p % 2 = 0 := by
        have := Nat.odd_iff.not.mp hodd
        omega
      simp [hodd, hmod]
  rw [hcore, hk2, ← Finset.prod_mul_distrib]
  symm
  calc ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) * p ^ (2 * (n.factorization p / 2))
      = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2 + 2 * (n.factorization p / 2)) := by
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_add]
    _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p _
        congr 1
        have := Nat.mod_add_div (n.factorization p) 2
        omega
    _ = n := hprod

/-- If m₁ * m₂ is a perfect square (with m₁, m₂ >= 1), then sqfCore m₁ = sqfCore m₂. -/
lemma sqfCore_eq_of_isSquare_mul {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hsq : IsSquare (m₁ * m₂)) : sqfCore m₁ = sqfCore m₂ := by
  rcases hsq with ⟨r, hr⟩
  unfold sqfCore
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  have hparity : ∀ q : ℕ, Nat.Prime q →
      (Odd (m₁.factorization q) ↔ Odd (m₂.factorization q)) := by
    intro q hq
    have hmul := Nat.factorization_mul hm₁.ne' hm₂.ne'
    have hfac_eq : (m₁ * m₂).factorization q = (r * r).factorization q := by rw [hr]
    rw [hmul, Finsupp.add_apply] at hfac_eq
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp at hr
      omega
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply] at hfac_eq
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  constructor
  · rintro ⟨⟨hp, hpm1, _⟩, hodd1⟩
    have hodd2 : Odd (m₂.factorization p) := (hparity p hp).mp hodd1
    have hne0 : m₂.factorization p ≠ 0 := by
      intro h0; rw [h0] at hodd2; exact Nat.not_odd_zero hodd2
    have hpm2 : p ∣ m₂ := Nat.dvd_of_factorization_pos hne0
    exact ⟨⟨hp, hpm2, hm₂.ne'⟩, hodd2⟩
  · rintro ⟨⟨hp, hpm2, _⟩, hodd2⟩
    have hodd1 : Odd (m₁.factorization p) := (hparity p hp).mpr hodd2
    have hne0 : m₁.factorization p ≠ 0 := by
      intro h0; rw [h0] at hodd1; exact Nat.not_odd_zero hodd1
    have hpm1 : p ∣ m₁ := Nat.dvd_of_factorization_pos hne0
    exact ⟨⟨hp, hpm1, hm₁.ne'⟩, hodd1⟩

/-- Diagonal bound: the number of pairs (m₁, m₂) in [1, M]^2 with m₁ * m₂ a square
is at most M * (log M + 1). -/
theorem count_square_products_le {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card : ℝ) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hnat : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card ≤
      ∑ s ∈ Finset.Icc 1 M, (Nat.sqrt (M / s)) ^ 2 := by
    have hsub : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2)) ⊆
        (Finset.Icc 1 M).biUnion (fun s =>
          ((Finset.Icc 1 (Nat.sqrt (M / s))) ×ˢ (Finset.Icc 1 (Nat.sqrt (M / s)))).image
            (fun k => (s * k.1 ^ 2, s * k.2 ^ 2))) := by
      intro ⟨m₁, m₂⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
      rcases hmem with ⟨⟨⟨hm₁1, hm₁M⟩, ⟨hm₂1, hm₂M⟩⟩, hsq⟩
      obtain ⟨k₁, hk₁⟩ := eq_sqfCore_mul_sq (by omega : 0 < m₁)
      obtain ⟨k₂, hk₂⟩ := eq_sqfCore_mul_sq (by omega : 0 < m₂)
      have hcore_eq := sqfCore_eq_of_isSquare_mul (by omega : 0 < m₁) (by omega : 0 < m₂) hsq
      set s := sqfCore m₁
      have hs_pos : 0 < s := by
        by_contra h0
        have : s = 0 := by omega
        rw [this, zero_mul] at hk₁; omega
      have hs_le : s ≤ M := by
        have hk₁_pos : 1 ≤ k₁ ^ 2 := by
          by_contra h0
          have : k₁ ^ 2 = 0 := by omega
          rw [this, mul_zero] at hk₁; omega
        nlinarith
      have hk₁_pos : 1 ≤ k₁ := by
        by_contra h0
        have : k₁ = 0 := by omega
        rw [this] at hk₁; simp at hk₁; omega
      have hk₂_pos : 1 ≤ k₂ := by
        by_contra h0
        have : k₂ = 0 := by omega
        rw [this] at hk₂; simp at hk₂; omega
      have hk₁_le : k₁ ≤ Nat.sqrt (M / s) := by
        rw [Nat.le_sqrt]
        have h1 : s * (k₁ * k₁) ≤ M := by rw [← sq, ← hk₁]; exact hm₁M
        exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [mul_comm]; exact h1)
      have hk₂_le : k₂ ≤ Nat.sqrt (M / s) := by
        rw [Nat.le_sqrt]
        have h1 : s * (k₂ * k₂) ≤ M := by rw [← sq, hcore_eq, ← hk₂]; exact hm₂M
        exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [mul_comm]; exact h1)
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product]
      refine ⟨s, ⟨hs_pos, hs_le⟩, (k₁, k₂), ⟨⟨hk₁_pos, hk₁_le⟩, ⟨hk₂_pos, hk₂_le⟩⟩, ?_⟩
      ext
      · exact hk₁.symm
      · rw [hcore_eq]; exact hk₂.symm
    calc ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card
        ≤ ((Finset.Icc 1 M).biUnion (fun s =>
            ((Finset.Icc 1 (Nat.sqrt (M / s))) ×ˢ (Finset.Icc 1 (Nat.sqrt (M / s)))).image
              (fun k => (s * k.1 ^ 2, s * k.2 ^ 2)))).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.Icc 1 M,
            (((Finset.Icc 1 (Nat.sqrt (M / s))) ×ˢ (Finset.Icc 1 (Nat.sqrt (M / s)))).image
              (fun k => (s * k.1 ^ 2, s * k.2 ^ 2))).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.Icc 1 M,
            ((Finset.Icc 1 (Nat.sqrt (M / s))) ×ˢ (Finset.Icc 1 (Nat.sqrt (M / s)))).card := by
          apply Finset.sum_le_sum
          intro s _
          exact Finset.card_image_le
      _ = ∑ s ∈ Finset.Icc 1 M, (Nat.sqrt (M / s)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.card_product, Nat.card_Icc]
          simp [sq]
  have hcast : (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 M, ((Nat.sqrt (M / s) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card : ℝ)
      ≤ ∑ s ∈ Finset.Icc 1 M, ((Nat.sqrt (M / s) ^ 2 : ℕ) : ℝ) := hcast
    _ ≤ ∑ s ∈ Finset.Icc 1 M, (M : ℝ) * ((1 : ℝ) / (s : ℝ)) := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_Icc] at hs
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hsq_le : Nat.sqrt (M / s) ^ 2 ≤ M / s := by
          rw [sq]; exact Nat.sqrt_le (M / s)
        have hdiv : ((M / s : ℕ) : ℝ) ≤ (M : ℝ) * ((1 : ℝ) / (s : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ hs_pos]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le M s)
        exact le_trans (by exact_mod_cast hsq_le) hdiv
    _ = (M : ℝ) * ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one M hM) (Nat.cast_nonneg M)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
