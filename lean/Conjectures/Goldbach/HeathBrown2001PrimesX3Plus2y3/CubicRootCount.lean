import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EisensteinRing

/-!
# Local Root Count rho(p) for x^3 = 2 mod p and Gauss's Cubic Reciprocity for 2

Establishes the exact identity for every prime p >= 5:
  (cubicRootCount p : C) = 1 + chi3NormCoeff p
where chi3NormCoeff n = sum_{z primary, norm z = n} chi3 z.

Proof outline for p = 1 mod 3:
1. Pick a primitive cube root of unity zeta in ZMod p and define the cubic character
   chi : ZMod p -> EisInt via x^((p-1)/3) in {1, zeta, zeta^2}.
2. Form the Jacobi sum J = sum_{x : ZMod p} chi(x) * chi(1 - x) in EisInt.
3. Prove J * conj J = p (so norm J = p) by elementary finite-sum reindexing.
4. Prove J = chi(2) mod 2 via the involution x |-> 1 - x (unique fixed point 2^(-1)).
5. Prove J = -1 mod 3 via the 3-cycle x |-> 1 - x^(-1) (exactly 2 fixed points -zeta, -zeta^2).
6. Setting pi = -J yields a primary Eisenstein prime of norm p with chi3(pi) = toComplex(chi 2),
   and UFD uniqueness in EisInt shows {pi, conj pi} are the ONLY primary elements of norm p.
-/

namespace HeathBrown2001

open Finset

/-- Number of solutions to x^3 = 2 in ZMod p. -/
def cubicRootCount (p : ℕ) : ℕ :=
  if h : p = 0 then 0
  else
    haveI : NeZero p := ⟨h⟩
    ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 3 = 2)).card

lemma cubicRootCount_two : cubicRootCount 2 = 1 := by decide
lemma cubicRootCount_three : cubicRootCount 3 = 1 := by decide

lemma cubicRootCount_eq_card {p : ℕ} [NeZero p] :
    cubicRootCount p = ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 3 = 2)).card := by
  unfold cubicRootCount
  simp [NeZero.ne p]

/-- For primes p = 2 mod 3, x |-> x^3 is a bijection on ZMod p, so cubicRootCount p = 1. -/
lemma cubicRootCount_eq_one_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    cubicRootCount p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cubicRootCount_eq_card]
  have hp2 := hp.two_le
  have hcop : Nat.Coprime 3 (p - 1) := by
    have h1 : (p - 1) % 3 = 1 := by omega
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro x y hxy
    dsimp only at hxy
    by_cases hy : y = 0
    · subst hy
      simp only [zero_pow (by norm_num : 3 ≠ 0)] at hxy
      exact eq_zero_of_pow_eq_zero hxy
    · have hdiv : (x / y) ^ 3 = 1 := by
        rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
      have hne : x / y ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hdiv
        exact zero_ne_one hdiv
      have hferm : (x / y) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
      have hord : orderOf (x / y) ∣ Nat.gcd 3 (p - 1) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hdiv) (orderOf_dvd_of_pow_eq_one hferm)
      rw [hcop.gcd_eq_one] at hord
      have h1 : orderOf (x / y) = 1 := Nat.dvd_one.mp hord
      have heq1 : x / y = 1 := orderOf_eq_one_iff.mp h1
      exact (div_eq_one_iff_eq hy).mp heq1
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 3) :=
    Finite.injective_iff_bijective.mp hinj
  obtain ⟨x0, hx0⟩ := hbij.2 (2 : ZMod p)
  have hfilt : (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2)) = {x0} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx; exact hinj (hx.trans hx0.symm)
    · rintro rfl; exact hx0
  rw [hfilt, card_singleton]

/-- No Eisenstein integer has norm congruent to 2 mod 3. -/
lemma norm_mod_three_ne_two (z : EisInt) : EisInt.norm z % 3 ≠ 2 := by
  unfold EisInt.norm
  have ha : z.a % 3 = 0 ∨ z.a % 3 = 1 ∨ z.a % 3 = 2 := by omega
  have hb : z.b % 3 = 0 ∨ z.b % 3 = 1 ∨ z.b % 3 = 2 := by omega
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 =
      ((z.a % 3) ^ 2 - (z.a % 3) * (z.b % 3) + (z.b % 3) ^ 2) % 3 := by
    simp only [sq]
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.a z.a, Int.mul_emod z.a z.b,
        Int.mul_emod z.b z.b, ← Int.sub_emod, ← Int.add_emod]
  rw [hmod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb]

/-- Finite set of all primary Eisenstein integers of norm n. -/
def primaryNormSet (n : ℕ) : Finset EisInt :=
  let B : ℤ := 2 * (n : ℤ)
  ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : EisInt))).filter
    (fun z => EisInt.IsPrimary z ∧ EisInt.norm z = (n : ℤ))

lemma mem_primaryNormSet_iff {n : ℕ} {z : EisInt} :
    z ∈ primaryNormSet n ↔ EisInt.IsPrimary z ∧ EisInt.norm z = (n : ℤ) := by
  unfold primaryNormSet
  simp only [mem_filter, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · exact fun h => h.2
  · rintro ⟨hp, hn⟩
    refine ⟨⟨z.a, z.b, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩, hp, hn⟩
    all_goals
      unfold EisInt.norm at hn
      have ha2 : 3 * z.a ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (z.a - 2 * z.b)]
      have hb2 : 3 * z.b ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (2 * z.a - z.b)]
      nlinarith [sq_nonneg (z.a - 1), sq_nonneg (z.a + 1), sq_nonneg (z.b - 1), sq_nonneg (z.b + 1)]

/-- Dirichlet series coefficient a_n = sum_{z primary, norm z = n} chi3(z). -/
noncomputable def chi3NormCoeff (n : ℕ) : ℂ :=
  ∑ z ∈ primaryNormSet n, EisInt.chi3 z

lemma primaryNormSet_eq_empty_of_mod_three_eq_two {n : ℕ} (hmod : n % 3 = 2) :
    primaryNormSet n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hn := (mem_primaryNormSet_iff.mp hz).2
  have h2 : EisInt.norm z % 3 = 2 := by omega
  exact norm_mod_three_ne_two z h2

lemma chi3NormCoeff_eq_zero_of_mod_three_eq_two {n : ℕ} (hmod : n % 3 = 2) :
    chi3NormCoeff n = 0 := by
  unfold chi3NormCoeff
  rw [primaryNormSet_eq_empty_of_mod_three_eq_two hmod, sum_empty]

section PrimeOneModThree

variable {p : ℕ} [Fact p.Prime]

/-- Existence of a primitive cube root of unity in ZMod p when p = 1 mod 3. -/
private lemma exists_cube_root_unity (hmod : p % 3 = 1) :
    ∃ ζ : ZMod p, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp2 := hp.two_le
  set k : ℕ := (p - 1) / 3
  have hk3 : 3 * k = p - 1 := by omega
  have hk_pos : 0 < k := by omega
  have hk_lt : k < p - 1 := by omega
  let ζu : (ZMod p)ˣ := g ^ k
  let ζ : ZMod p := (ζu : ZMod p)
  have hζ3 : ζ ^ 3 = 1 := by
    change ((ζu ^ 3 : (ZMod p)ˣ) : ZMod p) = 1
    have h1 : ζu ^ 3 = 1 := by
      dsimp [ζu]
      rw [← pow_mul, mul_comm, hk3, ← hord, pow_orderOf_eq_one]
    simp [h1]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hu1 : ζu = 1 := Units.ext h1
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have hle : p - 1 ≤ k := Nat.le_of_dvd hk_pos hdvd
    omega
  have hpoly : ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
        _ = 0 := by rw [hζ3, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hζ_ne
    · exact h0
  exact ⟨ζ, hζ3, hζ_ne, hpoly⟩

/-- Every nonzero x in ZMod p has x^((p-1)/3) in {1, ζ, ζ^2}. -/
private lemma pow_third_cases {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) {x : ZMod p} (hx : x ≠ 0) :
    x ^ ((p - 1) / 3) = 1 ∨ x ^ ((p - 1) / 3) = ζ ∨ x ^ ((p - 1) / 3) = ζ ^ 2 := by
  have hp : p.Prime := Fact.out
  set y : ZMod p := x ^ ((p - 1) / 3)
  have hy3 : y ^ 3 = 1 := by
    dsimp [y]
    rw [← pow_mul]
    have h3k : (p - 1) / 3 * 3 = p - 1 := by omega
    rw [h3k]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hfac : (y - 1) * (y - ζ) * (y - ζ ^ 2) = 0 := by
    calc (y - 1) * (y - ζ) * (y - ζ ^ 2)
        = (y ^ 3 - 1) - (y ^ 2 - y) * (ζ ^ 2 + ζ + 1) + (ζ ^ 3 - 1) * y - (ζ ^ 3 - 1) := by ring
      _ = 0 := by rw [hy3, hζ_poly, hζ3]; ring
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- Explicit cubic character chi : ZMod p -> EisInt associated to ζ. -/
private def cubicChar (ζ : ZMod p) (x : ZMod p) : EisInt :=
  if x = 0 then 0
  else if x ^ ((p - 1) / 3) = 1 then 1
  else if x ^ ((p - 1) / 3) = ζ then EisInt.omega
  else EisInt.omega ^ 2

private lemma cubicChar_zero (ζ : ZMod p) : cubicChar ζ 0 = 0 := by
  unfold cubicChar; simp

private lemma cubicChar_one {ζ : ZMod p} : cubicChar ζ 1 = 1 := by
  unfold cubicChar
  simp

private lemma cubicChar_eq_one_iff {ζ : ZMod p} {x : ZMod p} (hx : x ≠ 0) :
    cubicChar ζ x = 1 ↔ x ^ ((p - 1) / 3) = 1 := by
  unfold cubicChar
  simp only [hx, ↓reduceIte]
  split_ifs with h1 h2
  · simp [h1]
  · simp only [h1, iff_false]
    intro h
    have := congrArg EisInt.a h
    norm_num [EisInt.omega] at this
  · simp only [h1, iff_false]
    intro h
    have hsq : EisInt.omega ^ 2 = ⟨-1, -1⟩ := by rw [sq]; apply EisInt.ext <;> decide
    rw [hsq] at h
    have := congrArg EisInt.a h
    norm_num at this

private lemma cubicChar_mul {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0)
    (x y : ZMod p) :
    cubicChar ζ (x * y) = cubicChar ζ x * cubicChar ζ y := by
  by_cases hx : x = 0
  · subst hx; simp [cubicChar_zero]
  by_cases hy : y = 0
  · subst hy; simp [cubicChar_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
    intro h
    have : ζ = 1 := by
      calc ζ = ζ * 1 := (mul_one ζ).symm
        _ = ζ * ζ ^ 2 := by rw [h]
        _ = ζ ^ 3 := by ring
        _ = 1 := hζ3
    exact hζ_ne this
  have hζ2_neζ : ζ ^ 2 ≠ ζ := by
    intro h
    have : ζ * (ζ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hζ3; exact zero_ne_one hζ3
    · exact hζ_ne (sub_eq_zero.mp h1)
  have hpow : (x * y) ^ ((p - 1) / 3) = x ^ ((p - 1) / 3) * y ^ ((p - 1) / 3) := mul_pow _ _ _
  have hcx := pow_third_cases hmod hζ3 hζ_poly hx
  have hcy := pow_third_cases hmod hζ3 hζ_poly hy
  unfold cubicChar
  simp only [hx, hy, hxy, ↓reduceIte, hpow]
  rcases hcx with h1 | h1 | h1 <;> rcases hcy with h2 | h2 | h2 <;>
    simp only [h1, h2, mul_one, one_mul, ↓reduceIte, hζ_ne, hζ2_ne1, hζ2_neζ]
  · have hsq : ζ * ζ = ζ ^ 2 := (sq ζ).symm
    rw [hsq]
    simp only [hζ2_ne1, hζ2_neζ, ↓reduceIte]
    ring
  · have h3 : ζ * ζ ^ 2 = 1 := by
      calc ζ * ζ ^ 2 = ζ ^ 3 := by ring
        _ = 1 := hζ3
    simp only [h3, ↓reduceIte]
    calc (1 : EisInt) = EisInt.omega ^ 3 := EisInt.omega_cube.symm
      _ = EisInt.omega * EisInt.omega ^ 2 := by ring
  · have h3 : ζ ^ 2 * ζ = 1 := by
      calc ζ ^ 2 * ζ = ζ ^ 3 := by ring
        _ = 1 := hζ3
    simp only [h3, ↓reduceIte]
    calc (1 : EisInt) = EisInt.omega ^ 3 := EisInt.omega_cube.symm
      _ = EisInt.omega ^ 2 * EisInt.omega := by ring
  · have h4 : ζ ^ 2 * ζ ^ 2 = ζ := by
      calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [hζ3, one_mul]
    simp only [h4, hζ_ne, ↓reduceIte]
    calc EisInt.omega = EisInt.omega ^ 3 * EisInt.omega := by rw [EisInt.omega_cube, one_mul]
      _ = EisInt.omega ^ 2 * EisInt.omega ^ 2 := by ring

private lemma cubicChar_neg_one {ζ : ZMod p} (hmod : p % 3 = 1) :
    cubicChar ζ (-1) = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have heven : Even ((p - 1) / 3) := by
    refine ⟨(p - 1) / 6, ?_⟩
    omega
  have hneg_ne : (-1 : ZMod p) ≠ 0 := by
    intro h
    have : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero this
  rw [cubicChar_eq_one_iff hneg_ne]
  exact Even.neg_one_pow heven

private lemma cubicChar_pow_three {ζ : ZMod p} (hmod : p % 3 = 1)
    {x : ZMod p} (hx : x ≠ 0) :
    cubicChar ζ (x ^ 3) = 1 := by
  have hp : p.Prime := Fact.out
  rw [cubicChar_eq_one_iff (pow_ne_zero 3 hx)]
  rw [← pow_mul]
  have h3k : 3 * ((p - 1) / 3) = p - 1 := by omega
  rw [h3k]
  exact ZMod.pow_card_sub_one_eq_one hx

private lemma cubicChar_mul_conj {ζ : ZMod p} {x : ZMod p} (hx : x ≠ 0) :
    cubicChar ζ x * EisInt.conj (cubicChar ζ x) = 1 := by
  unfold cubicChar
  simp only [hx, ↓reduceIte]
  split_ifs <;> apply EisInt.ext <;> decide

private lemma cubicChar_inv {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0)
    (x : ZMod p) :
    cubicChar ζ x⁻¹ = EisInt.conj (cubicChar ζ x) := by
  by_cases hx : x = 0
  · subst hx; rw [inv_zero, cubicChar_zero]; apply EisInt.ext <;> decide
  · have h1 : cubicChar ζ x * cubicChar ζ x⁻¹ = 1 := by
      rw [← cubicChar_mul hmod hζ3 hζ_ne hζ_poly, mul_inv_cancel₀ hx, cubicChar_one]
    have h2 : cubicChar ζ x * EisInt.conj (cubicChar ζ x) = 1 := cubicChar_mul_conj hx
    have hne : cubicChar ζ x ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma cubicChar_sq_eq_conj {ζ : ZMod p} (x : ZMod p) :
    cubicChar ζ x * cubicChar ζ x = EisInt.conj (cubicChar ζ x) := by
  unfold cubicChar
  split_ifs <;> apply EisInt.ext <;> decide

private lemma sum_cubicChar_eq_zero {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    (∑ x : ZMod p, cubicChar ζ x) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let a : ZMod p := (g : ZMod p)
  have ha_ne : a ≠ 0 := g.ne_zero
  have ha_chi_ne1 : cubicChar ζ a ≠ 1 := by
    intro h1
    rw [cubicChar_eq_one_iff ha_ne] at h1
    have hu1 : g ^ ((p - 1) / 3) = 1 := Units.ext (by simpa [a] using h1)
    have hdvd : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have hle : p - 1 ≤ (p - 1) / 3 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
    have := hp.two_le
    omega
  have hshift : (∑ x : ZMod p, cubicChar ζ (a * x)) = ∑ x : ZMod p, cubicChar ζ x := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha_ne) _ _ (fun x => rfl)
  have hmul : (∑ x : ZMod p, cubicChar ζ (a * x)) = cubicChar ζ a * ∑ x : ZMod p, cubicChar ζ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => cubicChar_mul hmod hζ3 hζ_ne hζ_poly a x)
  have h0 : (cubicChar ζ a - 1) * (∑ x : ZMod p, cubicChar ζ x) = 0 := by
    linear_combination hmul.symm.trans hshift
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h) ha_chi_ne1
  · exact h

/-- Inner correlation sum S(t) = sum_x chi(x) * conj(chi(x + t)) = -1 for t != 0. -/
private lemma sum_cubicChar_shift_eq_neg_one {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0)
    {t : ZMod p} (ht : t ≠ 0) :
    (∑ x : ZMod p, cubicChar ζ x * EisInt.conj (cubicChar ζ (x + t))) = -1 := by
  -- Change variable x = t * u
  have h1 : (∑ x : ZMod p, cubicChar ζ x * EisInt.conj (cubicChar ζ (x + t))) =
      ∑ u : ZMod p, cubicChar ζ u * EisInt.conj (cubicChar ζ (u + 1)) := by
    refine (Fintype.sum_equiv (Equiv.mulLeft₀ t ht) _ _ (fun u => ?_)).symm
    simp only [Equiv.mulLeft₀_apply]
    symm
    have hfac : t * u + t = t * (u + 1) := by ring
    rw [hfac, cubicChar_mul hmod hζ3 hζ_ne hζ_poly, cubicChar_mul hmod hζ3 hζ_ne hζ_poly,
        EisInt.conj_mul]
    calc cubicChar ζ t * cubicChar ζ u * (EisInt.conj (cubicChar ζ t) * EisInt.conj (cubicChar ζ (u + 1)))
        = (cubicChar ζ t * EisInt.conj (cubicChar ζ t)) *
          (cubicChar ζ u * EisInt.conj (cubicChar ζ (u + 1))) := by ring
      _ = 1 * (cubicChar ζ u * EisInt.conj (cubicChar ζ (u + 1))) := by rw [cubicChar_mul_conj ht]
      _ = cubicChar ζ u * EisInt.conj (cubicChar ζ (u + 1)) := one_mul _
  rw [h1]
  -- Drop u = -1 (where u + 1 = 0) and apply bijection u |-> u / (u + 1)
  have hdrop : (∑ u : ZMod p, cubicChar ζ u * EisInt.conj (cubicChar ζ (u + 1))) =
      ∑ u ∈ Finset.univ.erase (-1 : ZMod p), cubicChar ζ (u / (u + 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod p))]
    have hzero : cubicChar ζ (-1) * EisInt.conj (cubicChar ζ (-1 + 1)) = 0 := by
      have hz0 : EisInt.conj (cubicChar ζ 0) = 0 := by
        rw [cubicChar_zero]; apply EisInt.ext <;> decide
      rw [neg_add_cancel, hz0, mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [div_eq_mul_inv, cubicChar_mul hmod hζ3 hζ_ne hζ_poly,
        cubicChar_inv hmod hζ3 hζ_ne hζ_poly]
  rw [hdrop]
  -- Bijection between univ.erase (-1) and univ.erase 1 via u |-> u / (u + 1)
  have hbij : (∑ u ∈ Finset.univ.erase (-1 : ZMod p), cubicChar ζ (u / (u + 1))) =
      ∑ v ∈ Finset.univ.erase (1 : ZMod p), cubicChar ζ v := by
    refine Finset.sum_bij (fun u _ => u / (u + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      have hu1 : u + 1 ≠ 0 := by
        intro h; exact (Finset.mem_erase.mp hu).1 (eq_neg_of_add_eq_zero_left h)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hmul := (div_eq_one_iff_eq hu1).mp heq
      have : (0 : ZMod p) = 1 := by linear_combination hmul
      exact zero_ne_one this
    · intro u1 hu1 u2 hu2 heq
      have h1ne : u1 + 1 ≠ 0 := fun h => (Finset.mem_erase.mp hu1).1 (eq_neg_of_add_eq_zero_left h)
      have h2ne : u2 + 1 ≠ 0 := fun h => (Finset.mem_erase.mp hu2).1 (eq_neg_of_add_eq_zero_left h)
      have hcross : u1 * (u2 + 1) = u2 * (u1 + 1) := (div_eq_div_iff h1ne h2ne).mp heq
      linear_combination hcross
    · intro v hv
      have hv1 : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hv).1)
      refine ⟨v / (1 - v), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro heq
        have hmul : v = -(1 - v) := by
          have := (div_eq_iff hv1).mp heq
          linear_combination this
        have : (1 : ZMod p) = 0 := by linear_combination hmul
        exact one_ne_zero this
      · field_simp [hv1]
        ring
  rw [hbij]
  have hsum0 := sum_cubicChar_eq_zero hmod hζ3 hζ_ne hζ_poly
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), cubicChar_one] at hsum0
  linear_combination hsum0

/-- The Jacobi sum J = sum_{x : ZMod p} chi(x) * chi(1 - x) in Z[omega]. -/
private def jacobiSum (ζ : ZMod p) : EisInt :=
  ∑ x : ZMod p, cubicChar ζ x * cubicChar ζ (1 - x)

/-- Fundamental identity: J * conj J = p in Z[omega]. -/
private lemma jacobiSum_mul_conj {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    jacobiSum ζ * EisInt.conj (jacobiSum ζ) = (p : EisInt) := by
  have hconj_sum : EisInt.conj (jacobiSum ζ) =
      ∑ y : ZMod p, EisInt.conj (cubicChar ζ y) * EisInt.conj (cubicChar ζ (1 - y)) := by
    unfold jacobiSum
    have hadd : ∀ (s : Finset (ZMod p)) (f : ZMod p → EisInt),
        EisInt.conj (∑ i ∈ s, f i) = ∑ i ∈ s, EisInt.conj (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; apply EisInt.ext <;> decide
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.conj_add, ih]
    rw [hadd]
    refine Finset.sum_congr rfl (fun y _ => EisInt.conj_mul _ _)
  rw [hconj_sum]
  unfold jacobiSum
  rw [Finset.sum_mul_sum]
  have hconj0_eq : EisInt.conj (0 : EisInt) = 0 := by apply EisInt.ext <;> decide
  have hconj1_eq : EisInt.conj (1 : EisInt) = 1 := by apply EisInt.ext <;> decide
  -- Drop y = 0 since cubicChar ζ 0 = 0
  have hdrop_y : (∑ x : ZMod p, ∑ y : ZMod p,
        cubicChar ζ x * cubicChar ζ (1 - x) *
        (EisInt.conj (cubicChar ζ y) * EisInt.conj (cubicChar ζ (1 - y)))) =
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ x : ZMod p,
        cubicChar ζ x * cubicChar ζ (1 - x) *
        (EisInt.conj (cubicChar ζ y) * EisInt.conj (cubicChar ζ (1 - y))) := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp [cubicChar_zero, hconj0_eq]
  rw [hdrop_y]
  -- For each y != 0, substitute x = y * w
  have hsub : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
      (∑ x : ZMod p, cubicChar ζ x * cubicChar ζ (1 - x) *
        (EisInt.conj (cubicChar ζ y) * EisInt.conj (cubicChar ζ (1 - y)))) =
      ∑ w : ZMod p, cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))) := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    refine (Fintype.sum_equiv (Equiv.mulLeft₀ y hy0) _ _ (fun w => ?_)).symm
    simp only [Equiv.mulLeft₀_apply]
    symm
    rw [cubicChar_mul hmod hζ3 hζ_ne hζ_poly]
    calc cubicChar ζ y * cubicChar ζ w * cubicChar ζ (1 - y * w) *
          (EisInt.conj (cubicChar ζ y) * EisInt.conj (cubicChar ζ (1 - y)))
        = (cubicChar ζ y * EisInt.conj (cubicChar ζ y)) *
          (cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) := by ring
      _ = 1 * (cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) := by
          rw [cubicChar_mul_conj hy0]
      _ = _ := one_mul _
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  -- Add back y = 0 to the inner sum (whose contribution is 1, and sum_w chi(w) * 1 = 0!)
  have hadd_y0 : (∑ w : ZMod p, ∑ y ∈ Finset.univ.erase (0 : ZMod p),
        cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) =
      ∑ w : ZMod p, cubicChar ζ w *
        (∑ y : ZMod p, cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))) := by
    have h0 : (∑ w : ZMod p, cubicChar ζ w * (1 : EisInt)) = 0 := by
      simp [sum_cubicChar_eq_zero hmod hζ3 hζ_ne hζ_poly]
    have hsplit : ∀ w : ZMod p,
        (∑ y ∈ Finset.univ.erase (0 : ZMod p),
          cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) +
        cubicChar ζ w * 1 =
        cubicChar ζ w * (∑ y : ZMod p, cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))) := by
      intro w
      rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [zero_mul, sub_zero, cubicChar_one, hconj1_eq]
      ring
    calc (∑ w : ZMod p, ∑ y ∈ Finset.univ.erase (0 : ZMod p),
            cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))))
        = (∑ w : ZMod p, ∑ y ∈ Finset.univ.erase (0 : ZMod p),
            cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) +
          ∑ w : ZMod p, cubicChar ζ w * 1 := by rw [h0, add_zero]
      _ = ∑ w : ZMod p, ((∑ y ∈ Finset.univ.erase (0 : ZMod p),
            cubicChar ζ w * (cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) +
          cubicChar ζ w * 1) := by rw [← Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun w _ => hsplit w)
  rw [hadd_y0]
  -- Split w = 1 from the rest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
  -- For w = 1: inner sum is p - 1
  have hw1 : cubicChar ζ 1 *
      (∑ y : ZMod p, cubicChar ζ (1 - y * 1) * EisInt.conj (cubicChar ζ (1 - y))) =
      ((p - 1 : ℕ) : EisInt) := by
    rw [cubicChar_one, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    have h10 : cubicChar ζ (1 - 1 * 1) * EisInt.conj (cubicChar ζ (1 - 1)) = 0 := by
      simp [cubicChar_zero, hconj0_eq]
    rw [h10, zero_add]
    have hconst : ∀ y ∈ Finset.univ.erase (1 : ZMod p),
        cubicChar ζ (1 - y * 1) * EisInt.conj (cubicChar ζ (1 - y)) = 1 := by
      intro y hy
      have hne : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
      simpa using cubicChar_mul_conj (ζ := ζ) hne
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  -- For w != 1: if w = 0 then 0; if w != 0 then inner sum = -chi(w), giving -conj(chi(w))
  have hwne1 : (∑ w ∈ Finset.univ.erase (1 : ZMod p),
      cubicChar ζ w * (∑ y : ZMod p, cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)))) =
      1 := by
    have hterm : ∀ w ∈ Finset.univ.erase (1 : ZMod p),
        cubicChar ζ w * (∑ y : ZMod p, cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))) =
        -EisInt.conj (cubicChar ζ w) := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [cubicChar_zero, hconj0_eq]
      · have hw1_ne : w ≠ 1 := (Finset.mem_erase.mp hw).1
        -- Reindex z = 1 - y, so y = 1 - z, 1 - y * w = w * (z + (1 - w) / w)
        have hre : (∑ y : ZMod p, cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y))) =
            cubicChar ζ w * ∑ z : ZMod p,
              cubicChar ζ (z + (1 - w) / w) * EisInt.conj (cubicChar ζ z) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ (fun y => ?_)
          change cubicChar ζ (1 - y * w) * EisInt.conj (cubicChar ζ (1 - y)) =
              cubicChar ζ w * (cubicChar ζ ((1 - y) + (1 - w) / w) * EisInt.conj (cubicChar ζ (1 - y)))
          have halg : 1 - y * w = w * ((1 - y) + (1 - w) / w) := by
            field_simp [hw0]; ring
          rw [halg, cubicChar_mul hmod hζ3 hζ_ne hζ_poly, mul_assoc]
        -- Shift z -> z - (1 - w) / w to match sum_cubicChar_shift_eq_neg_one
        have ht_ne : -((1 - w) / w) ≠ 0 := by
          rw [neg_ne_zero]
          exact div_ne_zero (sub_ne_zero.mpr hw1_ne.symm) hw0
        have hshift_z : (∑ z : ZMod p, cubicChar ζ (z + (1 - w) / w) * EisInt.conj (cubicChar ζ z)) =
            ∑ u : ZMod p, cubicChar ζ u * EisInt.conj (cubicChar ζ (u + -((1 - w) / w))) := by
          refine Fintype.sum_equiv (Equiv.addRight ((1 - w) / w)) _ _ (fun z => ?_)
          change cubicChar ζ (z + (1 - w) / w) * EisInt.conj (cubicChar ζ z) =
              cubicChar ζ (z + (1 - w) / w) * EisInt.conj (cubicChar ζ (z + (1 - w) / w + -((1 - w) / w)))
          simp
        rw [hre, hshift_z, sum_cubicChar_shift_eq_neg_one hmod hζ3 hζ_ne hζ_poly ht_ne]
        rw [← mul_assoc, cubicChar_sq_eq_conj]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hconj0 : (∑ w : ZMod p, EisInt.conj (cubicChar ζ w)) = 0 := by
      have hadd : ∀ (s : Finset (ZMod p)) (f : ZMod p → EisInt),
          EisInt.conj (∑ i ∈ s, f i) = ∑ i ∈ s, EisInt.conj (f i) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hconj0_eq
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.conj_add, ih]
      rw [← hadd, sum_cubicChar_eq_zero hmod hζ3 hζ_ne hζ_poly]
      exact hconj0_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), cubicChar_one, hconj1_eq] at hconj0
    linear_combination -hconj0
  rw [hw1, hwne1]
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have h1cast : (1 : EisInt) = ((1 : ℕ) : EisInt) := Nat.cast_one.symm
  rw [h1cast, ← Nat.cast_add, Nat.sub_add_cancel hp1]

private lemma norm_jacobiSum {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    EisInt.norm (jacobiSum ζ) = (p : ℤ) := by
  have h := jacobiSum_mul_conj hmod hζ3 hζ_ne hζ_poly
  rw [EisInt.mul_conj] at h
  have ha := congrArg EisInt.a h
  simpa using ha

/-- Helper: sum of f over a finite set with a fixed-point-free involution is even. -/
private lemma sum_even_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : α → α) (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (hne : ∀ x ∈ s, σ x ≠ x) (f : α → ℤ) (hf : ∀ x ∈ s, f (σ x) = f x) :
    2 ∣ ∑ x ∈ s, f x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set b := σ a
      have hb : b ∈ s := hmem a ha
      have hba : b ≠ a := hne a ha
      set s' := (s.erase a).erase b
      have hsub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (erase_subset b _).trans (erase_subset a s)
        · intro heq; have : a ∈ s' := heq ▸ ha; exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
      have hsum : ∑ x ∈ s, f x = 2 * f a + ∑ x ∈ s', f x := by
        rw [← add_sum_erase s f ha]
        have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hba, hb⟩
        rw [← add_sum_erase (s.erase a) f hb', hf a ha]
        ring
      rw [hsum]
      refine dvd_add (dvd_mul_right 2 _) (ih s' hsub ?_ ?_ ?_ ?_)
      · intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro hxb; exact hx2.1 (by rw [← hinv x hx2.2, hxb, hinv a ha])
        · intro hxa; exact hx1.1 (by rw [← hinv x hx2.2, hxa])
      · intro x hx; exact hinv x (mem_erase.mp (mem_erase.mp hx).2).2
      · intro x hx; exact hne x (mem_erase.mp (mem_erase.mp hx).2).2
      · intro x hx; exact hf x (mem_erase.mp (mem_erase.mp hx).2).2

/-- Mod 2 congruence: J = chi(2) mod 2 via the involution x |-> 1 - x. -/
private lemma jacobiSum_mod_two {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    (jacobiSum ζ).a % 2 = (cubicChar ζ 2).a % 2 ∧
    (jacobiSum ζ).b % 2 = (cubicChar ζ 2).b % 2 := by
  have hp : p.Prime := Fact.out
  have hp2_le := hp.two_le
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  have hinv2_fix : 1 - inv2 = inv2 := by
    have h2 : inv2 + inv2 = 1 := by
      calc inv2 + inv2 = 2 * inv2 := by ring
        _ = 1 := mul_inv_cancel₀ h2ne
    linear_combination -h2
  have hinv2_term : cubicChar ζ inv2 * cubicChar ζ (1 - inv2) = cubicChar ζ 2 := by
    rw [hinv2_fix, ← cubicChar_mul hmod hζ3 hζ_ne hζ_poly]
    have hmul : inv2 * inv2 = 2 * (inv2 ^ 3) := by
      have h2 : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
      calc inv2 * inv2 = 1 * (inv2 * inv2) := (one_mul _).symm
        _ = (2 * inv2) * (inv2 * inv2) := by rw [h2]
        _ = 2 * inv2 ^ 3 := by ring
    rw [hmul, cubicChar_mul hmod hζ3 hζ_ne hζ_poly,
        cubicChar_pow_three hmod (inv_ne_zero h2ne), mul_one]
  set s := Finset.univ.erase inv2
  have hσ_mem : ∀ x ∈ s, (1 - x) ∈ s := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    have h2x : (2 : ZMod p) * x = 1 := by
      have : x = inv2 := by linear_combination -h + hinv2_fix
      exact (mem_erase.mp hx).1 this |>.elim
    exact (mem_erase.mp hx).1 (by
      have : x = 1 - inv2 := by linear_combination -h
      rw [this, hinv2_fix])
  have hσ_inv : ∀ x ∈ s, 1 - (1 - x) = x := fun x _ => by ring
  have hσ_ne : ∀ x ∈ s, 1 - x ≠ x := by
    intro x hx h
    have h2x : (2 : ZMod p) * x = 1 := by linear_combination -h
    have hx_eq : x = inv2 := by
      calc x = inv2 * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = inv2 * 1 := by rw [h2x]
        _ = inv2 := mul_one _
    exact (mem_erase.mp hx).1 hx_eq
  have hsplit : jacobiSum ζ = cubicChar ζ 2 + ∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x) := by
    unfold jacobiSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ inv2), hinv2_term]
  have ha_sum : (∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x)).a =
      ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).a := by
    have h : ∀ (t : Finset (ZMod p)) (f : ZMod p → EisInt), (∑ x ∈ t, f x).a = ∑ x ∈ t, (f x).a := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.add_a, ih]
    exact h s _
  have hb_sum : (∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x)).b =
      ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).b := by
    have h : ∀ (t : Finset (ZMod p)) (f : ZMod p → EisInt), (∑ x ∈ t, f x).b = ∑ x ∈ t, (f x).b := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.add_b, ih]
    exact h s _
  have hda : 2 ∣ ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).a := by
    refine sum_even_of_involution s (fun x => 1 - x) hσ_mem hσ_inv hσ_ne _ (fun x _ => ?_)
    have : 1 - (1 - x) = x := by ring
    rw [this, mul_comm]
  have hdb : 2 ∣ ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).b := by
    refine sum_even_of_involution s (fun x => 1 - x) hσ_mem hσ_inv hσ_ne _ (fun x _ => ?_)
    have : 1 - (1 - x) = x := by ring
    rw [this, mul_comm]
  constructor
  · rw [hsplit, EisInt.add_a, ha_sum]
    rcases hda with ⟨k, hk⟩; rw [hk]; omega
  · rw [hsplit, EisInt.add_b, hb_sum]
    rcases hdb with ⟨k, hk⟩; rw [hk]; omega

/-- Helper: sum of f over a finite set with a fixed-point-free 3-cycle is divisible by 3. -/
private lemma sum_dvd_three_of_three_cycle {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : α → α) (hmem : ∀ x ∈ s, σ x ∈ s) (hcyc : ∀ x ∈ s, σ (σ (σ x)) = x)
    (hne : ∀ x ∈ s, σ x ≠ x) (f : α → ℤ) (hf : ∀ x ∈ s, f (σ x) = f x) :
    3 ∣ ∑ x ∈ s, f x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set b := σ a
      set c := σ b
      have hb : b ∈ s := hmem a ha
      have hc : c ∈ s := hmem b hb
      have hba : b ≠ a := hne a ha
      have hcb : c ≠ b := hne b hb
      have hca : c ≠ a := by
        intro h
        have hsc : σ c = a := hcyc a ha
        rw [h] at hsc
        exact hba hsc
      set s' := ((s.erase a).erase b).erase c
      have hsub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact ((erase_subset c _).trans (erase_subset b _)).trans (erase_subset a s)
        · intro heq
          have : a ∈ s' := heq ▸ ha
          exact (mem_erase.mp (mem_erase.mp (mem_erase.mp this).2).2).1 rfl
      have hsum : ∑ x ∈ s, f x = 3 * f a + ∑ x ∈ s', f x := by
        rw [← add_sum_erase s f ha]
        have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hba, hb⟩
        rw [← add_sum_erase (s.erase a) f hb']
        have hc' : c ∈ (s.erase a).erase b := mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hc⟩⟩
        rw [← add_sum_erase ((s.erase a).erase b) f hc']
        rw [hf b hb, hf a ha]
        ring
      rw [hsum]
      refine dvd_add (dvd_mul_right 3 _) (ih s' hsub ?_ ?_ ?_ ?_)
      · intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hx3 := mem_erase.mp hx2.2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem x hx3.2⟩⟩⟩
        · intro hxc
          exact hx2.1 (by rw [← hcyc x hx3.2, hxc, show σ c = a from hcyc a ha])
        · intro hxb
          exact hx3.1 (by rw [← hcyc x hx3.2, hxb, show σ (σ b) = a from hcyc a ha])
        · intro hxa
          exact hx1.1 (by rw [← hcyc x hx3.2, hxa])
      · intro x hx; exact hcyc x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
      · intro x hx; exact hne x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
      · intro x hx; exact hf x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2

/-- Mod 3 congruence: J = 2 = -1 mod 3 via the 3-cycle x |-> 1 - x^(-1). -/
private lemma jacobiSum_mod_three {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    (jacobiSum ζ).a % 3 = 2 ∧ (jacobiSum ζ).b % 3 = 0 := by
  set f : ZMod p → ZMod p := fun x => 1 - x⁻¹
  set w1 : ZMod p := -ζ
  set w2 : ZMod p := -(ζ ^ 2)
  have hζ_ne0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hζ3; exact zero_ne_one hζ3
  have hw1_ne0 : w1 ≠ 0 := neg_ne_zero.mpr hζ_ne0
  have hw2_ne0 : w2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ_ne0)
  have hw1_ne1 : w1 ≠ 1 := by
    intro h
    have hζm : ζ = -1 := by linear_combination -h
    have : (-1 : ZMod p) ^ 3 = 1 := hζm ▸ hζ3
    have h20 : (2 : ZMod p) = 0 := by linear_combination -this
    have hp : p.Prime := Fact.out
    have hp2_le := hp.two_le
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hw2_ne1 : w2 ≠ 1 := by
    intro h
    have hζ2m : ζ ^ 2 = -1 := by linear_combination -h
    have : ζ = -1 := by
      calc ζ = ζ * (ζ ^ 2) * (-1) := by rw [hζ2m]; ring
        _ = -(ζ ^ 3) := by ring
        _ = -1 := by rw [hζ3]
    exact hw1_ne1 (by dsimp [w1]; rw [this]; ring)
  have hw1_ne_w2 : w1 ≠ w2 := by
    intro h
    have hsq : ζ = ζ ^ 2 := by linear_combination -h
    have : ζ * (ζ - 1) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hζ_ne0 h0
    · exact hζ_ne (sub_eq_zero.mp h1)
  have hw1_term : cubicChar ζ w1 * cubicChar ζ (1 - w1) = 1 := by
    rw [← cubicChar_mul hmod hζ3 hζ_ne hζ_poly]
    have hprod : w1 * (1 - w1) = 1 := by
      dsimp [w1]; linear_combination -hζ_poly
    rw [hprod, cubicChar_one]
  have hw2_term : cubicChar ζ w2 * cubicChar ζ (1 - w2) = 1 := by
    rw [← cubicChar_mul hmod hζ3 hζ_ne hζ_poly]
    have hprod : w2 * (1 - w2) = 1 := by
      dsimp [w2]
      calc -(ζ ^ 2) * (1 - -(ζ ^ 2)) = -(ζ ^ 2 + ζ ^ 4) := by ring
        _ = -(ζ ^ 2 + ζ ^ 3 * ζ) := by ring
        _ = -(ζ ^ 2 + ζ) := by rw [hζ3, one_mul]
        _ = 1 := by linear_combination -hζ_poly
    rw [hprod, cubicChar_one]
  set s0 := (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p)
  set s := (s0.erase w1).erase w2
  have hs_split : jacobiSum ζ = (2 : EisInt) + ∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x) := by
    unfold jacobiSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0t : cubicChar ζ 0 * cubicChar ζ (1 - 0) = 0 := by simp [cubicChar_zero]
    rw [h0t, zero_add]
    have h1m : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m]
    have h1t : cubicChar ζ 1 * cubicChar ζ (1 - 1) = 0 := by simp [cubicChar_zero]
    rw [h1t, zero_add]
    have hw1m : w1 ∈ s0 := mem_erase.mpr ⟨hw1_ne1, mem_erase.mpr ⟨hw1_ne0, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hw1m]
    have hw2m : w2 ∈ s0.erase w1 :=
      mem_erase.mpr ⟨hw1_ne_w2.symm, mem_erase.mpr ⟨hw2_ne1, mem_erase.mpr ⟨hw2_ne0, mem_univ _⟩⟩⟩
    rw [← Finset.add_sum_erase _ _ hw2m, hw1_term, hw2_term]
    have h11 : (1 : EisInt) + 1 = (2 : EisInt) := by norm_num
    rw [← add_assoc, h11]
  have hf_ne_self : ∀ x ∈ s, f x ≠ x := by
    intro x hx hfx
    have hx2 := mem_erase.mp hx
    have hx1 := mem_erase.mp hx2.2
    have hx0 := mem_erase.mp (mem_erase.mp hx1.2).2
    have hquad : (x - w1) * (x - w2) = 0 := by
      have hmul : x * (1 - x⁻¹) = x ^ 2 := by
        change x * f x = x ^ 2
        rw [hfx]; ring
      have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.1
      have hq : x ^ 2 - x + 1 = 0 := by
        have h1 : x - 1 = x ^ 2 := by
          calc x - 1 = x - x * x⁻¹ := by rw [hxinv]
            _ = x * (1 - x⁻¹) := by ring
            _ = x ^ 2 := hmul
        linear_combination -h1
      calc (x - w1) * (x - w2) = x ^ 2 + (ζ + ζ ^ 2) * x + ζ ^ 3 := by dsimp [w1, w2]; ring
        _ = x ^ 2 + (-1) * x + 1 := by
            rw [hζ3]
            have : ζ + ζ ^ 2 = -1 := by linear_combination hζ_poly
            rw [this]
        _ = x ^ 2 - x + 1 := by ring
        _ = 0 := hq
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact hx1.1 (sub_eq_zero.mp h1)
    · exact hx2.1 (sub_eq_zero.mp h2)
  have hf_mem : ∀ x ∈ s, f x ∈ s := by
    intro x hx
    have hx2 := mem_erase.mp hx
    have hx1 := mem_erase.mp hx2.2
    have hx1' := mem_erase.mp hx1.2
    have hx0 := mem_erase.mp hx1'.2
    have hfx_ne0 : f x ≠ 0 := by
      intro h
      have : x⁻¹ = 1 := by dsimp [f] at h; linear_combination -h
      have : x = 1 := inv_eq_one.mp this
      exact hx1'.1 this
    have hfx_ne1 : f x ≠ 1 := by
      intro h
      have : x⁻¹ = 0 := by dsimp [f] at h; linear_combination -h
      exact (inv_ne_zero hx0.1) this
    have hfx_ne_w1 : f x ≠ w1 := by
      intro h
      have hinv_w1 : w1⁻¹ = 1 - w1 := by
        have hprod : w1 * (1 - w1) = 1 := by dsimp [w1]; linear_combination -hζ_poly
        exact inv_eq_of_mul_eq_one_right hprod
      have : x⁻¹ = w1⁻¹ := by dsimp [f] at h; linear_combination -h - hinv_w1
      exact hx1.1 (inv_injective this)
    have hfx_ne_w2 : f x ≠ w2 := by
      intro h
      have hinv_w2 : w2⁻¹ = 1 - w2 := by
        have hprod : w2 * (1 - w2) = 1 := by
          dsimp [w2]
          calc -(ζ ^ 2) * (1 - -(ζ ^ 2)) = -(ζ ^ 2 + ζ ^ 3 * ζ) := by ring
            _ = -(ζ ^ 2 + ζ) := by rw [hζ3, one_mul]
            _ = 1 := by linear_combination -hζ_poly
        exact inv_eq_of_mul_eq_one_right hprod
      have : x⁻¹ = w2⁻¹ := by dsimp [f] at h; linear_combination -h - hinv_w2
      exact hx2.1 (inv_injective this)
    exact mem_erase.mpr ⟨hfx_ne_w2, mem_erase.mpr ⟨hfx_ne_w1,
      mem_erase.mpr ⟨hfx_ne1, mem_erase.mpr ⟨hfx_ne0, mem_univ _⟩⟩⟩⟩
  have hf_cyc : ∀ x ∈ s, f (f (f x)) = x := by
    intro x hx
    have hx1' := mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2
    have hx0 := mem_erase.mp hx1'.2
    have hx0_ne : x ≠ 0 := hx0.1
    have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1'.1
    have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1'.1.symm
    have h1 : f x = (x - 1) / x := by dsimp [f]; field_simp [hx0_ne]
    have h2 : f (f x) = 1 / (1 - x) := by
      rw [h1]; dsimp [f]; field_simp [hx0_ne, hx1_ne, h1x_ne]; ring
    rw [h2]; dsimp [f]
    field_simp [h1x_ne]
    ring
  have hf_inv_chi : ∀ x ∈ s,
      cubicChar ζ (f x) * cubicChar ζ (1 - f x) = cubicChar ζ x * cubicChar ζ (1 - x) := by
    intro x hx
    have hx1' := mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2
    have hx0 := mem_erase.mp hx1'.2
    have hx0_ne : x ≠ 0 := hx0.1
    rw [← cubicChar_mul hmod hζ3 hζ_ne hζ_poly, ← cubicChar_mul hmod hζ3 hζ_ne hζ_poly]
    have halg : f x * (1 - f x) * x ^ 3 = (-1) * (x * (1 - x)) := by
      dsimp [f]; field_simp [hx0_ne]; ring
    have h1 : cubicChar ζ (f x * (1 - f x)) = cubicChar ζ (f x * (1 - f x) * x ^ 3) := by
      symm
      rw [cubicChar_mul hmod hζ3 hζ_ne hζ_poly, cubicChar_pow_three hmod hx0_ne, mul_one]
    rw [h1, halg, cubicChar_mul hmod hζ3 hζ_ne hζ_poly, cubicChar_neg_one hmod, one_mul]
  have ha_sum : (∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x)).a =
      ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).a := by
    have h : ∀ (t : Finset (ZMod p)) (g : ZMod p → EisInt), (∑ x ∈ t, g x).a = ∑ x ∈ t, (g x).a := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.add_a, ih]
    exact h s _
  have hb_sum : (∑ x ∈ s, cubicChar ζ x * cubicChar ζ (1 - x)).b =
      ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).b := by
    have h : ∀ (t : Finset (ZMod p)) (g : ZMod p → EisInt), (∑ x ∈ t, g x).b = ∑ x ∈ t, (g x).b := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.add_b, ih]
    exact h s _
  have hda : 3 ∣ ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).a :=
    sum_dvd_three_of_three_cycle s f hf_mem hf_cyc hf_ne_self _
      (fun x hx => congrArg EisInt.a (hf_inv_chi x hx))
  have hdb : 3 ∣ ∑ x ∈ s, (cubicChar ζ x * cubicChar ζ (1 - x)).b :=
    sum_dvd_three_of_three_cycle s f hf_mem hf_cyc hf_ne_self _
      (fun x hx => congrArg EisInt.b (hf_inv_chi x hx))
  constructor
  · rw [hs_split, EisInt.add_a, ha_sum]
    have h2a : ((2 : EisInt)).a = 2 := rfl
    rw [h2a]
    rcases hda with ⟨k, hk⟩; rw [hk]; omega
  · rw [hs_split, EisInt.add_b, hb_sum]
    have h2b : ((2 : EisInt)).b = 0 := rfl
    rw [h2b]
    rcases hdb with ⟨k, hk⟩; rw [hk]; omega

/-- For prime p = 1 mod 3, cubicRootCount p = 3 if chi(2) = 1, and 0 otherwise. -/
private lemma cubicRootCount_one_mod_three {ζ : ZMod p} (hmod : p % 3 = 1)
    (hζ3 : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hζ_poly : ζ ^ 2 + ζ + 1 = 0) :
    (cubicRootCount p : ℂ) = 1 + EisInt.toComplex (cubicChar ζ 2) +
      starRingEnd ℂ (EisInt.toComplex (cubicChar ζ 2)) := by
  have hp : p.Prime := Fact.out
  have hp2_le := hp.two_le
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rw [cubicRootCount_eq_card]
  by_cases hcube : ∃ x0 : ZMod p, x0 ^ 3 = 2
  · obtain ⟨x0, hx0⟩ := hcube
    have hx0_ne : x0 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hx0; exact h2ne hx0.symm
    have hchi2 : cubicChar ζ 2 = 1 := by
      rw [← hx0]
      exact cubicChar_pow_three hmod hx0_ne
    have hroots : (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2)) = {x0, x0 * ζ, x0 * ζ ^ 2} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        have hdiv : (x / x0) ^ 3 = 1 := by rw [div_pow, hx, hx0, div_self h2ne]
        have hfac : (x / x0 - 1) * (x / x0 - ζ) * (x / x0 - ζ ^ 2) = 0 := by
          calc (x / x0 - 1) * (x / x0 - ζ) * (x / x0 - ζ ^ 2)
              = ((x / x0) ^ 3 - 1) - ((x / x0) ^ 2 - (x / x0)) * (ζ ^ 2 + ζ + 1) +
                (ζ ^ 3 - 1) * (x / x0) - (ζ ^ 3 - 1) := by ring
            _ = 0 := by rw [hdiv, hζ_poly, hζ3]; ring
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; exact (div_eq_one_iff_eq hx0_ne).mp (sub_eq_zero.mp h1)
          · right; left; exact (div_eq_iff hx0_ne).mp (sub_eq_zero.mp h2) |>.trans (mul_comm _ _)
        · right; right; exact (div_eq_iff hx0_ne).mp (sub_eq_zero.mp h3) |>.trans (mul_comm _ _)
      · rintro (rfl | rfl | rfl)
        · exact hx0
        · rw [mul_pow, hx0, hζ3, mul_one]
        · rw [mul_pow, hx0, ← pow_mul, mul_comm 2 3, pow_mul, hζ3, one_pow, mul_one]
    have hne1 : x0 ≠ x0 * ζ := fun h => hζ_ne (mul_left_cancel₀ hx0_ne (by simpa using h.symm))
    have hne2 : x0 ≠ x0 * ζ ^ 2 := by
      intro h
      have h1 : ζ ^ 2 = 1 := mul_left_cancel₀ hx0_ne (by simpa using h.symm)
      have h2 : ζ = 1 := by
        calc ζ = ζ * 1 := (mul_one ζ).symm
          _ = ζ * ζ ^ 2 := by rw [h1]
          _ = ζ ^ 3 := by ring
          _ = 1 := hζ3
      exact hζ_ne h2
    have hne3 : x0 * ζ ≠ x0 * ζ ^ 2 := by
      intro h
      have h1 : ζ = ζ ^ 2 := mul_left_cancel₀ hx0_ne h
      have h2 : ζ * (ζ - 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h2 with h0 | h1'
      · rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hζ3; exact zero_ne_one hζ3
      · exact hζ_ne (sub_eq_zero.mp h1')
    rw [hroots, card_insert_of_notMem (by simp [hne1, hne2]),
        card_insert_of_notMem (by simp [hne3]), card_singleton, hchi2]
    have h1c : EisInt.toComplex 1 = 1 := by unfold EisInt.toComplex; simp
    rw [h1c, map_one]
    norm_num
  · -- No cube root of 2 in ZMod p => card = 0 and cubicChar ζ 2 in {omega, omega^2}
    have hempty : (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hcube ⟨x, hx⟩
    rw [hempty, card_empty]
    have hchi_ne1 : cubicChar ζ 2 ≠ 1 := by
      intro hpow
      rw [cubicChar_eq_one_iff h2ne] at hpow
      -- In cyclic group (ZMod p)^*, 2^((p-1)/3) = 1 implies 2 is a cube!
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      let u2 : (ZMod p)ˣ := Units.mk0 2 h2ne
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u2)
      -- Reduce k mod (p - 1) to get a Nat m with g^m = u2
      obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = u2 := by
        refine ⟨(k % (p - 1 : ℤ)).toNat, ?_⟩
        have hpos : (0 : ℤ) < (p - 1 : ℤ) := by omega
        have hnn : 0 ≤ k % (p - 1 : ℤ) := Int.emod_nonneg k hpos.ne'
        have hcast : ((k % (p - 1 : ℤ)).toNat : ℤ) = k % (p - 1 : ℤ) := Int.toNat_of_nonneg hnn
        rw [← zpow_natCast, hcast]
        have hdiv : (p - 1 : ℤ) * (k / (p - 1 : ℤ)) + k % (p - 1 : ℤ) = k :=
          Int.mul_ediv_add_emod k (p - 1 : ℤ)
        have hgp : g ^ (p - 1 : ℤ) = 1 := by
          rw [show (p - 1 : ℤ) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← hord, pow_orderOf_eq_one]
        calc g ^ (k % (p - 1 : ℤ))
            = (g ^ (p - 1 : ℤ)) ^ (k / (p - 1 : ℤ)) * g ^ (k % (p - 1 : ℤ)) := by
              rw [hgp, one_zpow, one_mul]
          _ = g ^ ((p - 1 : ℤ) * (k / (p - 1 : ℤ)) + k % (p - 1 : ℤ)) := by
              rw [← zpow_mul, ← zpow_add]
          _ = g ^ k := by rw [hdiv]
          _ = u2 := hk
      have hpow_u : u2 ^ ((p - 1) / 3) = 1 := Units.ext (by simpa [u2] using hpow)
      rw [← hm, ← pow_mul] at hpow_u
      have hdvd : p - 1 ∣ m * ((p - 1) / 3) := by
        have h' := orderOf_dvd_of_pow_eq_one hpow_u
        rwa [hord] at h'
      have h3m : 3 ∣ m := by
        rcases hdvd with ⟨q, hq⟩
        have h3k : 3 * ((p - 1) / 3) = p - 1 := by omega
        have hposk : 0 < (p - 1) / 3 := by omega
        have : m * ((p - 1) / 3) = (3 * q) * ((p - 1) / 3) := by
          calc m * ((p - 1) / 3) = (p - 1) * q := hq
            _ = (3 * ((p - 1) / 3)) * q := by rw [h3k]
            _ = (3 * q) * ((p - 1) / 3) := by ring
        exact ⟨q, Nat.eq_of_mul_eq_mul_right hposk this⟩
      rcases h3m with ⟨r, rfl⟩
      apply hcube
      refine ⟨((g ^ r : (ZMod p)ˣ) : ZMod p), ?_⟩
      have h1 : (g ^ r) ^ 3 = u2 := by rw [← pow_mul, mul_comm, hm]
      simpa [u2] using congrArg Units.val h1
    have hcases : cubicChar ζ 2 = EisInt.omega ∨ cubicChar ζ 2 = EisInt.omega ^ 2 := by
      unfold cubicChar at hchi_ne1 ⊢
      simp only [h2ne, ↓reduceIte] at hchi_ne1 ⊢
      split_ifs at hchi_ne1 ⊢
      · exact absurd rfl hchi_ne1
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h | h
    · rw [h]
      have ho : EisInt.toComplex EisInt.omega = EisInt.zeta3 := by
        unfold EisInt.toComplex EisInt.omega; simp
      rw [ho, EisInt.conj_zeta3]
      push_cast
      linear_combination -EisInt.zeta3_sq_add_zeta3_add_one
    · rw [h]
      have ho2 : EisInt.toComplex (EisInt.omega ^ 2) = EisInt.zeta3 ^ 2 := by
        rw [sq, EisInt.toComplex_mul]
        have ho : EisInt.toComplex EisInt.omega = EisInt.zeta3 := by
          unfold EisInt.toComplex EisInt.omega; simp
        rw [ho, sq]
      rw [ho2, map_pow, EisInt.conj_zeta3]
      push_cast
      have h4 : (EisInt.zeta3 ^ 2) ^ 2 = EisInt.zeta3 := by
        linear_combination EisInt.zeta3 * EisInt.zeta3_cube
      rw [h4]
      linear_combination -EisInt.zeta3_sq_add_zeta3_add_one

/-- Uniqueness of primary Eisenstein integers of prime norm p: only pi and conj pi. -/
private lemma primaryNormSet_prime_eq_pair {π : EisInt} (hπ_prim : EisInt.IsPrimary π)
    (hπ_norm : EisInt.norm π = (p : ℤ)) :
    primaryNormSet p = {π, EisInt.conj π} ∧ π ≠ EisInt.conj π := by
  have hp : p.Prime := Fact.out
  have hπ_irr : Irreducible π := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (EisInt.isUnit_iff_norm_eq_one π).mp hu
      have : p = 1 := by omega
      exact hp.ne_one this
    · intro a b hab
      have hnm : EisInt.norm a * EisInt.norm b = (p : ℤ) := by
        rw [← EisInt.norm_mul, ← hab, hπ_norm]
      have ha_nn : 0 ≤ EisInt.norm a := EisInt.norm_nonneg a
      have hb_nn : 0 ≤ EisInt.norm b := EisInt.norm_nonneg b
      have hnat : (EisInt.norm a).toNat * (EisInt.norm b).toNat = p := by
        have hcast : (((EisInt.norm a).toNat * (EisInt.norm b).toNat : ℕ) : ℤ) = (p : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]
          exact hnm
        exact_mod_cast hcast
      rcases (Nat.dvd_prime hp).mp ⟨(EisInt.norm b).toNat, hnat.symm⟩ with h1 | hp'
      · left; exact (EisInt.isUnit_iff_norm_eq_one a).mpr (by omega)
      · right
        have hb1 : (EisInt.norm b).toNat = 1 := by
          have : p * (EisInt.norm b).toNat = p * 1 := by
            calc p * (EisInt.norm b).toNat = (EisInt.norm a).toNat * (EisInt.norm b).toNat := by rw [hp']
              _ = p := hnat
              _ = p * 1 := (mul_one p).symm
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        exact (EisInt.isUnit_iff_norm_eq_one b).mpr (by omega)
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hne : π ≠ EisInt.conj π := by
    intro h
    have hb := congrArg EisInt.b h
    simp only [EisInt.conj_b] at hb
    have hb0 : π.b = 0 := by omega
    unfold EisInt.norm at hπ_norm
    rw [hb0] at hπ_norm
    have hsq : π.a.natAbs * π.a.natAbs = p := by
      have : (π.a.natAbs : ℤ) ^ 2 = (p : ℤ) := by
        rw [Int.natAbs_sq]; linarith
      have : π.a.natAbs ^ 2 = p := by exact_mod_cast this
      simpa [sq] using this
    rcases (Nat.dvd_prime hp).mp ⟨π.a.natAbs, hsq.symm⟩ with h1 | hp'
    · rw [h1] at hsq; norm_num at hsq; exact hp.ne_one hsq.symm
    · rw [hp'] at hsq
      have : p * p = p * 1 := by simpa using hsq
      exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos this)
  refine ⟨?_, hne⟩
  ext z
  rw [mem_primaryNormSet_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz_prim, hz_norm⟩
    have hdvd : π ∣ z * EisInt.conj z := by
      rw [EisInt.mul_conj, hz_norm, ← hπ_norm, ← EisInt.mul_conj]
      exact dvd_mul_right π _
    rcases hπ_prime.dvd_or_dvd hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      have hun : EisInt.norm u = 1 := by
        have h1 : EisInt.norm z = EisInt.norm π * EisInt.norm u := by rw [hu, EisInt.norm_mul]
        rw [hz_norm, hπ_norm] at h1
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        nlinarith
      exact EisInt.eq_of_isPrimary_of_unit_mul hz_prim hπ_prim
        ((EisInt.isUnit_iff_norm_eq_one u).mpr hun) (by rw [hu, mul_comm])
    · right
      have hun : EisInt.norm u = 1 := by
        have h1 : EisInt.norm (EisInt.conj z) = EisInt.norm π * EisInt.norm u := by
          rw [hu, EisInt.norm_mul]
        rw [EisInt.norm_conj, hz_norm, hπ_norm] at h1
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        nlinarith
      have hzc : EisInt.conj z = π :=
        EisInt.eq_of_isPrimary_of_unit_mul (EisInt.isPrimary_conj hz_prim) hπ_prim
          ((EisInt.isUnit_iff_norm_eq_one u).mpr hun) (by rw [hu, mul_comm])
      rw [← EisInt.conj_conj z, hzc]
  · rintro (rfl | rfl)
    · exact ⟨hπ_prim, hπ_norm⟩
    · exact ⟨EisInt.isPrimary_conj hπ_prim, by rw [EisInt.norm_conj, hπ_norm]⟩

end PrimeOneModThree

/-- Main theorem of Module 2B: for every prime p >= 5,
    (cubicRootCount p : C) = 1 + chi3NormCoeff p. -/
theorem cubicRootCount_eq_one_add_chi3NormCoeff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (cubicRootCount p : ℂ) = 1 + chi3NormCoeff p := by
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ (3 ∣ p) := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h1 | h3
      · omega
      · omega
    omega
  rcases hmod3 with h1 | h2
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ, hζ3, hζ_ne, hζ_poly⟩ := exists_cube_root_unity (p := p) h1
    let π : EisInt := -(jacobiSum ζ)
    have hπ_norm : EisInt.norm π = (p : ℤ) := by
      dsimp [π]; rw [EisInt.norm_neg]; exact norm_jacobiSum h1 hζ3 hζ_ne hζ_poly
    have hπ_prim : EisInt.IsPrimary π := by
      have h3 := jacobiSum_mod_three h1 hζ3 hζ_ne hζ_poly
      constructor
      · dsimp [π]; omega
      · dsimp [π]; omega
    have hπ_mod2 : EisInt.chi3Mod2 π = EisInt.toComplex (cubicChar ζ 2) := by
      have h2m := jacobiSum_mod_two h1 hζ3 hζ_ne hζ_poly
      have ha : π.a % 2 = (cubicChar ζ 2).a % 2 := by
        dsimp [π]; omega
      have hb : π.b % 2 = (cubicChar ζ 2).b % 2 := by
        dsimp [π]; omega
      rw [EisInt.chi3Mod2_eq_of_mod2 ha hb]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      unfold cubicChar
      simp only [h2ne, ↓reduceIte]
      split_ifs
      · rw [EisInt.chi3Mod2_one]; unfold EisInt.toComplex; simp
      · unfold EisInt.chi3Mod2 EisInt.toComplex EisInt.omega; simp
      · have hsq : EisInt.omega ^ 2 = ⟨-1, -1⟩ := by rw [sq]; apply EisInt.ext <;> decide
        rw [hsq]
        have h11 : EisInt.chi3Mod2 ⟨-1, -1⟩ = EisInt.zeta3 ^ 2 := by
          unfold EisInt.chi3Mod2; simp
        rw [h11]
        unfold EisInt.toComplex
        simp only [Int.cast_neg, Int.cast_one]
        linear_combination EisInt.zeta3_sq_add_zeta3_add_one
    obtain ⟨hset, hne⟩ := primaryNormSet_prime_eq_pair hπ_prim hπ_norm
    unfold chi3NormCoeff
    rw [hset, sum_pair hne]
    have hchiπ : EisInt.chi3 π = EisInt.toComplex (cubicChar ζ 2) := by
      unfold EisInt.chi3
      simp only [hπ_prim, ↓reduceIte]
      exact hπ_mod2
    rw [EisInt.chi3_conj, hchiπ, ← add_assoc]
    exact cubicRootCount_one_mod_three h1 hζ3 hζ_ne hζ_poly
  · rw [cubicRootCount_eq_one_of_mod_three_eq_two hp h2,
        chi3NormCoeff_eq_zero_of_mod_three_eq_two h2, add_zero]
    norm_num

end HeathBrown2001
