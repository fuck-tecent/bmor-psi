import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.WeberIdealCount
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HeckeLFunctionCubic

/-!
# Module 9C-2a: Ray Class Characters, Compensated Grossencharacters & Congruence Partial-Sum Cancellation

Builds the foundational harmonic analysis on `Z[2^(1/3)]` modulo any fixed modulus `M >= 1`:
1. `RayChar M`: completely multiplicative characters of `(Z[2^(1/3)] / M Z[2^(1/3)])^x`,
   with `cubicUnitResidues M` and character sum orthogonality.
2. `grossencharReal` & `rayGrossenchar`: unit-invariant completely multiplicative ideal
   characters `χ(z) * grossencharReal (j + θ_χ) k δ_χ z` compensating both `χ(-1)` and
   `χ(fundUnit)` for EVERY `χ : RayChar M` and `(j, k) : ℤ × ℤ`.
3. Shifted congruence lattice count and Riemann-sum asymptotic on `fundDomainFinset X`:
     `‖∑_{z ∈ fundDomainFinset X, z ≡ r (mod M)} omegaGrossen μ k (embedMap (toRC z))
        - (1 / (√27 * M^3)) * ∫_{p ∈ omegaSet (X^(1/3))} omegaGrossen μ k p‖ ≤ C * X^(2/3)`.
4. Exact vanishing of `∫_{omegaSet R} omegaGrossen j k = 0` for `(j, k) ≠ (0, 0)`,
   yielding `‖∑_{z ∈ fundDomainFinset X} rayGrossenchar χ j k z‖ ≤ C * X^(2/3)` for every
   nontrivial triple `(χ, j, k)`.
-/

namespace HeathBrown2001

open MeasureTheory Set Filter Topology
open scoped Classical

/-! ## Section 1: Congruence Modulo M and Characters `RayChar M` -/

/-- Coordinatewise congruence `x ≡ y (mod M)` in `CubicInt`. -/
def cubicCongr (M : ℕ) (x y : CubicInt) : Prop :=
  (M : ℤ) ∣ (x.a - y.a) ∧ (M : ℤ) ∣ (x.b - y.b) ∧ (M : ℤ) ∣ (x.c - y.c)

lemma cubicCongr_refl (M : ℕ) (x : CubicInt) : cubicCongr M x x := by
  exact ⟨by simp, by simp, by simp⟩

lemma cubicCongr_symm {M : ℕ} {x y : CubicInt} (h : cubicCongr M x y) : cubicCongr M y x := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [neg_sub] using dvd_neg.mpr h.1
  · simpa [neg_sub] using dvd_neg.mpr h.2.1
  · simpa [neg_sub] using dvd_neg.mpr h.2.2

lemma cubicCongr_trans {M : ℕ} {x y z : CubicInt}
    (h1 : cubicCongr M x y) (h2 : cubicCongr M y z) : cubicCongr M x z := by
  refine ⟨?_, ?_, ?_⟩
  · have := dvd_add h1.1 h2.1; simpa [sub_add_sub_cancel] using this
  · have := dvd_add h1.2.1 h2.2.1; simpa [sub_add_sub_cancel] using this
  · have := dvd_add h1.2.2 h2.2.2; simpa [sub_add_sub_cancel] using this

/-- Reduction modulo `M >= 1` into `[0, M)^3`. -/
def cubicMod (M : ℕ) (z : CubicInt) : CubicInt :=
  ⟨z.a % (M : ℤ), z.b % (M : ℤ), z.c % (M : ℤ)⟩

lemma cubicCongr_cubicMod {M : ℕ} (z : CubicInt) : cubicCongr M z (cubicMod M z) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨z.a / (M : ℤ), ?_⟩; dsimp [cubicMod]; linarith [Int.mul_ediv_add_emod z.a (M : ℤ)]
  · refine ⟨z.b / (M : ℤ), ?_⟩; dsimp [cubicMod]; linarith [Int.mul_ediv_add_emod z.b (M : ℤ)]
  · refine ⟨z.c / (M : ℤ), ?_⟩; dsimp [cubicMod]; linarith [Int.mul_ediv_add_emod z.c (M : ℤ)]

lemma cubicCongr_mul {M : ℕ} {x₁ y₁ x₂ y₂ : CubicInt}
    (h1 : cubicCongr M x₁ y₁) (h2 : cubicCongr M x₂ y₂) :
    cubicCongr M (x₁ * x₂) (y₁ * y₂) := by
  rcases h1 with ⟨⟨ka1, ha1⟩, ⟨kb1, hb1⟩, ⟨kc1, hc1⟩⟩
  rcases h2 with ⟨⟨ka2, ha2⟩, ⟨kb2, hb2⟩, ⟨kc2, hc2⟩⟩
  have hxa1 : x₁.a = y₁.a + (M : ℤ) * ka1 := by linarith
  have hxb1 : x₁.b = y₁.b + (M : ℤ) * kb1 := by linarith
  have hxc1 : x₁.c = y₁.c + (M : ℤ) * kc1 := by linarith
  have hxa2 : x₂.a = y₂.a + (M : ℤ) * ka2 := by linarith
  have hxb2 : x₂.b = y₂.b + (M : ℤ) * kb2 := by linarith
  have hxc2 : x₂.c = y₂.c + (M : ℤ) * kc2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [CubicInt.mul_a, hxa1, hxb1, hxc1, hxa2, hxb2, hxc2]
    exact ⟨ka1 * y₂.a + y₁.a * ka2 + (M : ℤ) * ka1 * ka2 +
      2 * (kb1 * y₂.c + y₁.b * kc2 + (M : ℤ) * kb1 * kc2) +
      2 * (kc1 * y₂.b + y₁.c * kb2 + (M : ℤ) * kc1 * kb2), by ring⟩
  · simp only [CubicInt.mul_b, hxa1, hxb1, hxc1, hxa2, hxb2, hxc2]
    exact ⟨ka1 * y₂.b + y₁.a * kb2 + (M : ℤ) * ka1 * kb2 +
      kb1 * y₂.a + y₁.b * ka2 + (M : ℤ) * kb1 * ka2 +
      2 * (kc1 * y₂.c + y₁.c * kc2 + (M : ℤ) * kc1 * kc2), by ring⟩
  · simp only [CubicInt.mul_c, hxa1, hxb1, hxc1, hxa2, hxb2, hxc2]
    exact ⟨ka1 * y₂.c + y₁.a * kc2 + (M : ℤ) * ka1 * kc2 +
      kb1 * y₂.b + y₁.b * kb2 + (M : ℤ) * kb1 * kb2 +
      kc1 * y₂.a + y₁.c * ka2 + (M : ℤ) * kc1 * ka2, by ring⟩

lemma cubicCongr_norm_dvd {M : ℕ} {x y : CubicInt} (h : cubicCongr M x y) :
    (M : ℤ) ∣ (x.norm - y.norm) := by
  rcases h with ⟨⟨ka, ha⟩, ⟨kb, hb⟩, ⟨kc, hc⟩⟩
  have hxa : x.a = y.a + (M : ℤ) * ka := by linarith
  have hxb : x.b = y.b + (M : ℤ) * kb := by linarith
  have hxc : x.c = y.c + (M : ℤ) * kc := by linarith
  unfold CubicInt.norm
  rw [hxa, hxb, hxc]
  refine ⟨3 * y.a ^ 2 * ka + 3 * y.a * (M : ℤ) * ka ^ 2 + (M : ℤ) ^ 2 * ka ^ 3 +
    2 * (3 * y.b ^ 2 * kb + 3 * y.b * (M : ℤ) * kb ^ 2 + (M : ℤ) ^ 2 * kb ^ 3) +
    4 * (3 * y.c ^ 2 * kc + 3 * y.c * (M : ℤ) * kc ^ 2 + (M : ℤ) ^ 2 * kc ^ 3) -
    6 * (ka * y.b * y.c + y.a * kb * y.c + y.a * y.b * kc +
         (M : ℤ) * (ka * kb * y.c + ka * y.b * kc + y.a * kb * kc) +
         (M : ℤ) ^ 2 * ka * kb * kc), by ring⟩

lemma coprime_norm_of_cubicCongr {M : ℕ} {x y : CubicInt} (h : cubicCongr M x y) :
    Nat.Coprime x.norm.natAbs M ↔ Nat.Coprime y.norm.natAbs M := by
  have hdvd : (M : ℤ) ∣ (x.norm - y.norm) := cubicCongr_norm_dvd h
  rcases hdvd with ⟨k, hk⟩
  have hiff : ∀ a b : ℤ, a = b + (M : ℤ) * k →
      (Nat.Coprime a.natAbs M → Nat.Coprime b.natAbs M) := by
    intro a b hab hcop
    rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b.natAbs := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpM : p ∣ M := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hpbZ : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
    have hpMZ : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
    have hpaZ : (p : ℤ) ∣ a := by rw [hab]; exact dvd_add hpbZ (dvd_mul_of_dvd_left hpMZ k)
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp hpaZ
    have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpM
    exact hp.not_dvd_one hp1
  exact ⟨hiff x.norm y.norm (by linarith),
    fun hc => by
      have h' : y.norm = x.norm + (M : ℤ) * (-k) := by linarith
      rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpa : p ∣ x.norm.natAbs := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpM : p ∣ M := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpaZ : (p : ℤ) ∣ x.norm := Int.natCast_dvd.mpr hpa
      have hpMZ : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
      have hpbZ : (p : ℤ) ∣ y.norm := by rw [h']; exact dvd_add hpaZ (dvd_mul_of_dvd_left hpMZ (-k))
      have hpb : p ∣ y.norm.natAbs := Int.natCast_dvd.mp hpbZ
      have hp1 : p ∣ 1 := hc ▸ Nat.dvd_gcd hpb hpM
      exact hp.not_dvd_one hp1⟩

/-- Standard residue representatives `[0, M)^3` in `CubicInt`. -/
def cubicResidueFinset (M : ℕ) : Finset CubicInt :=
  ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M).image
    (fun t => ⟨(t.1.1 : ℤ), (t.1.2 : ℤ), (t.2 : ℤ)⟩)

lemma mem_cubicResidueFinset_iff {M : ℕ} {r : CubicInt} :
    r ∈ cubicResidueFinset M ↔
      (0 ≤ r.a ∧ r.a < (M : ℤ)) ∧ (0 ≤ r.b ∧ r.b < (M : ℤ)) ∧ (0 ≤ r.c ∧ r.c < (M : ℤ)) := by
  unfold cubicResidueFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, ht, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at ht
    exact ⟨⟨Nat.cast_nonneg a, by dsimp; exact_mod_cast ht.1.1⟩,
           ⟨Nat.cast_nonneg b, by dsimp; exact_mod_cast ht.1.2⟩,
           ⟨Nat.cast_nonneg c, by dsimp; exact_mod_cast ht.2⟩⟩
  · rintro ⟨⟨ha0, haM⟩, ⟨hb0, hbM⟩, ⟨hc0, hcM⟩⟩
    refine ⟨⟨⟨r.a.toNat, r.b.toNat⟩, r.c.toNat⟩, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · exact CubicInt.ext (Int.toNat_of_nonneg ha0) (Int.toNat_of_nonneg hb0) (Int.toNat_of_nonneg hc0)

lemma cubicMod_mem_cubicResidueFinset {M : ℕ} (hM : 1 ≤ M) (z : CubicInt) :
    cubicMod M z ∈ cubicResidueFinset M := by
  rw [mem_cubicResidueFinset_iff]
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  exact ⟨⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩,
         ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩,
         ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩⟩

lemma cubicMod_eq_of_cubicCongr {M : ℕ} {r₁ r₂ : CubicInt}
    (h1 : r₁ ∈ cubicResidueFinset M) (h2 : r₂ ∈ cubicResidueFinset M)
    (hc : cubicCongr M r₁ r₂) : r₁ = r₂ := by
  rw [mem_cubicResidueFinset_iff] at h1 h2
  rcases hc with ⟨⟨ka, ha⟩, ⟨kb, hb⟩, ⟨kc, hc⟩⟩
  have hka : ka = 0 := by nlinarith
  have hkb : kb = 0 := by nlinarith
  have hkc : kc = 0 := by nlinarith
  exact CubicInt.ext (by nlinarith) (by nlinarith) (by nlinarith)

/-- Invertible residue classes modulo `M`: `r ∈ [0, M)^3` with `Coprime |N(r)| M`. -/
def cubicUnitResidues (M : ℕ) : Finset CubicInt :=
  (cubicResidueFinset M).filter (fun r => Nat.Coprime r.norm.natAbs M)

/-- Multiplicative character of `(Z[2^(1/3)] / M Z[2^(1/3)])^x` extended by 0 to non-units. -/
structure RayChar (M : ℕ) where
  val : CubicInt → ℂ
  map_one : val 1 = 1
  map_mul : ∀ x y : CubicInt, val (x * y) = val x * val y
  periodic : ∀ x y : CubicInt, cubicCongr M x y → val x = val y
  eq_zero_of_not_coprime : ∀ x : CubicInt, ¬ Nat.Coprime x.norm.natAbs M → val x = 0
  norm_eq_one_of_coprime : ∀ x : CubicInt, Nat.Coprime x.norm.natAbs M → ‖val x‖ = 1

/-- Principal (trivial) ray character modulo `M`. -/
def RayChar.trivial (M : ℕ) : RayChar M where
  val z := if Nat.Coprime z.norm.natAbs M then 1 else 0
  map_one := by simp [CubicInt.norm_one]
  map_mul x y := by
    change (if Nat.Coprime (x * y).norm.natAbs M then (1 : ℂ) else 0) =
      (if Nat.Coprime x.norm.natAbs M then 1 else 0) * (if Nat.Coprime y.norm.natAbs M then 1 else 0)
    simp only [CubicInt.norm_mul, Int.natAbs_mul, Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all
  periodic x y h := by
    change (if Nat.Coprime x.norm.natAbs M then (1 : ℂ) else 0) =
      (if Nat.Coprime y.norm.natAbs M then 1 else 0)
    simp only [coprime_norm_of_cubicCongr h]
  eq_zero_of_not_coprime x h := by
    change (if Nat.Coprime x.norm.natAbs M then (1 : ℂ) else 0) = 0
    split_ifs
    rfl
  norm_eq_one_of_coprime x h := by
    change ‖(if Nat.Coprime x.norm.natAbs M then (1 : ℂ) else 0)‖ = 1
    split_ifs
    exact norm_one

/-- Product of two ray characters modulo `M`. -/
def RayChar.mul {M : ℕ} (χ₁ χ₂ : RayChar M) : RayChar M where
  val z := χ₁.val z * χ₂.val z
  map_one := by rw [χ₁.map_one, χ₂.map_one, one_mul]
  map_mul x y := by rw [χ₁.map_mul, χ₂.map_mul]; ring
  periodic x y h := by rw [χ₁.periodic x y h, χ₂.periodic x y h]
  eq_zero_of_not_coprime x h := by rw [χ₁.eq_zero_of_not_coprime x h, zero_mul]
  norm_eq_one_of_coprime x h := by
    rw [norm_mul, χ₁.norm_eq_one_of_coprime x h, χ₂.norm_eq_one_of_coprime x h, one_mul]

/-- Complex conjugate ray character modulo `M`. -/
def RayChar.conj {M : ℕ} (χ : RayChar M) : RayChar M where
  val z := star (χ.val z)
  map_one := by rw [χ.map_one, star_one]
  map_mul x y := by rw [χ.map_mul, star_mul, mul_comm]
  periodic x y h := by rw [χ.periodic x y h]
  eq_zero_of_not_coprime x h := by rw [χ.eq_zero_of_not_coprime x h, star_zero]
  norm_eq_one_of_coprime x h := by rw [norm_star, χ.norm_eq_one_of_coprime x h]

lemma RayChar.norm_le_one {M : ℕ} (χ : RayChar M) (z : CubicInt) : ‖χ.val z‖ ≤ 1 := by
  by_cases h : Nat.Coprime z.norm.natAbs M
  · rw [χ.norm_eq_one_of_coprime z h]
  · rw [χ.eq_zero_of_not_coprime z h, norm_zero]; norm_num

/-- A ray character `χ` is nontrivial if it takes a value ≠ 1 on `cubicUnitResidues M`. -/
def RayChar.isNontrivial {M : ℕ} (χ : RayChar M) : Prop :=
  ∃ r ∈ cubicUnitResidues M, χ.val r ≠ 1

/-- Multiplication by any `r₀ ∈ cubicUnitResidues M` permutes `cubicUnitResidues M` via `cubicMod M`. -/
lemma cubicMod_mul_bij {M : ℕ} (hM : 1 ≤ M) {r₀ : CubicInt} (hr₀ : r₀ ∈ cubicUnitResidues M) :
    ∀ r ∈ cubicUnitResidues M, cubicMod M (r₀ * r) ∈ cubicUnitResidues M := by
  intro r hr
  have hcop0 := (Finset.mem_filter.mp hr₀).2
  have hcop := (Finset.mem_filter.mp hr).2
  refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
  rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod (r₀ * r)),
    CubicInt.norm_mul, Int.natAbs_mul]
  exact hcop0.mul_left hcop

/-- Multiplication by `r₀ ∈ cubicUnitResidues M` is injective on `cubicUnitResidues M` modulo `M`. -/
lemma cubicMod_mul_inj {M : ℕ} (hM : 1 ≤ M) {r₀ : CubicInt} (hr₀ : r₀ ∈ cubicUnitResidues M) :
    Set.InjOn (fun r => cubicMod M (r₀ * r)) (cubicUnitResidues M) := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hcop0 : Nat.Coprime r₀.norm.natAbs M := (Finset.mem_filter.mp hr₀).2
  have heq' : cubicMod M (r₀ * r₁) = cubicMod M (r₀ * r₂) := heq
  have hcongr : cubicCongr M (r₀ * r₁) (r₀ * r₂) :=
    cubicCongr_trans (cubicCongr_cubicMod _) (by rw [heq']; exact cubicCongr_symm (cubicCongr_cubicMod _))
  -- Multiply by the adjugate `r0*` of `r0`, which satisfies `r0 * r0* = ofInt (r0.norm)`.
  set r0star : CubicInt :=
    ⟨r₀.a ^ 2 - 2 * r₀.b * r₀.c, 2 * r₀.c ^ 2 - r₀.a * r₀.b, r₀.b ^ 2 - r₀.a * r₀.c⟩
  have hprod_star : r0star * r₀ = CubicInt.ofInt r₀.norm :=
    CubicInt.ext
      (by simp [r0star, CubicInt.mul_a, CubicInt.ofInt, CubicInt.norm]; ring)
      (by simp [r0star, CubicInt.mul_b, CubicInt.ofInt]; ring)
      (by simp [r0star, CubicInt.mul_c, CubicInt.ofInt]; ring)
  have hmul : cubicCongr M (r0star * (r₀ * r₁)) (r0star * (r₀ * r₂)) :=
    cubicCongr_mul (cubicCongr_refl M r0star) hcongr
  have hrew : ∀ x : CubicInt, r0star * (r₀ * x) = CubicInt.ofInt r₀.norm * x := fun x => by
    rw [← mul_assoc, hprod_star]
  rw [hrew r₁, hrew r₂] at hmul
  have hdvd_coord : ∀ u : ℤ, (M : ℤ) ∣ r₀.norm * u → (M : ℤ) ∣ u := by
    intro u hu
    have hcopZ : IsCoprime (M : ℤ) r₀.norm := by
      have h1 : IsCoprime (M : ℤ) (r₀.norm.natAbs : ℤ) := by
        exact_mod_cast hcop0.symm.isCoprime
      rcases Int.natAbs_eq r₀.norm with hpos | hneg
      · rwa [← hpos] at h1
      · have : r₀.norm = -((r₀.norm.natAbs : ℤ)) := by omega
        rw [this]; exact h1.neg_right
    exact hcopZ.dvd_of_dvd_mul_left hu
  have hc12 : cubicCongr M r₁ r₂ := by
    rcases hmul with ⟨ha, hb, hc⟩
    refine ⟨hdvd_coord _ ?_, hdvd_coord _ ?_, hdvd_coord _ ?_⟩
    · simpa [CubicInt.ofInt, CubicInt.mul_a, mul_sub] using ha
    · simpa [CubicInt.ofInt, CubicInt.mul_b, mul_sub] using hb
    · simpa [CubicInt.ofInt, CubicInt.mul_c, mul_sub] using hc
  exact cubicMod_eq_of_cubicCongr (Finset.mem_filter.mp hr₁).1 (Finset.mem_filter.mp hr₂).1 hc12

/-- **Character Sum Orthogonality**: for any nontrivial `χ : RayChar M` (`M >= 1`),
    `∑ r ∈ cubicUnitResidues M, χ.val r = 0`. -/
theorem sum_cubicUnitResidues_eq_zero {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hnt : χ.isNontrivial) :
    ∑ r ∈ cubicUnitResidues M, χ.val r = 0 := by
  rcases hnt with ⟨r₀, hr₀, hne1⟩
  have hperm : (cubicUnitResidues M).image (fun r => cubicMod M (r₀ * r)) = cubicUnitResidues M := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      exact cubicMod_mul_bij hM hr₀ r hr
    · rw [Finset.card_image_of_injOn (cubicMod_mul_inj hM hr₀)]
  have hsum : χ.val r₀ * (∑ r ∈ cubicUnitResidues M, χ.val r) =
      ∑ r ∈ cubicUnitResidues M, χ.val r := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← hperm]
    rw [Finset.sum_image (fun x hx y hy hxy => cubicMod_mul_inj hM hr₀ hx hy hxy)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← χ.map_mul, χ.periodic (r₀ * r) (cubicMod M (r₀ * r)) (cubicCongr_cubicMod _)]
  have hsub : (χ.val r₀ - 1) * (∑ r ∈ cubicUnitResidues M, χ.val r) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

/-! ## Section 2: Compensated Grossencharacters `grossencharReal` & `rayGrossenchar` -/

/-- Grossencharacter extended to real log-unit frequency `μ : ℝ` and sign-flip bit `δ : Bool`. -/
noncomputable def grossencharReal (μ : ℝ) (k : ℤ) (δ : Bool) (z : CubicInt) : ℂ :=
  if z = 0 then 0
  else
    (if δ then (if 0 < sigmaReal z then (1 : ℂ) else -1) else 1) *
    (((if 0 < sigmaReal z then (1 : ℂ) else -1) * (sigma1 z / (‖sigma1 z‖ : ℂ))) ^ k) *
      Complex.exp (Complex.I *
        (((2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ))

lemma grossencharReal_zero (μ : ℝ) (k : ℤ) (δ : Bool) : grossencharReal μ k δ 0 = 0 := by
  unfold grossencharReal; simp

lemma grossencharReal_of_int (j k : ℤ) (z : CubicInt) :
    grossencharReal (j : ℝ) k false z = grossenchar j k z := by
  unfold grossencharReal grossenchar
  by_cases hz : z = 0 <;> simp [hz]

lemma norm_grossencharReal (μ : ℝ) (k : ℤ) (δ : Bool) {z : CubicInt} (hz : z ≠ 0) :
    ‖grossencharReal μ k δ z‖ = 1 := by
  unfold grossencharReal
  rw [if_neg hz]
  have hs1 : sigma1 z ≠ 0 := sigma1_ne_zero_of_ne_zero hz
  have h1 : ‖(if δ then (if 0 < sigmaReal z then (1 : ℂ) else -1) else (1 : ℂ))‖ = 1 := by
    cases δ <;> split_ifs <;> simp
  have h2 : ‖((if 0 < sigmaReal z then (1 : ℂ) else -1) * (sigma1 z / (‖sigma1 z‖ : ℂ))) ^ k‖ = 1 := by
    rw [norm_zpow, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hs1), mul_one]
    split_ifs <;> simp
  have h3 : ‖Complex.exp (Complex.I *
      (((2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
      ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, h1, h2, h3, one_mul, one_mul]

lemma grossencharReal_mul (μ : ℝ) (k : ℤ) (δ : Bool) (x y : CubicInt) :
    grossencharReal μ k δ (x * y) = grossencharReal μ k δ x * grossencharReal μ k δ y := by
  by_cases hx : x = 0
  · subst hx; simp [grossencharReal_zero]
  by_cases hy : y = 0
  · subst hy; simp [grossencharReal_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold grossencharReal
  rw [if_neg hxy, if_neg hx, if_neg hy]
  have hs0x : sigmaReal x ≠ 0 := sigma0_ne_zero_of_ne_zero hx
  have hs0y : sigmaReal y ≠ 0 := sigma0_ne_zero_of_ne_zero hy
  have hs1x : sigma1 x ≠ 0 := sigma1_ne_zero_of_ne_zero hx
  have hs1y : sigma1 y ≠ 0 := sigma1_ne_zero_of_ne_zero hy
  have hsgn_mul : (if 0 < sigmaReal (x * y) then (1 : ℂ) else -1) =
      (if 0 < sigmaReal x then (1 : ℂ) else -1) * (if 0 < sigmaReal y then (1 : ℂ) else -1) := by
    rw [map_mul]
    rcases lt_or_gt_of_ne hs0x with hxlt | hxgt <;> rcases lt_or_gt_of_ne hs0y with hylt | hygt
    · rw [if_pos (mul_pos_of_neg_of_neg hxlt hylt), if_neg (not_lt.mpr hxlt.le), if_neg (not_lt.mpr hylt.le)]; ring
    · rw [if_neg (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hxlt.le hygt.le)),
        if_neg (not_lt.mpr hxlt.le), if_pos hygt]; ring
    · rw [if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hxgt.le hylt.le)),
        if_pos hxgt, if_neg (not_lt.mpr hylt.le)]; ring
    · rw [if_pos (mul_pos hxgt hygt), if_pos hxgt, if_pos hygt]; ring
  have hdelta_mul : (if δ then (if 0 < sigmaReal (x * y) then (1 : ℂ) else -1) else (1 : ℂ)) =
      (if δ then (if 0 < sigmaReal x then (1 : ℂ) else -1) else 1) *
      (if δ then (if 0 < sigmaReal y then (1 : ℂ) else -1) else 1) := by
    cases δ
    · simp
    · simpa using hsgn_mul
  have hunit_mul : (if 0 < sigmaReal (x * y) then (1 : ℂ) else -1) * (sigma1 (x * y) / (‖sigma1 (x * y)‖ : ℂ)) =
      ((if 0 < sigmaReal x then (1 : ℂ) else -1) * (sigma1 x / (‖sigma1 x‖ : ℂ))) *
      ((if 0 < sigmaReal y then (1 : ℂ) else -1) * (sigma1 y / (‖sigma1 y‖ : ℂ))) := by
    rw [hsgn_mul, map_mul, norm_mul, Complex.ofReal_mul]
    have hnx : (‖sigma1 x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hs1x
    have hny : (‖sigma1 y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hs1y
    field_simp [hnx, hny]
  have hlog_mul : Real.log ((sigmaReal (x * y)) ^ 2 / sigma1NormSq (x * y)) =
      Real.log ((sigmaReal x) ^ 2 / sigma1NormSq x) +
      Real.log ((sigmaReal y) ^ 2 / sigma1NormSq y) := by
    have hpos_x : 0 < (sigmaReal x) ^ 2 / sigma1NormSq x :=
      div_pos (sq_pos_of_ne_zero hs0x) (by rw [sigma1NormSq_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs1x))
    have hpos_y : 0 < (sigmaReal y) ^ 2 / sigma1NormSq y :=
      div_pos (sq_pos_of_ne_zero hs0y) (by rw [sigma1NormSq_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs1y))
    rw [← Real.log_mul hpos_x.ne' hpos_y.ne']
    congr 1
    rw [map_mul, mul_pow, sigma1NormSq_eq_norm_sq, sigma1NormSq_eq_norm_sq, sigma1NormSq_eq_norm_sq,
      map_mul, norm_mul, mul_pow]
    ring
  rw [hdelta_mul, hunit_mul, mul_zpow, hlog_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

lemma grossencharReal_neg (μ : ℝ) (k : ℤ) (δ : Bool) (z : CubicInt) :
    grossencharReal μ k δ (-z) = (if δ then -1 else 1) * grossencharReal μ k δ z := by
  by_cases hz : z = 0
  · subst hz; simp [grossencharReal_zero]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  unfold grossencharReal
  rw [if_neg hnz, if_neg hz]
  have hs0 : sigmaReal z ≠ 0 := sigma0_ne_zero_of_ne_zero hz
  have hsgn : (if 0 < sigmaReal (-z) then (1 : ℂ) else -1) =
      -(if 0 < sigmaReal z then (1 : ℂ) else -1) := by
    rw [map_neg]
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · rw [if_pos (neg_pos.mpr hlt), if_neg (not_lt.mpr hlt.le)]; ring
    · rw [if_neg (not_lt.mpr (neg_nonpos.mpr hgt.le)), if_pos hgt]
  have hnsq : sigma1NormSq (-z) = sigma1NormSq z := by
    unfold sigma1NormSq; rw [map_neg, Complex.normSq_neg]
  rw [hsgn, map_neg, norm_neg, neg_div, neg_mul_neg, map_neg, neg_sq, hnsq]
  cases δ <;> simp <;> ring

lemma grossencharReal_fundUnit (μ : ℝ) (k : ℤ) (δ : Bool) :
    grossencharReal μ k δ CubicInt.fundUnit = Complex.exp (Complex.I * ((2 * Real.pi * μ : ℝ) : ℂ)) := by
  have hne : CubicInt.fundUnit ≠ 0 := by
    intro h
    have := CubicInt.fundUnit_mul_inv
    rw [h, zero_mul] at this
    exact (by decide : (0 : CubicInt) ≠ 1) this
  have hfg : grossencharReal 0 k false CubicInt.fundUnit = 1 := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, grossencharReal_of_int, grossenchar_fundUnit]
  have hsig0 : sigmaReal CubicInt.fundUnit = eps0 := rfl
  have hsig_pos : 0 < sigmaReal CubicInt.fundUnit := by
    rw [hsig0]; exact eps0_pos
  have hlog_eq : Real.log ((sigmaReal CubicInt.fundUnit) ^ 2 / sigma1NormSq CubicInt.fundUnit) =
      3 * Real.log eps0 := by
    have hnorm1 : (CubicInt.fundUnit.norm : ℝ) = 1 := by
      have : CubicInt.fundUnit.norm = 1 := by unfold CubicInt.fundUnit CubicInt.norm; decide
      exact_mod_cast this
    have hprod := norm_eq_sigma0_mul_sigma1NormSq CubicInt.fundUnit
    rw [hnorm1, hsig0] at hprod
    have hnsq : sigma1NormSq CubicInt.fundUnit = eps0⁻¹ := by
      have : eps0 ≠ 0 := eps0_pos.ne'
      field_simp [this]; linarith
    rw [hsig0, hnsq, div_inv_eq_mul, ← pow_succ, Real.log_pow]
    push_cast; ring
  have hrel : grossencharReal μ k δ CubicInt.fundUnit =
      grossencharReal 0 k false CubicInt.fundUnit *
        Complex.exp (Complex.I * ((2 * Real.pi * μ : ℝ) : ℂ)) := by
    unfold grossencharReal
    rw [if_neg hne, if_pos hsig_pos]
    have hδ : (if δ then (1 : ℂ) else 1) = 1 := by cases δ <;> rfl
    rw [hδ, hlog_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hexp_eq :
        Complex.exp (Complex.I *
          (((2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
          ((3 * Real.log eps0 : ℝ) : ℂ)) =
        Complex.exp (Complex.I *
          (((2 * Real.pi * 0 - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
          ((3 * Real.log eps0 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * μ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hlog_ne : (Real.log eps0 : ℂ) ≠ 0 := by exact_mod_cast log_eps0_pos.ne'
      push_cast
      field_simp [hlog_ne]
      ring
    rw [hexp_eq, ← mul_assoc]
    simp only [hne, ↓reduceIte]
  rw [hrel, hfg, one_mul]

/-- Sign bit `δ_χ` such that `χ(-1) = if δ_χ then -1 else 1`. -/
noncomputable def deltaOf {M : ℕ} (χ : RayChar M) : Bool :=
  decide (χ.val (-1) = -1)

/-- Phase shift `θ_χ ∈ [0, 1)` such that `χ(fundUnit) = exp(-2πi θ_χ)`. -/
noncomputable def thetaOf {M : ℕ} (χ : RayChar M) : ℝ :=
  let a := Complex.arg (χ.val CubicInt.fundUnit)
  if a ≤ 0 then -a / (2 * Real.pi) else 1 - a / (2 * Real.pi)

lemma deltaOf_spec {M : ℕ} (χ : RayChar M) :
    χ.val (-1) * (if deltaOf χ then (-1 : ℂ) else 1) = 1 := by
  have hsq : χ.val (-1) * χ.val (-1) = 1 := by
    rw [← χ.map_mul, show (-1 : CubicInt) * (-1 : CubicInt) = 1 by ring, χ.map_one]
  have hpm : χ.val (-1) = 1 ∨ χ.val (-1) = -1 := by
    have : (χ.val (-1) - 1) * (χ.val (-1) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  unfold deltaOf
  rcases hpm with h1 | h2
  · have hne : (1 : ℂ) ≠ -1 := by norm_num
    simp [h1, hne]
  · simp [h2]

lemma thetaOf_spec {M : ℕ} (χ : RayChar M) :
    χ.val CubicInt.fundUnit * Complex.exp (Complex.I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) = 1 := by
  have hnorm1 : ‖χ.val CubicInt.fundUnit‖ = 1 := by
    apply χ.norm_eq_one_of_coprime
    have : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; decide
    rw [this]; exact Nat.coprime_one_left M
  have hval := Complex.norm_mul_exp_arg_mul_I (χ.val CubicInt.fundUnit)
  rw [hnorm1, Complex.ofReal_one, one_mul] at hval
  rw [← hval, ← Complex.exp_add]
  unfold thetaOf
  dsimp only
  split_ifs with ha
  · have hsum : (Complex.arg (χ.val CubicInt.fundUnit) : ℂ) * Complex.I +
        Complex.I * ((2 * Real.pi * (-Complex.arg (χ.val CubicInt.fundUnit) / (2 * Real.pi)) : ℝ) : ℂ) = 0 := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
      rw [mul_div_cancel₀ _ h2pi]; push_cast; ring
    rw [hsum, Complex.exp_zero]
  · have hsum : (Complex.arg (χ.val CubicInt.fundUnit) : ℂ) * Complex.I +
        Complex.I * ((2 * Real.pi * (1 - Complex.arg (χ.val CubicInt.fundUnit) / (2 * Real.pi)) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
      have hrew : 2 * Real.pi * (1 - Complex.arg (χ.val CubicInt.fundUnit) / (2 * Real.pi)) =
          2 * Real.pi - Complex.arg (χ.val CubicInt.fundUnit) := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ h2pi]
      rw [hrew]; push_cast; ring
    rw [hsum, Complex.exp_two_pi_mul_I]

lemma thetaOf_trivial (M : ℕ) : thetaOf (RayChar.trivial M) = 0 := by
  have h1 : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
    unfold RayChar.trivial
    have : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; decide
    simp [this]
  unfold thetaOf; rw [h1, Complex.arg_one]; simp

lemma deltaOf_trivial (M : ℕ) : deltaOf (RayChar.trivial M) = false := by
  have h1 : (RayChar.trivial M).val (-1) = 1 := by
    unfold RayChar.trivial
    have : (-1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; decide
    simp [this]
  unfold deltaOf; rw [h1]; norm_num

/-- **Compensated Ray-Class Grossencharacter**: completely multiplicative AND unit-invariant
    for EVERY `χ : RayChar M` and EVERY `(j, k) : ℤ × ℤ`. -/
noncomputable def rayGrossenchar {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : CubicInt) : ℂ :=
  χ.val z * grossencharReal ((j : ℝ) + thetaOf χ) k (deltaOf χ) z

lemma rayGrossenchar_zero {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayGrossenchar χ j k 0 = 0 := by
  unfold rayGrossenchar; rw [grossencharReal_zero, mul_zero]

lemma rayGrossenchar_mul {M : ℕ} (χ : RayChar M) (j k : ℤ) (x y : CubicInt) :
    rayGrossenchar χ j k (x * y) = rayGrossenchar χ j k x * rayGrossenchar χ j k y := by
  unfold rayGrossenchar
  rw [χ.map_mul, grossencharReal_mul]; ring

lemma rayGrossenchar_neg {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : CubicInt) :
    rayGrossenchar χ j k (-z) = rayGrossenchar χ j k z := by
  unfold rayGrossenchar
  rw [show -z = (-1 : CubicInt) * z by ring, χ.map_mul, ← show -z = (-1 : CubicInt) * z by ring,
    grossencharReal_neg]
  calc χ.val (-1) * χ.val z * ((if deltaOf χ then -1 else 1) * grossencharReal ((j : ℝ) + thetaOf χ) k (deltaOf χ) z)
      = (χ.val (-1) * (if deltaOf χ then -1 else 1)) *
          (χ.val z * grossencharReal ((j : ℝ) + thetaOf χ) k (deltaOf χ) z) := by ring
    _ = 1 * _ := by rw [deltaOf_spec]
    _ = _ := one_mul _

lemma rayGrossenchar_fundUnit {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayGrossenchar χ j k CubicInt.fundUnit = 1 := by
  unfold rayGrossenchar
  rw [grossencharReal_fundUnit]
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * ((j : ℝ) + thetaOf χ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) := by
    have hsplit : Complex.I * ((2 * Real.pi * ((j : ℝ) + thetaOf χ) : ℝ) : ℂ) =
        (j : ℂ) * (2 * Real.pi * Complex.I) + Complex.I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp, thetaOf_spec]

lemma rayGrossenchar_associated {M : ℕ} (χ : RayChar M) (j k : ℤ) {x y : CubicInt}
    (h : Associated x y) : rayGrossenchar χ j k x = rayGrossenchar χ j k y := by
  rcases h with ⟨u, rfl⟩
  have hinv : rayGrossenchar χ j k CubicInt.fundUnitInv = 1 := by
    have h1 := rayGrossenchar_mul χ j k CubicInt.fundUnit CubicInt.fundUnitInv
    have h1' : rayGrossenchar χ j k 1 = 1 := by
      unfold rayGrossenchar; rw [χ.map_one, one_mul]
      have h10 : (1 : CubicInt) ≠ 0 := by decide
      unfold grossencharReal
      rw [if_neg h10]
      have hs0 : sigmaReal 1 = 1 := map_one _
      have hs1 : sigma1 1 = 1 := map_one _
      have hnsq : sigma1NormSq 1 = 1 := by unfold sigma1NormSq; rw [hs1, Complex.normSq_one]
      rw [hs0, hs1, hnsq]
      cases deltaOf χ <;> simp
    rw [CubicInt.fundUnit_mul_inv, h1', rayGrossenchar_fundUnit, one_mul] at h1
    exact h1.symm
  have hpow : ∀ n : ℤ, rayGrossenchar χ j k (fundUnitZPow n) = 1 := by
    intro n
    cases n with
    | ofNat m =>
      induction m with
      | zero =>
        change rayGrossenchar χ j k 1 = 1
        have h1 := rayGrossenchar_mul χ j k CubicInt.fundUnit CubicInt.fundUnitInv
        rw [CubicInt.fundUnit_mul_inv, rayGrossenchar_fundUnit, hinv, one_mul] at h1
        exact h1
      | succ m ih =>
        have hsucc : fundUnitZPow (Int.ofNat (m + 1)) = CubicInt.fundUnit * fundUnitZPow (Int.ofNat m) := by
          unfold fundUnitZPow; simp [pow_succ']
        rw [hsucc, rayGrossenchar_mul, rayGrossenchar_fundUnit, one_mul, ih]
    | negSucc m =>
      induction m with
      | zero => exact hinv
      | succ m ih =>
        have hsucc : fundUnitZPow (Int.negSucc (m + 1)) =
            CubicInt.fundUnitInv * fundUnitZPow (Int.negSucc m) := by
          unfold fundUnitZPow; simp [pow_succ']
        rw [hsucc, rayGrossenchar_mul, hinv, one_mul, ih]
  obtain ⟨n, hn | hn⟩ := (isUnit_iff_eq_pm_fundUnitZPow (u : CubicInt)).mp u.isUnit
  · rw [rayGrossenchar_mul, hn, hpow, mul_one]
  · rw [rayGrossenchar_mul, hn, rayGrossenchar_neg, hpow, mul_one]

lemma norm_rayGrossenchar_le_one {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : CubicInt) :
    ‖rayGrossenchar χ j k z‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; rw [rayGrossenchar_zero, norm_zero]; norm_num
  unfold rayGrossenchar
  rw [norm_mul, norm_grossencharReal _ _ _ hz, mul_one]
  exact χ.norm_le_one z

/-! ## Section 3: Continuous Grossencharacter on `omegaSet R` and Shifted Congruence Asymptotic -/

/-- Continuous Grossencharacter function on `R × C` matching `grossencharReal` on `omegaSet R`. -/
noncomputable def omegaGrossen (μ : ℝ) (k : ℤ) (p : ℝ × ℂ) : ℂ :=
  (p.2 / (‖p.2‖ : ℂ)) ^ k *
    Complex.exp (Complex.I *
      (((2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
      ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ))

lemma grossencharReal_eq_omegaGrossen {μ : ℝ} {k : ℤ} {δ : Bool} {z : CubicInt}
    (hdom : inFundDomain z) :
    grossencharReal μ k δ z = omegaGrossen μ k (embedMap (toRC z)) := by
  have hz : z ≠ 0 := ne_zero_of_inFundDomain hdom
  have hs0 : 0 < sigmaReal z := hdom.1
  unfold grossencharReal omegaGrossen
  rw [if_neg hz, if_pos hs0, embedMap_toRC, sigma1NormSq_eq_norm_sq]
  cases δ <;> simp

lemma norm_omegaGrossen_le_one (μ : ℝ) (k : ℤ) (p : ℝ × ℂ) :
    ‖omegaGrossen μ k p‖ ≤ 1 := by
  unfold omegaGrossen
  have hexp : ‖Complex.exp (Complex.I *
      (((2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
      ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, mul_one, norm_zpow]
  by_cases hp : p.2 = 0
  · rw [hp, zero_div, norm_zero]
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Int.ofNat_eq_coe, zpow_natCast, zero_pow (Nat.succ_ne_zero n)]
        norm_num
    | negSucc n => simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hp), one_zpow]

/-- Unit-circle rotation on `ℂ` as a linear isometry equivalence. -/
private noncomputable def complexRot (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  { toLinearEquiv :=
      { toFun := fun w => u * w
        invFun := fun w => u⁻¹ * w
        map_add' := fun x y => mul_add u x y
        map_smul' := fun c x => by simp [Complex.real_smul]; ring
        left_inv := fun x => by
          have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
          simp [← mul_assoc, inv_mul_cancel₀ hu0]
        right_inv := fun x => by
          have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
          simp [← mul_assoc, mul_inv_cancel₀ hu0] }
    norm_map' := fun w => by simp [hu] }

/-- Exact vanishing of `∫_{omegaSet R} omegaGrossen j k = 0` when `k ≠ 0`. -/
private lemma integral_omegaGrossen_eq_zero_of_k_ne {j k : ℤ} (hk : k ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∫ p in omegaSet R, omegaGrossen (j : ℝ) k p = 0 := by
  have hmeas_om : MeasurableSet (omegaSet R) := measurableSet_omegaSet R
  set u : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    unfold u; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  have huk : u ^ k = -1 := by
    unfold u
    rw [← Complex.exp_int_mul]
    have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      push_cast; field_simp [hkC]
    rw [harg, Complex.exp_pi_mul_I]
  set rot : ℂ ≃ₗᵢ[ℝ] ℂ := complexRot u hu_norm
  have hrot_apply : ∀ w : ℂ, rot w = u * w := fun _ => rfl
  have hT_mp : MeasurePreserving (Prod.map (id : ℝ → ℝ) (⇑rot)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.prod (MeasurePreserving.id volume) rot.measurePreserving
  have hT_emb : MeasurableEmbedding (Prod.map (id : ℝ → ℝ) (⇑rot)) :=
    MeasurableEmbedding.prodMap MeasurableEmbedding.id rot.toHomeomorph.measurableEmbedding
  have hT_pre : (Prod.map (id : ℝ → ℝ) (⇑rot)) ⁻¹' (omegaSet R) = omegaSet R := by
    ext ⟨r, w⟩
    simp only [mem_preimage, Prod.map_apply, id_eq, hrot_apply, omegaSet, mem_ofPred_eq]
    change 0 < r ∧ ‖u * w‖ ^ 2 ≤ r ^ 2 ∧ r ^ 2 < eps0 ^ 3 * ‖u * w‖ ^ 2 ∧ r * ‖u * w‖ ^ 2 ≤ R ^ 3 ↔
      0 < r ∧ ‖w‖ ^ 2 ≤ r ^ 2 ∧ r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 ∧ r * ‖w‖ ^ 2 ≤ R ^ 3
    simp [hu_norm]
  have hT_val : ∀ p : ℝ × ℂ, omegaGrossen (j : ℝ) k (Prod.map id (⇑rot) p) = -omegaGrossen (j : ℝ) k p := by
    rintro ⟨r, w⟩
    simp only [Prod.map_apply, id_eq, hrot_apply, omegaGrossen]
    rw [norm_mul, hu_norm, one_mul, mul_div_assoc, mul_zpow, huk]
    ring
  have hchg := hT_mp.setIntegral_preimage_emb hT_emb (omegaGrossen (j : ℝ) k) (omegaSet R)
  rw [hT_pre] at hchg
  have hneg : ∫ p in omegaSet R, omegaGrossen (j : ℝ) k (Prod.map id (⇑rot) p) =
      -(∫ p in omegaSet R, omegaGrossen (j : ℝ) k p) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hmeas_om (fun p _ => hT_val p)
  have heq : (∫ p in omegaSet R, omegaGrossen (j : ℝ) k p) =
      -(∫ p in omegaSet R, omegaGrossen (j : ℝ) k p) :=
    hchg.symm.trans hneg
  have h2 : (2 : ℂ) * (∫ p in omegaSet R, omegaGrossen (j : ℝ) k p) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Helper: annulus integral `∫_{a < ‖w‖^2 ≤ b} exp(-i α log(‖w‖^2)) dw` for `0 < a ≤ b`. -/
private lemma integral_annulus_log_power (α : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ w in {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b},
      Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
        (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log b : ℝ) : ℂ)) -
         Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log a : ℝ) : ℂ))) := by
  have hden_ne : (1 : ℂ) - Complex.I * (α : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hmeas_ann : MeasurableSet {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.pow_const 2)).inter
      (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)
  have hpolar :
      ∫ w in {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b},
        Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) =
      ∫ p in Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (p.1 ^ 2) : ℝ) : ℂ)) := by
    rw [← integral_indicator hmeas_ann, ← Complex.integral_comp_polarCoord_symm]
    have hsub : Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
      intro p hp
      refine ⟨?_, hp.2⟩
      exact lt_trans (Real.sqrt_pos.mpr ha) hp.1.1
    have hind :
        ∫ p in Complex.polarCoord.target,
          (Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p : ℝ × ℝ => (p.1 : ℂ) *
              Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (p.1 ^ 2) : ℝ) : ℂ))) p =
        ∫ p in Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi,
          (p.1 : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (p.1 ^ 2) : ℝ) : ℂ)) := by
      rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
        inter_eq_right.mpr hsub]
    rw [← hind]
    refine setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet ?_
    intro p hp
    dsimp only
    have hp1 : 0 < p.1 := hp.1
    have hnorm_symm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
    have hmem_iff : Complex.polarCoord.symm p ∈ {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} ↔
        p ∈ Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi := by
      simp only [mem_ofPred_eq, hnorm_symm, mem_prod, mem_Ioc, hp.2, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(Real.sqrt_lt' hp1).mpr h1, (Real.le_sqrt hp1.le hb.le).mpr h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(Real.sqrt_lt' hp1).mp h1, (Real.le_sqrt hp1.le hb.le).mp h2⟩
    by_cases hmem : p ∈ Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hmem, indicator_of_mem (hmem_iff.mpr hmem), hnorm_symm]
      simp [Complex.real_smul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hmem_iff.mp hmem), smul_zero]
  rw [hpolar]
  have hprod :
      ∫ p in Ioc (Real.sqrt a) (Real.sqrt b) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (p.1 ^ 2) : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ) *
        ∫ ρ in Ioc (Real.sqrt a) (Real.sqrt b),
          (ρ : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)) := by
    have h1 := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun ρ : ℝ => (ρ : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)))
      (g := fun _ : ℝ => (1 : ℂ))
      (s := Ioc (Real.sqrt a) (Real.sqrt b)) (t := Ioo (-Real.pi) Real.pi)
    simp only [mul_one, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi),
      Complex.real_smul] at h1
    rw [Measure.volume_eq_prod, h1, Complex.ofReal_add]; ring
  rw [hprod, ← intervalIntegral.integral_of_le (Real.sqrt_le_sqrt hab)]
  set F : ℝ → ℂ := fun ρ =>
    ((1 : ℂ) / (2 * (1 - Complex.I * (α : ℂ)))) *
      Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ))
  have hderiv : ∀ ρ ∈ uIcc (Real.sqrt a) (Real.sqrt b),
      HasDerivAt F ((ρ : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ))) ρ := by
    intro ρ hρ
    rw [uIcc_of_le (Real.sqrt_le_sqrt hab)] at hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr ha) hρ.1
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hlog_d : HasDerivAt (fun x : ℝ => Real.log (x ^ 2)) (2 / ρ) ρ := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
        simpa using hasDerivAt_pow 2 ρ
      have hcomp := HasDerivAt.log hsq (pow_ne_zero 2 hρ_ne)
      convert hcomp using 1
      field_simp [hρ_ne]
    have hlogC : HasDerivAt (fun x : ℝ => ((Real.log (x ^ 2) : ℝ) : ℂ)) ((2 / ρ : ℝ) : ℂ) ρ :=
      hlog_d.ofReal_comp
    have hexp : HasDerivAt
        (fun x : ℝ => Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (x ^ 2) : ℝ) : ℂ)))
        (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)) *
          ((1 - Complex.I * (α : ℂ)) * ((2 / ρ : ℝ) : ℂ))) ρ :=
      (hlogC.const_mul (1 - Complex.I * (α : ℂ))).cexp
    have hF := hexp.const_mul ((1 : ℂ) / (2 * (1 - Complex.I * (α : ℂ))))
    convert hF using 1
    have hsplit : Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)) =
        ((ρ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)) := by
      rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add, ← neg_mul]
      congr 1
      rw [← Complex.ofReal_exp, Real.exp_log (sq_pos_of_pos hρ_pos)]
    rw [hsplit]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_ne
    push_cast
    field_simp [hden_ne, hρC]
  have hint_ρ : IntervalIntegrable
      (fun ρ : ℝ => (ρ : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (ρ ^ 2) : ℝ) : ℂ)))
      volume (Real.sqrt a) (Real.sqrt b) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (Real.sqrt_le_sqrt hab)]
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr ha) hρ.1
    refine ContinuousWithinAt.mul Complex.continuous_ofReal.continuousWithinAt ?_
    refine Complex.continuous_exp.continuousAt.comp_continuousWithinAt ?_
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    refine Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt ?_
    have hlog_cont : ContinuousAt (fun x : ℝ => Real.log (x ^ 2)) ρ :=
      ((hasDerivAt_pow 2 ρ).log (pow_ne_zero 2 hρ_pos.ne')).continuousAt
    exact hlog_cont.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ρ]
  simp only [F, Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]
  field_simp [hden_ne]

/-- Exact vanishing of `∫_{omegaSet R} omegaGrossen j 0 = 0` when `j ≠ 0`. -/
private lemma integral_omegaGrossen_eq_zero_of_k_eq {j : ℤ} (hj : j ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∫ p in omegaSet R, omegaGrossen (j : ℝ) 0 p = 0 := by
  have hmeas_om : MeasurableSet (omegaSet R) := measurableSet_omegaSet R
  have hint : IntegrableOn (omegaGrossen (j : ℝ) 0) (omegaSet R) volume := by
    have hfin : volume (omegaSet R) < ⊤ := by
      rw [volume_omegaSet hR]; exact ENNReal.ofReal_lt_top
    refine Integrable.mono' (integrableOn_const hfin.ne (C := (1 : ℝ))) ?_ ?_
    · unfold omegaGrossen
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.mul ?_ ?_
      · exact (measurable_snd.div (Complex.continuous_ofReal.measurable.comp measurable_snd.norm)).pow_const 0
      · refine Complex.continuous_exp.measurable.comp ?_
        refine Measurable.mul measurable_const ?_
        exact Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp ((measurable_fst.pow_const 2).div (measurable_snd.norm.pow_const 2)))
    · filter_upwards with p
      exact norm_omegaGrossen_le_one (j : ℝ) 0 p
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (3 * Real.log eps0)
  have hα_ne : α ≠ 0 := by
    unfold α
    have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hden : 3 * Real.log eps0 ≠ 0 := by positivity [log_eps0_pos]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hjR) hden
  have hf_eq : ∀ p ∈ omegaSet R,
      omegaGrossen (j : ℝ) 0 p =
        Complex.exp (Complex.I * (α : ℂ) * ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ)) := by
    intro p _
    unfold omegaGrossen α
    simp
  rw [setIntegral_congr_fun hmeas_om hf_eq]
  have he3_eq1 : Complex.exp (Complex.I * (α : ℂ) * ((3 * Real.log eps0 : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * (α : ℂ) * ((3 * Real.log eps0 : ℝ) : ℂ) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold α
      have hlog_ne : (Real.log eps0 : ℂ) ≠ 0 := by exact_mod_cast log_eps0_pos.ne'
      push_cast; field_simp [hlog_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hannulus := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) => integral_annulus_log_power α ha hab
  -- Now apply Fubini (`MeasureTheory.integral_prod`) on `omegaSet R`.
  have hf_ind : Integrable
      ((omegaSet R).indicator (fun p : ℝ × ℂ =>
        Complex.exp (Complex.I * (α : ℂ) * ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ)))) volume := by
    rw [integrable_indicator_iff hmeas_om]
    exact hint.congr_fun (fun p hp => hf_eq p hp) hmeas_om
  rw [← integral_indicator hmeas_om, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hf_ind]
  -- Evaluate the inner integral over `w` for every `r : ℝ`.
  have hinner : ∀ r : ℝ,
      ∫ w : ℂ,
        (omegaSet R).indicator (fun p : ℝ × ℂ =>
          Complex.exp (Complex.I * (α : ℂ) * ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ))) (r, w) =
      if 0 < r ∧ r ≤ R then
        ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) * (1 - ((eps0⁻¹ ^ 3 : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ)
      else if R < r ∧ r < eps0 * R then
        ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
          (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3) : ℝ) : ℂ)) *
            Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)) -
           ((eps0⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ))
      else 0 := by
    intro r
    have hslice_eq :
        (fun w : ℂ => (omegaSet R).indicator (fun p : ℝ × ℂ =>
          Complex.exp (Complex.I * (α : ℂ) * ((Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) : ℝ) : ℂ))) (r, w)) =
        {w : ℂ | (r, w) ∈ omegaSet R}.indicator (fun w : ℂ =>
          Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2 / ‖w‖ ^ 2) : ℝ) : ℂ))) := by
      ext w; by_cases h : (r, w) ∈ omegaSet R <;> simp [indicator, h]
    rw [hslice_eq]
    by_cases h1 : 0 < r ∧ r ≤ R
    · rw [if_pos h1]
      have hr_pos : 0 < r := h1.1
      have heps_pos : 0 < eps0 := eps0_pos
      have hset : {w : ℂ | (r, w) ∈ omegaSet R} = {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ r ^ 2} := by
        ext w
        simp only [mem_setOf_eq, omegaSet, mem_ofPred_eq]
        change (0 < r ∧ ‖w‖ ^ 2 ≤ r ^ 2 ∧ r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 ∧ r * ‖w‖ ^ 2 ≤ R ^ 3) ↔
          (r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ r ^ 2)
        have hdiv : r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ↔ r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 := by
          rw [div_lt_iff₀ (pow_pos heps_pos 3), mul_comm]
        constructor
        · rintro ⟨_, hle, hlt, _⟩; exact ⟨hdiv.mpr hlt, hle⟩
        · rintro ⟨hlt, hle⟩
          refine ⟨hr_pos, hle, hdiv.mp hlt, ?_⟩
          calc r * ‖w‖ ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_left hle hr_pos.le
            _ = r ^ 3 := by ring
            _ ≤ R ^ 3 := pow_le_pow_left₀ hr_pos.le h1.2 3
      have hmeas_s1 : MeasurableSet {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ r ^ 2} :=
        (measurableSet_lt measurable_const (continuous_norm.measurable.pow_const 2)).inter
          (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)
      rw [hset, integral_indicator hmeas_s1]
      have hfac : ∀ w ∈ {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ r ^ 2},
          Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2 / ‖w‖ ^ 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) := by
        intro w hw
        have hw_pos : 0 < ‖w‖ ^ 2 := lt_trans (div_pos (sq_pos_of_pos hr_pos) (pow_pos heps_pos 3)) hw.1
        rw [Real.log_div (pow_ne_zero 2 hr_pos.ne') hw_pos.ne', Complex.ofReal_sub, mul_sub,
          sub_eq_add_neg, Complex.exp_add, ← neg_mul]
      rw [setIntegral_congr_fun hmeas_s1 hfac, integral_const_mul]
      have ha_pos : 0 < r ^ 2 / eps0 ^ 3 := div_pos (sq_pos_of_pos hr_pos) (pow_pos heps_pos 3)
      have hab : r ^ 2 / eps0 ^ 3 ≤ r ^ 2 :=
        div_le_self (sq_nonneg r) (one_le_pow₀ eps0_gt_one.le)
      rw [hannulus ha_pos hab]
      have hterm1 : Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
          Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2) : ℝ) : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.exp_add]
        have harg : Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ) +
            (1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2) : ℝ) : ℂ) = ((Real.log (r ^ 2) : ℝ) : ℂ) := by ring
        rw [harg, ← Complex.ofReal_exp, Real.exp_log (sq_pos_of_pos hr_pos)]
      have hterm2 : Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
          Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ)) =
          ((eps0⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by
        rw [Real.log_div (pow_ne_zero 2 hr_pos.ne') (pow_ne_zero 3 heps_pos.ne'), Real.log_pow eps0 3,
          ← Complex.exp_add]
        have harg : Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ) +
            (1 - Complex.I * (α : ℂ)) * (((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ)) =
            ((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ) +
              Complex.I * (α : ℂ) * ((3 * Real.log eps0 : ℝ) : ℂ) := by
          push_cast; ring
        have hcast3 : (((Real.log (r ^ 2) - ((3 : ℕ) : ℝ) * Real.log eps0 : ℝ) : ℂ)) =
            ((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ) := by norm_num
        rw [hcast3, harg, Complex.exp_add, he3_eq1, mul_one, ← Complex.ofReal_exp, Real.exp_sub,
          Real.exp_log (sq_pos_of_pos hr_pos),
          show Real.exp (3 * Real.log eps0) = eps0 ^ 3 by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log heps_pos]]
        push_cast; rw [div_eq_inv_mul, inv_pow]
      calc Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
            (((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
              (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2) : ℝ) : ℂ)) -
               Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ))))
          = ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
              (Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
                Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2) : ℝ) : ℂ)) -
               Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
                Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ))) := by ring
        _ = ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) * (1 - ((eps0⁻¹ ^ 3 : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) := by
              rw [hterm1, hterm2]; ring
    · rw [if_neg h1]
      by_cases h2 : R < r ∧ r < eps0 * R
      · rw [if_pos h2]
        have hr_pos : 0 < r := lt_trans hR h2.1
        have heps_pos : 0 < eps0 := eps0_pos
        have hset : {w : ℂ | (r, w) ∈ omegaSet R} =
            {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ R ^ 3 / r} := by
          ext w
          simp only [mem_setOf_eq, omegaSet, mem_ofPred_eq]
          change (0 < r ∧ ‖w‖ ^ 2 ≤ r ^ 2 ∧ r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 ∧ r * ‖w‖ ^ 2 ≤ R ^ 3) ↔
            (r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ R ^ 3 / r)
          have hdiv1 : r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ↔ r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 := by
            rw [div_lt_iff₀ (pow_pos heps_pos 3), mul_comm]
          have hdiv2 : ‖w‖ ^ 2 ≤ R ^ 3 / r ↔ r * ‖w‖ ^ 2 ≤ R ^ 3 := by
            rw [le_div_iff₀ hr_pos, mul_comm]
          constructor
          · rintro ⟨_, _, hlt, hle⟩; exact ⟨hdiv1.mpr hlt, hdiv2.mpr hle⟩
          · rintro ⟨hlt, hle⟩
            refine ⟨hr_pos, ?_, hdiv1.mp hlt, hdiv2.mp hle⟩
            calc ‖w‖ ^ 2 ≤ R ^ 3 / r := hle
              _ ≤ r ^ 3 / r := div_le_div_of_nonneg_right (pow_le_pow_left₀ hR.le h2.1.le 3) hr_pos.le
              _ = r ^ 2 := by field_simp [hr_pos.ne']
        have hmeas_s2 : MeasurableSet {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ R ^ 3 / r} :=
          (measurableSet_lt measurable_const (continuous_norm.measurable.pow_const 2)).inter
            (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)
        rw [hset, integral_indicator hmeas_s2]
        have hfac : ∀ w ∈ {w : ℂ | r ^ 2 / eps0 ^ 3 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ R ^ 3 / r},
            Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2 / ‖w‖ ^ 2) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (α : ℂ)) * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) := by
          intro w hw
          have hw_pos : 0 < ‖w‖ ^ 2 := lt_trans (div_pos (sq_pos_of_pos hr_pos) (pow_pos heps_pos 3)) hw.1
          rw [Real.log_div (pow_ne_zero 2 hr_pos.ne') hw_pos.ne', Complex.ofReal_sub, mul_sub,
            sub_eq_add_neg, Complex.exp_add, ← neg_mul]
        rw [setIntegral_congr_fun hmeas_s2 hfac, integral_const_mul]
        have ha_pos : 0 < r ^ 2 / eps0 ^ 3 := div_pos (sq_pos_of_pos hr_pos) (pow_pos heps_pos 3)
        have hab : r ^ 2 / eps0 ^ 3 ≤ R ^ 3 / r := by
          rw [div_le_div_iff₀ (pow_pos heps_pos 3) hr_pos]
          have hlt : r ^ 3 < (eps0 * R) ^ 3 := pow_lt_pow_left₀ h2.2 hr_pos.le (by norm_num)
          nlinarith [mul_pow eps0 R 3]
        rw [hannulus ha_pos hab]
        have hterm1 : Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
            Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3 / r) : ℝ) : ℂ)) =
            Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3) : ℝ) : ℂ)) *
              Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)) := by
          rw [Real.log_div (pow_ne_zero 3 hR.ne') hr_pos.ne', Real.log_pow, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hterm2 : Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
            Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ)) =
            ((eps0⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by
          rw [Real.log_div (pow_ne_zero 2 hr_pos.ne') (pow_ne_zero 3 heps_pos.ne'), Real.log_pow eps0 3,
            ← Complex.exp_add]
          have harg : Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ) +
              (1 - Complex.I * (α : ℂ)) * (((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ)) =
              ((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ) +
                Complex.I * (α : ℂ) * ((3 * Real.log eps0 : ℝ) : ℂ) := by
            push_cast; ring
          have hcast3 : (((Real.log (r ^ 2) - ((3 : ℕ) : ℝ) * Real.log eps0 : ℝ) : ℂ)) =
              ((Real.log (r ^ 2) - 3 * Real.log eps0 : ℝ) : ℂ) := by norm_num
          rw [hcast3, harg, Complex.exp_add, he3_eq1, mul_one, ← Complex.ofReal_exp, Real.exp_sub,
            Real.exp_log (sq_pos_of_pos hr_pos),
            show Real.exp (3 * Real.log eps0) = eps0 ^ 3 by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log heps_pos]]
          push_cast; rw [div_eq_inv_mul, inv_pow]
        calc Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
              (((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
                (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3 / r) : ℝ) : ℂ)) -
                 Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ))))
            = ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
                (Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
                  Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3 / r) : ℝ) : ℂ)) -
                 Complex.exp (Complex.I * (α : ℂ) * ((Real.log (r ^ 2) : ℝ) : ℂ)) *
                  Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (r ^ 2 / eps0 ^ 3) : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hterm1, hterm2]
      · rw [if_neg h2]
        have hempty : {w : ℂ | (r, w) ∈ omegaSet R} = ∅ := by
          ext w
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro hmem
          have hr_pos : 0 < r := hmem.1
          have hle_R : ¬ r ≤ R := fun h => h1 ⟨hr_pos, h⟩
          have hR_lt : R < r := lt_of_not_ge hle_R
          have hge_epsR : eps0 * R ≤ r := le_of_not_gt (fun h => h2 ⟨hR_lt, h⟩)
          have hpow : (eps0 * R) ^ 3 ≤ r ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg eps0_pos.le hR.le) hge_epsR 3
          have hlt1 : r ^ 2 < eps0 ^ 3 * ‖w‖ ^ 2 := hmem.2.2.1
          have hle2 : r * ‖w‖ ^ 2 ≤ R ^ 3 := hmem.2.2.2
          have hmul : r ^ 3 < eps0 ^ 3 * (r * ‖w‖ ^ 2) := by nlinarith
          have hmul2 : eps0 ^ 3 * (r * ‖w‖ ^ 2) ≤ eps0 ^ 3 * R ^ 3 :=
            mul_le_mul_of_nonneg_left hle2 (pow_nonneg eps0_pos.le 3)
          nlinarith [mul_pow eps0 R 3]
        simp [hempty]
  simp_rw [hinner]
  -- Split the outer `r` integral into `Ioc 0 R` and `Ioo R (eps0 * R)`!
  set C1 : ℂ := ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) * (1 - ((eps0⁻¹ ^ 3 : ℝ) : ℂ))
  set C2 : ℂ := ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
    Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3) : ℝ) : ℂ))
  set C3 : ℂ := ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) * ((eps0⁻¹ ^ 3 : ℝ) : ℂ)
  let f1 : ℝ → ℂ := (Ioc 0 R).indicator (fun r : ℝ => C1 * ((r ^ 2 : ℝ) : ℂ))
  let f2 : ℝ → ℂ := (Ioo R (eps0 * R)).indicator (fun r : ℝ =>
    C2 * Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)))
  let f3 : ℝ → ℂ := (Ioo R (eps0 * R)).indicator (fun r : ℝ => C3 * ((r ^ 2 : ℝ) : ℂ))
  have hsplit_r :
      (fun r : ℝ =>
        if 0 < r ∧ r ≤ R then
          ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) * (1 - ((eps0⁻¹ ^ 3 : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ)
        else if R < r ∧ r < eps0 * R then
          ((Real.pi : ℂ) / (1 - Complex.I * (α : ℂ))) *
            (Complex.exp ((1 - Complex.I * (α : ℂ)) * ((Real.log (R ^ 3) : ℝ) : ℂ)) *
              Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)) -
             ((eps0⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ))
        else 0) = fun r => f1 r + (f2 r - f3 r) := by
    ext r
    by_cases h1 : 0 < r ∧ r ≤ R
    · have h1m : r ∈ Ioc 0 R := h1
      have hnot2 : r ∉ Ioo R (eps0 * R) := fun h => not_lt_of_ge h1.2 h.1
      rw [if_pos h1]
      simp only [f1, f2, f3, indicator_of_mem h1m, indicator_of_notMem hnot2, sub_self, add_zero, C1]
    · have h1nm : r ∉ Ioc 0 R := h1
      by_cases h2 : R < r ∧ r < eps0 * R
      · have h2m : r ∈ Ioo R (eps0 * R) := h2
        rw [if_neg h1, if_pos h2]
        simp only [f1, f2, f3, indicator_of_notMem h1nm, indicator_of_mem h2m, zero_add, C2, C3]
        ring
      · have h2nm : r ∉ Ioo R (eps0 * R) := h2
        rw [if_neg h1, if_neg h2]
        simp only [f1, f2, f3, indicator_of_notMem h1nm, indicator_of_notMem h2nm, sub_self, add_zero]
  rw [hsplit_r]
  have hint1 : Integrable f1 volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hR_lt_epsR : R < eps0 * R := lt_mul_of_one_lt_left hR eps0_gt_one
  have hint2 : Integrable f2 volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    refine Complex.continuous_exp.continuousAt.comp_continuousWithinAt ?_
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (Real.continuousAt_log hr_pos.ne').continuousWithinAt
  have hint3 : Integrable f3 volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint23 : Integrable (fun r => f2 r - f3 r) volume := hint2.sub hint3
  rw [integral_add hint1 hint23, integral_sub hint2 hint3]
  simp only [f1, f2, f3, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo]
  -- Compute each of the 3 elementary 1D integrals!
  have hI1 : ∫ r in Ioc 0 R, C1 * ((r ^ 2 : ℝ) : ℂ) = C1 * (((R ^ 3 / 3 : ℝ) : ℂ)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_ofReal, integral_pow]
    push_cast; norm_num
  have hI3 : ∫ r in Ioo R (eps0 * R), C3 * ((r ^ 2 : ℝ) : ℂ) =
      C3 * ((((eps0 * R) ^ 3 - R ^ 3) / 3 : ℝ) : ℂ) := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hR_lt_epsR.le,
      intervalIntegral.integral_ofReal, integral_pow]
    push_cast; ring
  have hI2 : ∫ r in Ioo R (eps0 * R),
      C2 * Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)) = 0 := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hR_lt_epsR.le]
    have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast hα_ne
    have h3α_ne : (3 : ℂ) * Complex.I * (α : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hαC
    set G : ℝ → ℂ := fun r =>
      ((1 : ℂ) / (3 * Complex.I * (α : ℂ))) *
        Complex.exp (3 * Complex.I * (α : ℂ) * ((Real.log r : ℝ) : ℂ))
    have hG_deriv : ∀ r ∈ uIcc R (eps0 * R),
        HasDerivAt G (Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ))) r := by
      intro r hr
      rw [uIcc_of_le hR_lt_epsR.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hlogC : HasDerivAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) ((r⁻¹ : ℝ) : ℂ) r :=
        (Real.hasDerivAt_log hr_ne).ofReal_comp
      have hexp := (hlogC.const_mul (3 * Complex.I * (α : ℂ))).cexp
      have hG := hexp.const_mul ((1 : ℂ) / (3 * Complex.I * (α : ℂ)))
      convert hG using 1
      have hsplit : Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)) =
          Complex.exp (3 * Complex.I * (α : ℂ) * ((Real.log r : ℝ) : ℂ)) * ((r⁻¹ : ℝ) : ℂ) := by
        rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
          ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.ofReal_inv]
      rw [hsplit]
      field_simp [h3α_ne, hαC]
    have hint_G : IntervalIntegrable
        (fun r : ℝ => Complex.exp ((3 * Complex.I * (α : ℂ) - 1) * ((Real.log r : ℝ) : ℂ)))
        volume R (eps0 * R) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR_lt_epsR.le]
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
      refine Complex.continuous_exp.continuousAt.comp_continuousWithinAt ?_
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (Real.continuousAt_log hr_pos.ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_G]
    have hG_eq : G (eps0 * R) = G R := by
      simp only [G]
      apply congrArg (((1 : ℂ) / (3 * Complex.I * (α : ℂ))) * ·)
      have heps_pos : 0 < eps0 := eps0_pos
      rw [Real.log_mul heps_pos.ne' hR.ne', Complex.ofReal_add, mul_add, Complex.exp_add]
      have he3 : Complex.exp (3 * Complex.I * (α : ℂ) * ((Real.log eps0 : ℝ) : ℂ)) = 1 := by
        convert he3_eq1 using 2; push_cast; ring
      rw [he3, one_mul]
    rw [hG_eq, sub_self, mul_zero]
  rw [hI1, hI2, hI3, zero_sub]
  -- Final algebraic cancellation: `C1 * R^3/3 - C3 * (eps0^3 - 1) * R^3/3 = 0`!
  simp only [C1, C3]
  have heps_ne : (eps0 : ℂ) ≠ 0 := by exact_mod_cast eps0_pos.ne'
  push_cast
  field_simp [heps_ne]
  ring

/-- Exact vanishing of `∫_{omegaSet R} omegaGrossen j k = 0` for any `(j, k) ∈ ℤ × ℤ \ {(0, 0)}`. -/
theorem integral_omegaGrossen_eq_zero {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) {R : ℝ} (hR : 0 < R) :
    ∫ p in omegaSet R, omegaGrossen (j : ℝ) k p = 0 := by
  by_cases hk : k ≠ 0
  · exact integral_omegaGrossen_eq_zero_of_k_ne hk hR
  · push Not at hk; subst hk
    exact integral_omegaGrossen_eq_zero_of_k_eq (fun h => hjk (Prod.ext h rfl)) hR

end HeathBrown2001
