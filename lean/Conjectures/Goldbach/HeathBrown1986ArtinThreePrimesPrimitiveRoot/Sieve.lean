import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Coefficients
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Residues
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FactorPatterns
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.ExplicitDensity

section
/-!
# Indices for the fixed base 2

The arguments for missing_factor and exponent_bound are adapted from gfhdhytghd,
Conjectures/Goldbach/HeathBrown1986ArtinThreePrimesPrimitiveRootV2/Orders.lean,
commit ee556a1fb181d53f86fc05c7c9b04e07a79c3271, under Apache-2.0. Here the missing
factor is retained explicitly for use with the exceptional set for a single base.
-/

noncomputable section
namespace HBFixed
open HBFixedSieve

/-- A prime divisor of the index of a proper order divides the odd part. -/
private lemma missing_factor {p : ℕ} (hp : p.Prime) (h4 : 4 ∣ p - 1)
    (hodd : p / 2 = (p - 1) / 2) {x : ZMod p} (hx : x ≠ 0)
    (hns : ¬ IsSquare x) (hne : orderOf x ≠ p - 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ℓ ∣ (p - 1) / 4 ∧ ℓ * orderOf x ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := ZMod.orderOf_dvd_card_sub_one hx
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hne (by simpa using hj.symm)
  obtain ⟨ℓ, hℓ, hdiv⟩ := Nat.exists_prime_and_dvd hj1
  have hmul : ℓ * orderOf x ∣ p - 1 := by
    rw [hj, mul_comm]
    exact Nat.mul_dvd_mul_left _ hdiv
  have hℓp := dvd_trans (Nat.dvd_mul_right ℓ (orderOf x)) hmul
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    apply hns
    rw [ZMod.euler_criterion p hx, hodd, ← orderOf_dvd_iff_pow_eq_one]
    exact (Nat.dvd_div_iff_mul_dvd hℓp).mpr hmul
  refine ⟨ℓ, hℓ, lt_of_le_of_ne hℓ.two_le hℓ2.symm, ?_, hmul⟩
  have hfac : ℓ ∣ 4 * ((p - 1) / 4) := by rw [Nat.mul_div_cancel' h4]; exact hℓp
  refine (hℓ.dvd_mul.mp hfac).resolve_left ?_
  intro hd
  have hd2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hd)
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd2)

private lemma exponent_bound {X d r : ℕ} {a b : ℝ}
    (hX : 0 < X) (hle : r * d ≤ X) (hr : (X : ℝ) ^ a ≤ r) (hab : a + b = 1) :
    (d : ℝ) ≤ (X : ℝ) ^ b := by
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hX' a)
  calc (X : ℝ) ^ a * d ≤ r * (d : ℝ) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ (X : ℝ) := by exact_mod_cast hle
    _ = (X : ℝ) ^ a * (X : ℝ) ^ b := by rw [← Real.rpow_add hX', hab, Real.rpow_one]

/-- If the quarter of the group order is prime, a proper order would force p to
divide 2⁴ − 1 = 15, which the sieve has already excluded. -/
private lemma not_order_dvd_four {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    ¬ orderOf (2 : ZMod p) ∣ 4 := by
  intro ho
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ho
  have hd : p ∣ 15 := by
    rw [← ZMod.natCast_eq_zero_iff]
    calc
      ((15 : ℕ) : ZMod p) = 2 ^ 4 - 1 := by push_cast; ring
      _ = 0 := by rw [hpow, sub_self]
  rcases hp.dvd_mul.mp (show p ∣ 3 * 5 from hd) with h | h
  · exact (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
  · exact hp5.not_ge (Nat.le_of_dvd (by decide) h)

/-- A failed base-2 candidate is covered by the small-order estimate or the
exceptional set for the smaller prime factor. -/
theorem orders {X p : ℕ} {δ : ℝ} (_hδ : 0 < δ) (hp : HBFixedSieve.candidate X δ p)
    (hle : p ≤ X) (hhit : orderOf (2 : ZMod p) ≠ p - 1) :
    HBFixedSieve.smallOne X δ p ∨ p ∈ loss X δ := by
  classical
  obtain ⟨hp, hp5, hres, q, hq, hqsize, hsplit⟩ := hp
  have hX : 0 < X := by omega
  have hp1 : 0 < p - 1 := by omega
  have h4 : 4 ∣ p - 1 := by omega
  have hodd : p / 2 = (p - 1) / 2 := by omega
  have hb : base 0 = 2 := rfl
  have hn : (2 : ZMod p) ≠ 0 := by simpa only [hb, Nat.cast_ofNat] using base_ne_zero hp5 0
  have hs : ¬ IsSquare (2 : ZMod p) := by
    simpa only [hb, Nat.cast_ofNat] using nonsquare hp hp5 hres 0
  obtain ⟨ℓ, hℓ, hℓ2, hd, hm⟩ := missing_factor hp h4 hodd hn hs hhit
  rcases hsplit with h | ⟨r, hr, hrsize, h⟩
  · rw [h] at hd
    have he := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd
    have hpq : p - 1 = 4 * q := by rw [← h, Nat.mul_div_cancel' h4]
    rw [he, hpq, mul_comm 4 q] at hm
    exact (not_order_dvd_four hp hp5 (Nat.dvd_of_mul_dvd_mul_left hq.pos hm)).elim
  rw [h] at hd
  rcases hℓ.dvd_mul.mp hd with hdq | hdr
  · have he := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp hdq
    subst ℓ
    have hrq : r * q ≤ X := by rw [mul_comm, ← h]; omega
    have hu : (q : ℝ) ≤ (X : ℝ) ^ (1/2 - δ) := exponent_bound hX hrq hrsize (by ring)
    have hmem : p ∈ Finset.Icc 3 X := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    refine Or.inr (Finset.mem_filter.mpr ⟨hmem, ?_⟩)
    rcases lt_or_ge (p : ℝ) ((X : ℝ) ^ (1 - δ/16)) with hl | hl
    · exact Or.inl hl
    exact Or.inr ⟨q, hq, hℓ2, hqsize, hu, Finset.mem_filter.mpr ⟨hmem, hp, hl, hm⟩⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hℓ hr).mp hdr
    rw [he] at hm
    refine Or.inl ⟨0, ?_⟩
    rw [hb, Nat.cast_ofNat, sizeOne]
    exact exponent_bound hX ((Nat.le_of_dvd hp1 hm).trans (by omega)) hrsize (by ring)

end HBFixed
end
end

section
/-!
Adapted from the dyadic sieve bookkeeping and interpolation in
HeathBrown1986ArtinThreePrimesPrimitiveRootV2/Transfer.lean by gfhdhytghd,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ee556a1fb181d53f86fc05c7c9b04e07a79c3271
SPDX-License-Identifier: Apache-2.0
Here the successful set uses the fixed base 2, and a different exceptional
set is bounded by the pure-extension estimate.
-/

noncomputable section
namespace HBFixed
open Filter Finset HBFixedSieve
open scoped Classical

def baseTwo (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun p => p.Prime ∧ p % 120 = 53 ∧ orderOf (2 : ZMod p) = p-1)

private theorem sifted_le {H : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/10000) :
    ((lowerSet H).card:ℝ) ≤ ((baseTwo H).card:ℝ) +
      ((exception H (smallOne H δ)).card:ℝ) + ((loss H δ).card:ℝ) +
      ((balanced H δ).card:ℝ) + ((switchSet H).card:ℝ) := by
  let A := baseTwo H
  let B := exception H (smallOne H δ)
  let C := loss H δ
  let D := balanced H δ
  let E := switchSet H
  have hs : lowerSet H ⊆ A ∪ B ∪ C ∪ D ∪ E := by
    intro p hp
    rcases mem_union.mp (lower_cover hd hp) with hs|he
    · refine mem_union_left _ ?_
      rcases mem_union.mp hs with hs|hd'
      · refine mem_union_left _ ?_
        obtain ⟨hI,hs⟩ := mem_filter.mp hs
        have hr := (mem_filter.mp hp).2.2.1
        by_cases h : orderOf (2 : ZMod p) = p - 1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hI,hs.1,hr,h⟩))
        rcases HBFixed.orders hδ hs (mem_Icc.mp hI).2 h with h₁|h₃
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hI,hs.1,hs.2.1,h₁⟩))
        · exact mem_union_right _ h₃
      · exact mem_union_right _ hd'
    · exact mem_union_right _ he
  have h : (lowerSet H).card ≤ A.card + B.card + C.card + D.card + E.card := by
    have h₁ := card_le_card hs
    have h₂ := card_union_le A B
    have h₃ := card_union_le (A ∪ B) C
    have h₄ := card_union_le (A ∪ B ∪ C) D
    have h₅ := card_union_le (A ∪ B ∪ C ∪ D) E
    omega
  exact_mod_cast h

/-- The four reusable sieve estimates. Only the estimate of the loss with
a missing smaller factor needs the additional number-field argument. -/
structure Input : Prop where
  lower : ∀ᶠ k : ℕ in atTop, (657 / 1000 : ℝ) * (30 / 8) * Cstar / 32 * mass (2 ^ k) ≤
    ((lowerSet (2 ^ k)).card : ℝ)
  upper : ∀ᶠ H : ℕ in atTop,
    ((switchSet H).card : ℝ) ≤ (597/1000 : ℝ) * (30/8) * Cstar / 32 * mass H
  balanced : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ᶠ H : ℕ in atTop, ((HBFixedSieve.balanced H δ).card : ℝ) ≤ ε * mass H
  rank : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/10 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ((exception X (smallOne X δ)).card : ℝ) ≤ ε * mass X

theorem dyadic_two (est : Input) (hbnd : BadBound) :
    ∀ᶠ k : ℕ in atTop, (1/350:ℝ) * 2 * mass (2^k) ≤ ((baseTwo (2^k)).card:ℝ) := by
  let ε := (1/3000:ℝ) * sieveDensity
  have he : 0 < ε := mul_pos (by norm_num) density_pos
  obtain ⟨δ₀,hδ₀,hbal⟩ := est.balanced ε he
  let δ : ℝ := min δ₀ (1/10000)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hd : δ ≤ 1/10000 := min_le_right _ _
  have hd' : δ ≤ 1/10 := by linarith
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [est.lower,ht.eventually est.upper,
    ht.eventually (hbal δ hδ (min_le_left _ _)),ht.eventually (est.rank hδ hd' ε he),
    ht.eventually (loss_bound hbnd hδ hd ε he)] with k hlo hsw hb h₁ h₃
  change ((loss (2^k) δ).card:ℝ) ≤ ε * mass (2^k) at h₃
  have hm : 0 ≤ mass (2^k) := by unfold mass; positivity
  refine (mul_le_mul_of_nonneg_right density_floor hm).trans ?_
  dsimp only [Function.comp_apply,ε,sieveDensity] at *
  linarith only [sifted_le (H := 2^k) hδ hd,hlo,hsw,hb,h₁,h₃]

private theorem mass_dyadic {H X : ℕ} (hH : 1 < H) (hle : H ≤ X) (hu : X < 2*H) :
    mass X ≤ 2 * mass H := by
  have h : (1:ℝ) < H := by exact_mod_cast hH
  have hpos := Real.log_pos h
  have hlo := Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr hle)
  unfold mass
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hu.le) (sq_pos_of_pos hpos)
    ((sq_le_sq₀ hpos.le (hpos.le.trans hlo)).mpr hlo)

theorem explicit_count_two (est : Input) (hbnd : BadBound) :
    ∀ᶠ X : ℕ in atTop, (1/350:ℝ) * (X:ℝ) / (Real.log X)^2 ≤
      ((baseTwo X).card:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (dyadic_two est hbnd)
  filter_upwards [eventually_ge_atTop (2^K),eventually_ge_atTop 2] with X hx hx₂
  let k := Nat.log 2 X
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have hle : 2^k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hu : X < 2 * 2^k := by
    simpa only [k,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hH : 1 < 2^k := by
    have hk₁ : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hx₂)
    exact one_lt_pow₀ (by decide) (by omega : k ≠ 0)
  have hs : baseTwo (2^k) ⊆ baseTwo X :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hle)
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mass_dyadic hH hle hu) (by norm_num : (0:ℝ) ≤ 1/350)).trans ?_
  rw [← mul_assoc]
  exact (hK k hk).trans (Nat.cast_le.mpr (card_le_card hs))

end HBFixed
end
end
