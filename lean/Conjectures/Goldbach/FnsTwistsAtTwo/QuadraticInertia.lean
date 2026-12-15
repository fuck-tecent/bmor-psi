import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertia
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The quadratic algebra gives both conjugation and two-term representatives for the extension. -/
private theorem quadratic_conjugation_and_coordinates {w : K} {D : F}
    (hw : w ^ 2 = algebraMap F K D) (hgen : IntermediateField.adjoin F ({w} : Set K) = ⊤)
    (hbase : ∀ a : F, algebraMap F K a ≠ w) :
    (∃ g : K ≃ₐ[F] K, g w = -w) ∧
      ∀ x : K, ∃ a b : F, x = algebraMap F K a + algebraMap F K b * w := by
  have hD : ∀ a : F, a ^ 2 ≠ D + 0 * a := by
    intro a ha
    have ha' : a ^ 2 = D := by simpa only [zero_mul, add_zero] using ha
    have hs : (algebraMap F K a) ^ 2 = w ^ 2 := by rw [← map_pow, ha', hw]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact hbase a he
    · exact hbase (-a) (by rw [map_neg, he, neg_neg])
  have : Fact (∀ a : F, a ^ 2 ≠ D + 0 * a) := ⟨hD⟩
  let R := QuadraticAlgebra F D 0
  let ω : R := QuadraticAlgebra.omega
  have hwrel : w * w = D • (1 : K) + (0 : F) • w := by
    rw [← pow_two, hw, zero_smul, add_zero, Algebra.smul_def, mul_one]
  let f : R →ₐ[F] K := QuadraticAlgebra.lift ⟨w, hwrel⟩
  have hf (z : R) : f z = algebraMap F K z.re + algebraMap F K z.im * w := by
    change z.re • (1 : K) + z.im • w = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  have hfω : f ω = w := by rw [hf]; simp [ω]
  have hwInt : IsIntegral F w := by
    refine ⟨X ^ 2 - C D, monic_X_pow_sub_C D two_ne_zero, ?_⟩
    simp [hw]
  have htop : Algebra.adjoin F ({w} : Set K) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hwInt.isAlgebraic).mp hgen
  have hcover : Algebra.adjoin F ({w} : Set K) ≤ f.range := by
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨ω, hfω⟩
  have hsurj : Function.Surjective f := by
    intro x
    apply hcover
    rw [htop]
    trivial
  let e : R ≃ₐ[F] K := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  let g : K ≃ₐ[F] K := (e.symm.trans QuadraticAlgebra.starAlgEquiv).trans e
  have heω : e ω = w := hfω
  have hstar : star ω = -ω := by
    change (⟨0 + 0 * 1, -1⟩ : QuadraticAlgebra F D 0) = ⟨-0, -1⟩
    simp
  have hgw : g w = -w := by
    change e (star (e.symm w)) = -w
    rw [← heω, e.symm_apply_apply, hstar, map_neg]
  refine ⟨⟨g, hgw⟩, fun x => ?_⟩
  obtain ⟨z, hz⟩ := hsurj x
  exact ⟨z.re, z.im, hz.symm.trans (hf z)⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem odd_square_value_not_zpow {ρ s : Γ₀} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {n : ℤ} (hn : Odd n) (hs : s ^ 2 = ρ ^ n) (j : ℤ) : s ≠ ρ ^ j := by
  intro hj
  rw [hj] at hs
  have hp : ρ ^ (j * 2) = ρ ^ n := by
    rw [zpow_mul]
    change (ρ ^ j) ^ ((2 : ℕ) : ℤ) = ρ ^ n
    simpa only [zpow_natCast] using hs
  have he := (zpow_right_strictAnti₀ hρ₀ hρ₁).injective hp
  obtain ⟨i, hi⟩ := hn
  omega

/-- An odd square defect, measured in the value group of the base, gives a quadratic
conjugation in the inertia group at the place over two. -/
theorem exists_quadratic_inertia_of_odd_defect [NumberField K] (v : Valuation K Γ₀)
    (h2 : v (2 : K) < 1) {ρ : Γ₀} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hvalues : ∀ a : F, a ≠ 0 → ∃ j : ℤ, v (algebraMap F K a) = ρ ^ j)
    {w : K} {D a₀ : F} (hw : w ^ 2 = algebraMap F K D)
    (hgen : IntermediateField.adjoin F ({w} : Set K) = ⊤)
    {n : ℤ} (hn : Odd n) (hs : v (w - algebraMap F K a₀) ^ 2 = ρ ^ n)
    (hsmall : v (2 * algebraMap F K a₀) < v (w - algebraMap F K a₀)) :
    ∃ g : K ≃ₐ[F] K, g ∈ (valuationPrime v).inertia (K ≃ₐ[F] K) ∧ g w = -w ∧ g ≠ 1 := by
  let i := algebraMap F K
  let u := w - i a₀
  have hu_pos : 0 < v u := zero_le.trans_lt hsmall
  have hu₀ : u ≠ 0 := (map_ne_zero v).mp hu_pos.ne'
  have hu_not_power (j : ℤ) : v u ≠ ρ ^ j := odd_square_value_not_zpow hρ₀ hρ₁ hn hs j
  have hbase (a : F) : i a ≠ w := by
    intro ha
    have he : i (a - a₀) = u := by simp only [i, u, map_sub, ha]
    have ha₀ : a - a₀ ≠ 0 := by
      intro hz
      apply hu₀
      rw [hz, map_zero] at he
      exact he.symm
    obtain ⟨j, hj⟩ := hvalues (a - a₀) ha₀
    exact hu_not_power j (he ▸ hj)
  have hw₀ : w ≠ 0 := by
    intro hz
    exact hbase 0 (by rw [map_zero, hz])
  obtain ⟨⟨g, hgw⟩, hreps⟩ := quadratic_conjugation_and_coordinates hw hgen hbase
  have hgne : g ≠ 1 := by
    intro hg
    have he : w = -w := by simpa only [hg, AlgEquiv.one_apply] using hgw
    have hwz : (2 : K) * w = 0 := by linear_combination he
    exact hw₀ ((mul_eq_zero.mp hwz).resolve_left two_ne_zero)
  have h2u : v (2 * u) < v u := by
    rw [map_mul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right h2 hu_pos
  have h2w : v (2 * w) < v u := by
    rw [show 2 * w = 2 * u + 2 * i a₀ by dsimp [u]; ring]
    exact v.map_add_lt h2u hsmall
  have hgu : g u = -w - i a₀ := by
    dsimp only [u]
    rw [map_sub, hgw, g.commutes]
  refine ⟨g, (mem_valuationPrime_inertia_iff v h2 g).mpr ?_, hgw, hgne⟩
  intro x hx
  obtain ⟨a, b, hab⟩ := hreps x
  let a' := a + b * a₀
  have hrep : x = i a' + i b * u := by
    rw [hab]
    dsimp only [a', u]
    rw [map_add, map_mul]
    ring
  have hdiff : g x - x = i b * -(2 * w) := by
    rw [hrep, map_add, map_mul, g.commutes a', g.commutes b, hgu]
    dsimp only [u]
    ring
  by_cases hb : b = 0
  · rw [hdiff, hb, map_zero, zero_mul, map_zero]
    exact zero_lt_one
  have hterm : v (i b * u) ≤ 1 := by
    by_cases ha : a' = 0
    · rw [hrep, ha, map_zero, zero_add] at hx
      exact hx
    have hne : v (i a') ≠ v (i b * u) := by
      intro he
      obtain ⟨j, hj⟩ := hvalues a' ha
      obtain ⟨k, hk⟩ := hvalues b hb
      apply hu_not_power (j - k)
      rw [zpow_sub₀ hρ₀.ne']
      apply (eq_div_iff (zpow_ne_zero k hρ₀.ne')).mpr
      rw [← hj, ← hk, mul_comm, ← map_mul]
      exact he.symm
    rw [hrep] at hx
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rwa [v.map_add_eq_of_lt_right hlt] at hx
    · rw [v.map_add_eq_of_lt_left hlt] at hx
      exact hlt.le.trans hx
  have hb_pos : 0 < v (i b) := zero_lt_iff.mpr ((map_ne_zero v).mpr ((map_ne_zero i).mpr hb))
  rw [hdiff, map_mul, v.map_neg]
  exact (mul_lt_mul_of_pos_left h2w hb_pos).trans_le (by rw [← map_mul]; exact hterm)

/-- If the polynomial defect dominates the square of the doubled base point,
the two linear factors of the defect have equal valuation. -/
theorem quadratic_square_value_of_large_defect (v : Valuation K Γ₀) {w a₀ : K}
    (h : v (2 * a₀) ^ 2 < v (w ^ 2 - a₀ ^ 2)) :
    v (2 * a₀) < v (w - a₀) ∧ v (w - a₀) ^ 2 = v (w ^ 2 - a₀ ^ 2) := by
  have hsum : w + a₀ = (w - a₀) + 2 * a₀ := by ring
  have hmul : v (w - a₀) * v (w + a₀) = v (w ^ 2 - a₀ ^ 2) := by
    rw [← map_mul, show (w - a₀) * (w + a₀) = w ^ 2 - a₀ ^ 2 by ring]
  have hlarge : v (2 * a₀) < v (w - a₀) := by
    by_contra! hle
    have hplus : v (w + a₀) ≤ v (2 * a₀) := by
      rw [hsum]
      exact v.map_add_le hle le_rfl
    apply h.not_ge
    rw [← hmul, pow_two]
    exact mul_le_mul hle hplus zero_le zero_le
  have hplus : v (w + a₀) = v (w - a₀) := by
    rw [hsum, v.map_add_eq_of_lt_left hlarge]
  exact ⟨hlarge, by simpa only [hplus, pow_two] using hmul⟩

/-- The value of a nonzero rational is an integral power of the value of two. -/
theorem rat_valuation_exists_zpow [CharZero K] (v : Valuation K Γ₀)
    (h2 : v (2 : K) < 1) {q : ℚ} (hq : q ≠ 0) :
    ∃ j : ℤ, v (algebraMap ℚ K q) = v (2 : K) ^ j := by
  have hNat (m : ℕ) (hm : m ≠ 0) : ∃ j : ℤ, v (m : K) = v (2 : K) ^ j := by
    obtain ⟨n, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
    have hbval : v ((b : ℤ) : K) = 1 := by
      refine le_antisymm (intCast_valuation_le_one v _) (le_of_not_gt ?_)
      intro hlt
      have hd := (intCast_valuation_lt_one_iff v h2 (b : ℤ)).mp hlt
      exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (by exact_mod_cast hd))
    refine ⟨n, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, zpow_natCast,
      ← Int.cast_natCast, hbval, mul_one]
  have hnum : v (q.num : K) = v (q.num.natAbs : K) := by
    obtain ⟨n, h | h⟩ := q.num.eq_nat_or_neg
    · rw [h, Int.natAbs_natCast, Int.cast_natCast]
    · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, v.map_neg, Int.cast_natCast]
  obtain ⟨j, hj⟩ := hNat q.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
  obtain ⟨k, hk⟩ := hNat q.den q.den_ne_zero
  refine ⟨j - k, ?_⟩
  change v (q : K) = _
  rw [Rat.cast_def, v.map_div, hnum, hj, hk, zpow_sub₀ ((map_ne_zero v).mpr two_ne_zero)]

end Conjectures.Goldbach.FnsTwistsAtTwoAux
