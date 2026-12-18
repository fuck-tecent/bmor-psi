import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteSeparatedHeight
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem kernel_prime_not_dvd_denominator (m : ℕ) (h x u t : ℤ)
    (hred : h.natAbs.Coprime m) (heq : u * t ^ 2 = (m : ℤ) * x - h)
    {p : ℕ} (hp : p.Prime) (hpu : p ∣ u.natAbs) : ¬p ∣ m := by
  intro hpm
  have hpu' : (p : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpu)
  have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  have hph : (p : ℤ) ∣ h := by
    have hh := dvd_sub (dvd_mul_of_dvd_left hpm' x) (dvd_mul_of_dvd_left hpu' (t ^ 2))
    convert hh using 1
    linear_combination heq
  have hph' : p ∣ h.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hph)
  have hg := Nat.dvd_gcd hph' hpm
  rw [hred] at hg
  exact hp.not_dvd_one hg


theorem quadratic_kernels_coprime (m : ℕ) (h x y u v s t : ℤ)
    (hu0 : u ≠ 0)
    (hred : h.natAbs.Coprime m)
    (hx : u * s ^ 2 = (m : ℤ) * x - h)
    (hy : v * t ^ 2 = (m : ℤ) * y - h)
    (hprime : (x - y).natAbs.Prime)
    (hsmall : u.natAbs < (x - y).natAbs) :
    u.natAbs.Coprime v.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpu hpv
  have hpm := kernel_prime_not_dvd_denominator m h x u s hred hx hp hpu
  have hu : (p : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpu)
  have hv : (p : ℤ) ∣ v := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpv)
  have hdiff : (p : ℤ) ∣ (m : ℤ) * (x - y) := by
    have hh := dvd_sub (dvd_mul_of_dvd_left hu (s ^ 2)) (dvd_mul_of_dvd_left hv (t ^ 2))
    convert hh using 1
    linear_combination -hx + hy
  have hn : p ∣ m * (x - y).natAbs := by
    have habs := Int.natAbs_dvd_natAbs.mpr hdiff
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using habs
  have hpn : p ∣ (x - y).natAbs := (hp.dvd_mul.mp hn).resolve_left hpm
  have heq : p = (x - y).natAbs :=
    (hprime.eq_one_or_self_of_dvd p hpn).resolve_left hp.ne_one
  have hup : 0 < u.natAbs := Int.natAbs_pos.mpr hu0
  exact (not_le_of_gt hsmall) (heq ▸ Nat.le_of_dvd hup hpu)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelUnitResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem kernel_root_coprime (m t : ℕ) (h x u : ℤ)
    (hred : h.natAbs.Coprime m) (heq : u * (t : ℤ) ^ 2 = (m : ℤ) * x - h) :
    t.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpt hpm
  have hpt' : (p : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.mpr hpt
  have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  have hpterm : (p : ℤ) ∣ u * (t : ℤ) ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow hpt' (by omega)) u
  have hph : (p : ℤ) ∣ h := by
    have hd := dvd_sub (dvd_mul_of_dvd_left hpm' x) hpterm
    convert hd using 1
    linear_combination heq
  have hph' : p ∣ h.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hph)
  exact hp.not_dvd_one (hred ▸ Nat.dvd_gcd hph' hpm)

theorem kernel_coefficient_coprime (m : ℕ) (h x u t : ℤ)
    (hred : h.natAbs.Coprime m) (heq : u * t ^ 2 = (m : ℤ) * x - h) :
    u.natAbs.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpu hpm
  exact kernel_prime_not_dvd_denominator m h x u t hred heq hp hpu hpm

theorem intCast_isUnit_of_natAbs_coprime (m : ℕ) (u : ℤ)
    (hc : u.natAbs.Coprime m) : IsUnit (u : ZMod m) := by
  have ha : IsUnit (u.natAbs : ZMod m) := (ZMod.unitOfCoprime u.natAbs hc).isUnit
  have habs : ((u.natAbs : ℤ) : ZMod m) = (u.natAbs : ZMod m) := by simp
  rcases le_total 0 u with hu | hu
  · have heq : (u.natAbs : ℤ) = u := by rw [Int.natCast_natAbs, abs_of_nonneg hu]
    rw [← heq, habs]
    exact ha
  · have heq : (u.natAbs : ℤ) = -u := by rw [Int.natCast_natAbs, abs_of_nonpos hu]
    have heq' : (u.natAbs : ZMod m) = -(u : ZMod m) := by
      rw [← habs, heq, Int.cast_neg]
    rw [heq'] at ha
    simpa using ha.neg

theorem kernel_square_residues (S : Finset ℤ) (root : ℤ → ℕ)
    (m : ℕ) (h u : ℤ) (hred : h.natAbs.Coprime m) (hS : S.Nonempty)
    (hroot : ∀ x ∈ S, u * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) :
    ∃ a : (ZMod m)ˣ, ∀ x ∈ S,
      (root x).Coprime m ∧ (root x : ZMod m) ^ 2 = (a : ZMod m) := by
  obtain ⟨x0, hx0⟩ := hS
  have ht0 := kernel_root_coprime m (root x0) h x0 u hred (hroot x0 hx0)
  let a := (ZMod.unitOfCoprime (root x0) ht0) ^ 2
  refine ⟨a, fun x hx => ⟨kernel_root_coprime m (root x) h x u hred (hroot x hx), ?_⟩⟩
  have hu := intCast_isUnit_of_natAbs_coprime m u
    (kernel_coefficient_coprime m h x0 u (root x0) hred (hroot x0 hx0))
  have h1 := congrArg (fun z : ℤ => (z : ZMod m)) (hroot x hx)
  have h0 := congrArg (fun z : ℤ => (z : ZMod m)) (hroot x0 hx0)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub,
    ZMod.natCast_self, zero_mul, zero_sub] at h1 h0
  have heq : (root x : ZMod m) ^ 2 = (root x0 : ZMod m) ^ 2 :=
    hu.mul_left_cancel (h1.trans h0.symm)
  simpa [a] using heq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/RootPopulationGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem square_sub_le_abs_square_difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  by_cases hab : b ≤ a
  · have hs : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    rw [abs_of_nonneg hs]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hab)]
  · have hab' : a ≤ b := le_of_not_ge hab
    have hs : a ^ 2 - b ^ 2 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hs]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hab')]


theorem kernel_root_diameter (u m h x y a b X : ℝ)
    (hu : u ≠ 0) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : u * a ^ 2 = m * x - h) (hy : u * b ^ 2 = m * y - h)
    (hxy : |x - y| ≤ X) :
    |a - b| ≤ Real.sqrt (m * X / |u|) := by
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hdiff : u * (a ^ 2 - b ^ 2) = m * (x - y) := by nlinarith
  have habs := congrArg abs hdiff
  simp only [abs_mul, abs_of_nonneg hm] at habs
  have hp := square_sub_le_abs_square_difference a b ha hb
  have hsq : (a - b) ^ 2 ≤ m * X / |u| := by
    apply (le_div_iff₀ hu0).mpr
    have hmul := mul_le_mul_of_nonneg_left hp hu0.le
    have hsize := mul_le_mul_of_nonneg_left hxy hm
    nlinarith
  have hnonneg : 0 ≤ m * X / |u| := (sq_nonneg (a - b)).trans hsq
  have hroot := Real.sq_sqrt hnonneg
  have hroot0 := Real.sqrt_nonneg (m * X / |u|)
  nlinarith [sq_abs (a - b), abs_nonneg (a - b)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPairCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadraticPair_eq_of_two_points {K : Type*} [Field K]
    (b₁ b₂ b₃ b₄ a a' : K) (haa : a ≠ a')
    (ha : (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))
    (ha' : (a' - b₁) * (a' - b₂) = (a' - b₃) * (a' - b₄)) :
    (b₁ = b₃ ∧ b₂ = b₄) ∨ (b₁ = b₄ ∧ b₂ = b₃) := by
  have hlin : (a - a') * (b₁ + b₂ - b₃ - b₄) = 0 := by
    linear_combination -ha + ha'
  have hsum : b₁ + b₂ = b₃ + b₄ := by
    have hzero := (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr haa)
    linear_combination hzero
  have hprod : b₁ * b₂ = b₃ * b₄ := by
    linear_combination ha + a * hsum
  have hroot : (b₁ - b₃) * (b₁ - b₄) = 0 := by
    linear_combination b₁ * hsum - hprod
  rcases mul_eq_zero.mp hroot with h | h
  · left
    have h₁₃ : b₁ = b₃ := sub_eq_zero.mp h
    refine ⟨h₁₃, ?_⟩
    linear_combination hsum - h₁₃
  · right
    have h₁₄ : b₁ = b₄ := sub_eq_zero.mp h
    refine ⟨h₁₄, ?_⟩
    linear_combination hsum - h₁₄

theorem quadraticPair_collision_card_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (b₁ b₂ b₃ b₄ : K)
    (hdiag : ¬ ((b₁ = b₃ ∧ b₂ = b₄) ∨ (b₁ = b₄ ∧ b₂ = b₃))) :
    (Finset.univ.filter (fun a : K =>
      (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha a' ha'
  by_contra hne
  exact hdiag (quadraticPair_eq_of_two_points b₁ b₂ b₃ b₄ a a' hne
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2)

theorem quadraticPair_collision_count_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (b₁ b₂ b₃ b₄ : K) :
    ((Finset.univ.filter (fun a : K =>
      (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))).card : ℝ) ≤
      1 + (Fintype.card K : ℝ) *
        ((if b₁ = b₃ ∧ b₂ = b₄ then 1 else 0) +
          (if b₁ = b₄ ∧ b₂ = b₃ then 1 else 0)) := by
  have hcard : ((Finset.univ.filter (fun a : K =>
      (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))).card : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset
      (fun a : K => (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄)) Finset.univ)
  have hp : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  by_cases h₁ : b₁ = b₃ ∧ b₂ = b₄
  · by_cases h₂ : b₁ = b₄ ∧ b₂ = b₃
    · rw [ite_eq_left h₁, ite_eq_left h₂]
      linarith
    · rw [ite_eq_left h₁, ite_eq_right h₂]
      linarith
  · by_cases h₂ : b₁ = b₄ ∧ b₂ = b₃
    · rw [ite_eq_right h₁, ite_eq_left h₂]
      linarith
    · rw [ite_eq_right h₁, ite_eq_right h₂]
      simp only [add_zero, mul_zero]
      exact_mod_cast quadraticPair_collision_card_le_one b₁ b₂ b₃ b₄
        (not_or.mpr ⟨h₁, h₂⟩)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPairIdentification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem cross_coprime_factor_unique {a b c d : ℕ} (ha : 0 < a)
    (had : a.Coprime d) (hcb : c.Coprime b) (hprod : a * b = c * d) :
    a = c ∧ b = d := by
  have hac : a ∣ c := had.dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right a b)
  have hca : c ∣ a := hcb.dvd_of_dvd_mul_right (hprod.symm ▸ dvd_mul_right c d)
  have hacEq := Nat.dvd_antisymm hac hca
  refine ⟨hacEq, ?_⟩
  rw [← hacEq] at hprod
  exact Nat.eq_of_mul_eq_mul_left ha hprod

theorem signed_kernel_product_magnitudes {u v u' v' : ℤ} (hu : u ≠ 0)
    (huv' : u.natAbs.Coprime v'.natAbs) (hu'v : u'.natAbs.Coprime v.natAbs)
    (hprod : u * v = u' * v') : u.natAbs = u'.natAbs ∧ v.natAbs = v'.natAbs := by
  apply cross_coprime_factor_unique (Int.natAbs_pos.mpr hu) huv' hu'v
  simpa only [Int.natAbs_mul] using congrArg Int.natAbs hprod


theorem kernel_product_fiber_card_le_two (A B : Finset ℤ) (d : ℤ)
    (hA : ∀ u ∈ A, u ≠ 0)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, u.natAbs.Coprime v.natAbs) :
    Fintype.card {z : A × B // (z.1 : ℤ) * (z.2 : ℤ) = d} ≤ 2 := by
  let F := {z : A × B // (z.1 : ℤ) * (z.2 : ℤ) = d}
  let sign : F → Bool := fun z => decide (0 ≤ (z.1.1 : ℤ))
  have hinj : Function.Injective sign := by
    intro z w hsign
    have hu := hA z.1.1 z.1.1.property
    have hprod : (z.1.1 : ℤ) * (z.1.2 : ℤ) = (w.1.1 : ℤ) * (w.1.2 : ℤ) :=
      z.2.trans w.2.symm
    have habs := (signed_kernel_product_magnitudes hu
      (hAB z.1.1 z.1.1.property w.1.2 w.1.2.property)
      (hAB w.1.1 w.1.1.property z.1.2 z.1.2.property) hprod).1
    have heq : (z.1.1 : ℤ) = (w.1.1 : ℤ) := by
      by_cases hz : 0 ≤ (z.1.1 : ℤ) <;> by_cases hw : 0 ≤ (w.1.1 : ℤ)
      · exact (Int.natAbs_inj_of_nonneg_of_nonneg hz hw).mp habs
      · simp [sign, hz, hw] at hsign
      · simp [sign, hz, hw] at hsign
      · exact (Int.natAbs_inj_of_nonpos_of_nonpos (le_of_not_ge hz) (le_of_not_ge hw)).mp habs
    have heq' : (z.1.2 : ℤ) = (w.1.2 : ℤ) := by
      rw [← heq] at hprod
      exact mul_left_cancel₀ hu hprod
    apply Subtype.ext
    exact Prod.ext (Subtype.ext heq) (Subtype.ext heq')
  exact (Fintype.card_le_of_injective sign hinj).trans_eq Fintype.card_bool

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticComparisonEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_comparison_prefactor {M N B P : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) :
    let S := M / N * Real.sqrt P * min 1 (N / (Real.sqrt M * Real.sqrt B * P))
    0 ≤ S ∧ S ≤ M / N * Real.sqrt P ∧ S ≤ Real.sqrt M / (Real.sqrt B * Real.sqrt P) := by
  dsimp only
  have hbase : 0 ≤ M / N * Real.sqrt P := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (min_le_left 1 (N / (Real.sqrt M * Real.sqrt B * P))) hbase
  · apply (mul_le_mul_of_nonneg_left
      (min_le_right 1 (N / (Real.sqrt M * Real.sqrt B * P))) hbase).trans
    apply le_of_eq
    have hm := Real.sq_sqrt hM.le
    have hp := Real.sq_sqrt hP.le
    have hsm : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hM)
    have hsb : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
    have hsp : Real.sqrt P ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hP)
    field_simp
    nlinarith

theorem quadratic_comparison_envelope {M N B P Y : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hP : 1 ≤ P) (hY : 0 ≤ Y) :
    (M / N * Real.sqrt P * min 1 (N / (Real.sqrt M * Real.sqrt B * P))) *
      (Y + Real.sqrt (Y * N) + N / Real.sqrt P) ≤
        2 * (M + Real.sqrt M / Real.sqrt B * Y) := by
  have hP₀ : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let S := M / N * Real.sqrt P * min 1 (N / (Real.sqrt M * Real.sqrt B * P))
  let A := Real.sqrt M / Real.sqrt B * Y
  obtain ⟨hS, hS₁, hS₂⟩ := quadratic_comparison_prefactor hM hN hB hP₀
  change 0 ≤ S at hS
  change S ≤ M / N * Real.sqrt P at hS₁
  change S ≤ Real.sqrt M / (Real.sqrt B * Real.sqrt P) at hS₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsp : Real.sqrt P ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hP₀)
  have hsb : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  have hsp₁ : 1 ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hP₀.le).2 (by simpa using hP)
  have hfirst : S * Y ≤ A := by
    apply (mul_le_mul_of_nonneg_right hS₂ hY).trans
    dsimp only [A]
    apply mul_le_mul_of_nonneg_right _ hY
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg M) (Real.sqrt_pos.2 hB)
      (by nlinarith [Real.sqrt_nonneg B])
  have hthird : S * (N / Real.sqrt P) ≤ M := by
    apply (mul_le_mul_of_nonneg_right hS₁ (by positivity)).trans
    apply le_of_eq
    field_simp
  have hSsq : S ^ 2 ≤ (M / N * Real.sqrt P) *
      (Real.sqrt M / (Real.sqrt B * Real.sqrt P)) := by
    simpa only [pow_two] using mul_le_mul hS₁ hS₂ hS (by positivity)
  have hcrosssq : (S * Real.sqrt (Y * N)) ^ 2 ≤ M * A := by
    calc
      _ = S ^ 2 * (Y * N) := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hY hN.le)]
      _ ≤ ((M / N * Real.sqrt P) *
          (Real.sqrt M / (Real.sqrt B * Real.sqrt P))) * (Y * N) :=
        mul_le_mul_of_nonneg_right hSsq (mul_nonneg hY hN.le)
      _ = M * A := by dsimp [A]; field_simp
  have hcross : S * Real.sqrt (Y * N) ≤ (M + A) / 2 := by
    have hc : 0 ≤ S * Real.sqrt (Y * N) := mul_nonneg hS (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (M - A)]
  change S * (Y + Real.sqrt (Y * N) + N / Real.sqrt P) ≤ 2 * (M + A)
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_small_kernel_envelope {M N B P Y D : ℝ}
    (hM : 0 < M) (hN : 0 ≤ N) (hB : 0 < B) (hP : 1 ≤ P) (hY : 0 ≤ Y)
    (hD : 0 ≤ D) (hcut : Real.sqrt M / (Real.sqrt B * P) ≤ D) :
    (Real.sqrt M / (Real.sqrt B * Real.sqrt P)) *
      (Y + Real.sqrt (Y * N) + N / Real.sqrt P) ≤
        2 * (Real.sqrt M / Real.sqrt B * Y + D * N) := by
  have hP₀ : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let R := Real.sqrt M / (Real.sqrt B * Real.sqrt P)
  let A := Real.sqrt M / Real.sqrt B * Y
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsp : Real.sqrt P ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hP₀)
  have hsb : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  have hsp₁ : 1 ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hP₀.le).2 (by simpa using hP)
  have hfirst : R * Y ≤ A := by
    dsimp [R, A]
    apply mul_le_mul_of_nonneg_right _ hY
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg M) (Real.sqrt_pos.2 hB)
      (by nlinarith [Real.sqrt_nonneg B])
  have hthird : R * (N / Real.sqrt P) ≤ D * N := by
    calc
      _ = (Real.sqrt M / (Real.sqrt B * P)) * N := by
        dsimp [R]
        rw [div_mul_div_comm]
        have hs : Real.sqrt B * Real.sqrt P * Real.sqrt P = Real.sqrt B * P := by
          rw [mul_assoc, ← pow_two, Real.sq_sqrt hP₀.le]
        rw [hs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcut hN
  have hcrosssq : (R * Real.sqrt (Y * N)) ^ 2 ≤ A * (D * N) := by
    calc
      _ = A * ((Real.sqrt M / (Real.sqrt B * P)) * N) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hY hN)]
        dsimp [R, A]
        field_simp
        nlinarith only [congrArg (fun z : ℝ => z * Y * N) (Real.sq_sqrt hP₀.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut hN) hA
  have hcross : R * Real.sqrt (Y * N) ≤ (A + D * N) / 2 := by
    have hc : 0 ≤ R * Real.sqrt (Y * N) := mul_nonneg hR (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (A - D * N), mul_nonneg hD hN]
  change R * (Y + Real.sqrt (Y * N) + N / Real.sqrt P) ≤ 2 * (A + D * N)
  nlinarith

theorem quadratic_comparison_power_envelope {M N B P : ℝ} (ξ : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hP : 1 ≤ P) :
    (M / N * Real.sqrt P * min 1 (N / (Real.sqrt M * Real.sqrt B * P))) *
      (B ^ ξ + Real.sqrt (B ^ ξ * N) + N / Real.sqrt P) ≤
        2 * (M + Real.sqrt M * B ^ (ξ - 1 / 2)) := by
  have h := quadratic_comparison_envelope hM hN hB hP (Real.rpow_nonneg hB.le ξ)
  rw [Real.rpow_sub hB, ← Real.sqrt_eq_rpow]
  convert h using 1
  ring

theorem quadratic_small_kernel_power_envelope {M N B P D : ℝ} (ξ : ℝ)
    (hM : 0 < M) (hN : 0 ≤ N) (hB : 0 < B) (hP : 1 ≤ P)
    (hD : 0 ≤ D) (hcut : Real.sqrt M / (Real.sqrt B * P) ≤ D) :
    (Real.sqrt M / (Real.sqrt B * Real.sqrt P)) *
      (B ^ ξ + Real.sqrt (B ^ ξ * N) + N / Real.sqrt P) ≤
        2 * (Real.sqrt M * B ^ (ξ - 1 / 2) + D * N) := by
  have h := quadratic_small_kernel_envelope hM hN hB hP (Real.rpow_nonneg hB.le ξ) hD hcut
  rw [Real.rpow_sub hB, ← Real.sqrt_eq_rpow]
  convert h using 1
  ring

end Ostmann

end OAI

end
