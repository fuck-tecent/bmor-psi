import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Image
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelEnvelope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RootResidueSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem kernel_roots_separated_mod_prime {p : ℕ} [Fact p.Prime]
    (m : ℕ) (h x y u v s t : ℤ) (c : ZMod p)
    (hpm : ¬p ∣ m)
    (hx : u * s ^ 2 = (m : ℤ) * x - h)
    (hy : v * t ^ 2 = (m : ℤ) * y - h)
    (hc : (u : ZMod p) * c ^ 2 = (v : ZMod p))
    (hprime : (x - y).natAbs.Prime) (hsmall : p < (x - y).natAbs) :
    (s : ZMod p) ≠ c * (t : ZMod p) := by
  intro hs
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro hm
    exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hm)
  have hx' : (u : ZMod p) * (s : ZMod p) ^ 2 =
      (m : ZMod p) * (x : ZMod p) - (h : ZMod p) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hx
  have hy' : (v : ZMod p) * (t : ZMod p) ^ 2 =
      (m : ZMod p) * (y : ZMod p) - (h : ZMod p) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hy
  have heq : (u : ZMod p) * (s : ZMod p) ^ 2 =
      (v : ZMod p) * (t : ZMod p) ^ 2 := by
    rw [hs, mul_pow, ← mul_assoc, hc]
  have hxy : (m : ZMod p) * ((x : ZMod p) - (y : ZMod p)) = 0 := by
    linear_combination -hx' + hy' + heq
  have hd0 : ((x - y : ℤ) : ZMod p) = 0 := by
    simpa only [Int.cast_sub] using (mul_eq_zero.mp hxy).resolve_left hm0
  have hd : (p : ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd0
  have hdn : p ∣ (x - y).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have heq' : p = (x - y).natAbs :=
    (hprime.eq_one_or_self_of_dvd p hdn).resolve_left (Fact.out : p.Prime).ne_one
  omega

theorem kernel_root_images_disjoint {p : ℕ} [Fact p.Prime]
    (S T : Finset ℤ) (rootS rootT : ℤ → ℤ) (m : ℕ) (h u v : ℤ) (c : ZMod p)
    (hpm : ¬p ∣ m)
    (hS : ∀ x ∈ S, u * rootS x ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * rootT y ^ 2 = (m : ℤ) * y - h)
    (hc : (u : ZMod p) * c ^ 2 = (v : ZMod p))
    (hprime : ∀ x ∈ S, ∀ y ∈ T, (x - y).natAbs.Prime)
    (hsmall : ∀ x ∈ S, ∀ y ∈ T, p < (x - y).natAbs) :
    Disjoint (S.image (fun x => (rootS x : ZMod p)))
      (T.image (fun y => c * (rootT y : ZMod p))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzS
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hzT
  exact kernel_roots_separated_mod_prime m h x y u v (rootS x) (rootT y) c hpm
    (hS x hx) (hT y hy) hc (hprime x hx y hy) (hsmall x hx y hy) hxy.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RealQuadraticPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def realAdditivePhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

@[simp] theorem realAdditivePhase_zero : realAdditivePhase 0 = 1 := by
  simp [realAdditivePhase]

@[simp] theorem norm_realAdditivePhase (x : ℝ) : ‖realAdditivePhase x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem realAdditivePhase_add (x y : ℝ) :
    realAdditivePhase (x + y) = realAdditivePhase x * realAdditivePhase y := by
  unfold realAdditivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem realAdditivePhase_nat_mul (n : ℕ) (x : ℝ) :
    realAdditivePhase ((n : ℝ) * x) = realAdditivePhase x ^ n := by
  unfold realAdditivePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem conj_realAdditivePhase (x : ℝ) :
    conj (realAdditivePhase x) = realAdditivePhase (-x) := by
  unfold realAdditivePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem realAdditivePhase_sub (x y : ℝ) :
    realAdditivePhase (x - y) = realAdditivePhase x * conj (realAdditivePhase y) := by
  rw [sub_eq_add_neg, realAdditivePhase_add, conj_realAdditivePhase]

noncomputable def realQuadraticPhase (α β : ℝ) (j : ℕ) : ℂ :=
  realAdditivePhase (α * (j : ℝ) ^ 2 + β * j)

theorem realQuadraticPhase_correlation (α β : ℝ) (h j : ℕ) :
    realQuadraticPhase α β (j + h) * conj (realQuadraticPhase α β j) =
      realAdditivePhase (α * (h : ℝ) ^ 2 + β * h) *
        realAdditivePhase (2 * α * h) ^ j := by
  unfold realQuadraticPhase
  rw [← realAdditivePhase_sub, ← realAdditivePhase_nat_mul, ← realAdditivePhase_add]
  congr 1
  push_cast
  ring

theorem norm_quadratic_correlation_sum (α β : ℝ) (h N : ℕ) :
    ‖∑ j ∈ Finset.range N,
      realQuadraticPhase α β (j + h) * conj (realQuadraticPhase α β j)‖ =
      ‖∑ j ∈ Finset.range N, realAdditivePhase (2 * α * h) ^ j‖ := by
  simp_rw [realQuadraticPhase_correlation, ← Finset.mul_sum, Complex.norm_mul,
    norm_realAdditivePhase, one_mul]

theorem norm_geometric_sum_le (z : ℂ) (N : ℕ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ min (N : ℝ) (2 / ‖z - 1‖) := by
  apply le_min
  · calc
      _ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
      _ = N := by norm_num [hz]
  · have heq := geom_sum_mul z N
    have hnorm : ‖∑ j ∈ Finset.range N, z ^ j‖ * ‖z - 1‖ = ‖z ^ N - 1‖ := by
      rw [← Complex.norm_mul, heq]
    have hb : ‖z ^ N - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [hz]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))).mpr (hnorm.trans_le hb)

end Ostmann

end OAI

end
