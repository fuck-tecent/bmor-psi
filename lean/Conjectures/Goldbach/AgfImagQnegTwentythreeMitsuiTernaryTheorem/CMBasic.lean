import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

abbrev Idx (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

abbrev deg (K : Type) [Field K] [NumberField K] := Fintype.card (Idx K)

abbrev Fr (K : Type) [Field K] [NumberField K] := (𝓞 K) →+ AddCircle (1 : ℝ)

abbrev Arch (K : Type) [Field K] [NumberField K] := InfinitePlace K → ℂ

variable {K : Type} [Field K] [NumberField K]

theorem deg_eq (K : Type) [Field K] [NumberField K] : deg K = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K)]

theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  rw [deg_eq]
  exact Module.finrank_pos

def coord (x : 𝓞 K) (i : Idx K) : ℤ := (RingOfIntegers.basis K).repr x i

def ht (x : 𝓞 K) : ℝ := ‖fun i => (coord x i : ℝ)‖

def nrm (x : 𝓞 K) : ℕ := (Algebra.norm ℤ x).natAbs

def spanI (x : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {x}

def emb (x : 𝓞 K) : Arch K := fun v => v.embedding (x : K)

def wave (t : Fr K) (x : 𝓞 K) : ℂ := (AddCircle.toCircle (t x) : ℂ)

def width (t : Fr K) : ℝ := ‖fun i => t (RingOfIntegers.basis K i)‖

def idealLayer (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_eq n).toFinset).filter (· ≠ 0)

def idealBall (K : Type) [Field K] [NumberField K] (X : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le X).toFinset).filter (· ≠ 0)

def vm (I : Ideal (𝓞 K)) : ℝ :=
  if h : IsPrimePow I then Real.log (Ideal.absNorm (Classical.choose h) : ℝ) else 0

def wt (x : 𝓞 K) : ℝ := vm (spanI x)

theorem mem_idealLayer {I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ idealLayer K n ↔ I ≠ 0 ∧ Ideal.absNorm I = n := by simp [idealLayer, and_comm]

theorem mem_idealBall {I : Ideal (𝓞 K)} {X : ℕ} :
    I ∈ idealBall K X ↔ I ≠ 0 ∧ Ideal.absNorm I ≤ X := by simp [idealBall, and_comm]

theorem absNorm_spanI (x : 𝓞 K) : Ideal.absNorm (spanI x) = nrm x :=
  Ideal.absNorm_span_singleton x

omit [NumberField K] in
theorem spanI_mul (x y : 𝓞 K) : spanI (x * y) = spanI x * spanI y :=
  (Ideal.span_singleton_mul_span_singleton x y).symm

omit [NumberField K] in
theorem spanI_eq_zero {x : 𝓞 K} : spanI x = 0 ↔ x = 0 :=
  Ideal.span_singleton_eq_bot

theorem nrm_eq_zero {x : 𝓞 K} : nrm x = 0 ↔ x = 0 := by
  rw [← absNorm_spanI, Ideal.absNorm_eq_zero_iff]
  exact spanI_eq_zero

omit [NumberField K] in
theorem nrm_mul (x y : 𝓞 K) : nrm (x * y) = nrm x * nrm y := by
  simp [nrm, map_mul, Int.natAbs_mul]

theorem nrm_natCast (K : Type) [Field K] [NumberField K] (n : ℕ) :
    nrm (n : 𝓞 K) = n ^ deg K := by
  rw [nrm, Algebra.norm_natCast, RingOfIntegers.rank, deg_eq, Int.natAbs_pow]
  simp

end CMGold
end
