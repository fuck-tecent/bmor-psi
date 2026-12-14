import Mathlib
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
/-
Adapted from OpenAI/math, Apache-2.0 (see LICENSE)
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
The following specialization argument uses MixedTate/Four and FourSpec.
It is recast over the published B12 statement and version 4.36.
-/
namespace DeskOli1030

noncomputable section

def FourExponentials : Prop :=
  (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))) ∧
  (∀ x y : Fin 2 → ℂ, LinearIndependent (algebraicClosure ℚ ℂ) x → LinearIndependent (algebraicClosure ℚ ℂ) y →
    ∃ i j, x i * y j ∉ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 {z | Complex.exp z ∈ (algebraicClosure ℚ ℂ)}))

variable {K : Type} [Field K] [Algebra K ℂ] {ι : Type}
variable {v : ι → ℂ} (h : AlgebraicIndependent K v)

open MvPolynomial

variable {a b c d : ℂ}
variable (ha : a ∈ Submodule.span K (insert 1 (Set.range v)))
    (hb : b ∈ Submodule.span K (insert 1 (Set.range v)))
    (hc : c ∈ Submodule.span K (insert 1 (Set.range v)))
    (hd : d ∈ Submodule.span K (insert 1 (Set.range v)))
    (eqn : a*d = b*c)

include h ha hb hc hd eqn in
private theorem specialize (f : ℂ →ₗ[K] ℂ) :
    f a * f d = f b * f c := by
  have aux (g : ℂ →ₗ[K] ℂ) (hg : g 1 ≠ 0) : g a * g d = g b * g c := by
    let w i := g (v i) / g 1
    have lift {x} (hx : x ∈ Submodule.span K (insert 1 (Set.range v))) :
        ∃ P : MvPolynomial ι K, aeval v P = x ∧ aeval w P * g 1 = g x := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨i,rfl⟩
        · exact ⟨1, by simp⟩
        · exact ⟨X i, aeval_X _ _, by rw [aeval_X]; exact div_mul_cancel₀ _ hg⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨P,hP,kP⟩ := hx
        obtain ⟨Q,hQ,kQ⟩ := hy
        exact ⟨P+Q, by rw [map_add, hP, hQ], by rw [map_add, add_mul, kP, kQ, map_add]⟩
      | smul r x _ hx =>
        obtain ⟨P,hP,kP⟩ := hx
        exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, smul_mul_assoc, kP, map_smul]⟩
    obtain ⟨A,hA,kA⟩ := lift ha
    obtain ⟨B,hB,kB⟩ := lift hb
    obtain ⟨C,hC,kC⟩ := lift hc
    obtain ⟨D,hD,kD⟩ := lift hd
    have e : A*D = B*C := h (by rw [map_mul, map_mul, hA, hB, hC, hD]; exact eqn)
    rw [← kA, ← kB, ← kC, ← kD, mul_mul_mul_comm, ← map_mul, e, map_mul]
    ring
  by_cases hz : f 1 = 0
  · have h1 := aux (f + LinearMap.id) (by simp [hz])
    have h2 := aux (f - LinearMap.id) (by simp [hz])
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1 h2
    linear_combination (h1 + h2) / 2 - eqn
  exact aux f hz

include h in
private theorem rectangle (x y : Fin 2 → ℂ) (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) :
    ∃ i j, x i * y j ∉ Submodule.span K (insert 1 (Set.range v)) := by
  by_contra! hall
  let z i j := x i * y j
  let S := Submodule.span K {z 1 1}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  have e := specialize h (hall 1 1) (hall 0 1) (hall 1 0) (hall 0 0) (by ring) f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm, mul_eq_zero,
    hf, hf] at e
  simp only [S, z, Submodule.mem_span_singleton] at e
  rcases e with ⟨q,hq⟩ | ⟨q,hq⟩
  · exact (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1)
      ((smul_mul_assoc q _ _).trans hq))
  · exact (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1)
      ((mul_smul_comm q _ _).trans hq))

theorem stepGold : (by
  classical
  exact
    ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ (algebraicClosure ℚ ℂ)) →
          LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) → FourExponentials := by
  intro logs
  let L := {z | Complex.exp z ∈ (algebraicClosure ℚ ℂ)}
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℚ L
  have ai := logs _ _ (fun i => hb i.2) hi
  constructor
  · intro x y hx hy
    obtain ⟨i,j,h⟩ := rectangle (ai.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective) x y hx hy
    rw [Subtype.range_coe_subtype] at h
    refine ⟨i,j,fun e => h ?_⟩
    apply Submodule.span_mono (Set.subset_insert _ b)
    rw [hs]
    exact Submodule.subset_span (show x i * y j ∈ L from mem_algebraicClosure_iff.mpr e)
  · intro x y hx hy
    obtain ⟨i,j,h⟩ := rectangle ai x y hx hy
    rw [Subtype.range_coe_subtype] at h
    have incl : Submodule.span (algebraicClosure ℚ ℂ) (insert 1 L) ≤ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 b) := by
      rw [Submodule.span_le]
      rintro _ (rfl|hz)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · apply Submodule.span_mono (Set.subset_insert _ b)
        apply Submodule.span_le_restrictScalars ℚ (algebraicClosure ℚ ℂ)
        rw [hs]
        exact Submodule.subset_span hz
    exact ⟨i,j,fun e => h (incl e)⟩


end

end DeskOli1030

theorem Conjectures.Goldbach.OaiDec12B08FourExponentialsLogarithm : (by
  classical
  exact
    ∀ (x y : Fin 2 → ℂ)
        (hx : LinearIndependent (algebraicClosure ℚ ℂ) x) (hy : LinearIndependent (algebraicClosure ℚ ℂ) y), ∃ i j, x i * y j ∉ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 {z | Complex.exp z ∈ (algebraicClosure ℚ ℂ)})) := by
  exact (DeskOli1030.stepGold Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms).2
