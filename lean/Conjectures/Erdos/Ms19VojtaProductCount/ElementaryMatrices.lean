import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound.Geometry_JetCounting_TypicalMonomials
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Implicit Criterion

section

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)

def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)

def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f

def moveCost (b : ℝ) : ℝ := b*b + 4*b

def ImplicitWittTransition : Prop :=
  ∀ {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    {p m : ℕ} [Fact p.Prime]
    {k₀ R : Type} [Field k₀] [CommRing R] [CharP R p] [Algebra k₀ R]
    (S : Finset R) (b : ℝ) (_ : 1 ≤ b)
    (F : A → MvPolynomial J (W p (m + 1) k₀)) (_ : ∀ a, (F a).totalDegree ≤ b)
    (c : J → R) (_ : ∀ j, c j ∈ cost k₀ S b)
    (x y : I → J)
    (z : J → W p (m + 1) (PosPoly I m R))
    (_ : ∀ a, eval₂Hom (W.map (C.comp (algebraMap k₀ R))) z (F a) = 0)
    (_ : ∀ j, W.base (z j) = C (c j))
    (_ : ∀ i n, (z (x i)).slot n.succ = X (i, n))
    (B : J → I → R) (_ : ∀ j i, B j i ∈ cost k₀ S b)
    (L : J → A → R) (_ : ∀ j a, L j a ∈ cost k₀ S b)
    (_ : ∀ j t, (∑ a, L j a *
        eval₂Hom ((algebraMap k₀ R).comp W.base) c (pderiv t (F a))) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B j i else 0)
    (g : I → R) (_ : ∀ i, g i ∈ cost k₀ S b)
    (M : Matrix I I R) (_ : ∀ i j, M i j = g i * B (y i) j)
    (N : Matrix I I R) (_ : M*N = 1) (_ : ∀ i j, N i j ∈ cost k₀ S b)
    (ls : List (Matrix I I R)) (_ : ls.prod = M) (_ : ∀ G ∈ ls, SmallMatrix k₀ S b G)
    (D : ℕ),
    AdmitsPath k₀ S p D (moveCost b) (ls.length + 1)
      (fun (i, n) => C (g i ^ (p ^ (n.val + 1))) * (z (y i)).slot n.succ) M

end OAI.NumberTheory.Vojta.Geometry.Jacobian

end
end
end

-- Elementary Matrices

section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]

private lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]

lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩

theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian

end
