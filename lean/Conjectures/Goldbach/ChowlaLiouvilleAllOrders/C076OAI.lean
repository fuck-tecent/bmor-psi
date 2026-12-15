import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0123
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C075Direct

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Includes material adapted from OpenAI, Quasipolynomial Bounds for
Arithmetic Progressions, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The cyclic transfer and lattice lemmas below are specialized or
restated using the verified ProgressionsPort library. -/

-- OAI.Combinatorics.Progressions.Estimates.AxisCompression
noncomputable section
namespace OAI
namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeCyclicModelLieAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    LieRing B.L := B.lie

local instance instNativeCyclicModelAlgebraAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeCyclicModelTopologyAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeCyclicModelTopologicaladdAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeCyclicModelContinuoussmulAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeCyclicModelHausdorffAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

local instance instNativeSampleCorrelationLieAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_inverse_on_cyclic_encoding (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
      (Q : Finset (σ → ℤ)), Q.Nonempty → ∀ (φ : (σ → ℤ) →+ ℤ),
      ReflectsPairSums ((Int.castAddHom (ZMod N)).comp φ) (Q : Set (σ → ℤ)) →
      (∀ x ∈ Q, 0 ≤ φ x ∧ φ x < (N : ℤ)) →
      ∀ {p q : ℝ}, 2 ≤ p → 0 ≤ q → Real.exp (-q) ≤ (Q.card : ℝ) / (N : ℝ) →
      ∀ f : (σ → ℤ) → ℂ, (∀ x ∈ Q, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) Q f →
      ∃ V : NativeSampleCorrelation (fun _ : σ => 1) s ((p + q + C) ^ C) Q id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_cyclicNativeInverse_positive s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ N _ Q hQ φ hφ hrep p q hp hq hden f hf hGowers
  let ψ : (σ → ℤ) →+ ZMod N := (Int.castAddHom (ZMod N)).comp φ
  let F := imageExtension ψ Q f
  have hF : ∀ y, ‖F y‖ ≤ 1 := imageExtension_norm_le_one ψ Q f hφ.injOn hf
  have hG : Real.exp (-(p + q)) ≤ gowersNorm (s + 1) F :=
    exp_le_gowers_imageExtension s ψ Q hφ f (by simpa only [ZMod.card] using hden) hGowers
  obtain ⟨g, ⟨M⟩, hcorr⟩ := hinverse (by linarith : 2 ≤ p + q) F hF hG
  let T := M.test.linearPullbackHom (fun _ : Unit => φ)
  have heval (x : σ → ℤ) (hx : x ∈ Q) : T.eval x = g (ψ x) := by
    change (M.test.linearPullbackHom (fun _ : Unit => φ)).eval x = g (ψ x)
    rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, M.eval]
    change M.test.eval (fun _ => φ x) = M.test.eval (fun _ => (((φ x : ZMod N).val) : ℤ))
    simp only [ZMod.val_intCast, Int.emod_eq_of_lt (hrep x hx).1 (hrep x hx).2]
  refine ⟨{
    L := M.L
    dim := M.dim
    model := M.model
    test := T
    complexity := M.complexity
    correlation := ?_ }, ?_⟩
  · have hmean : (𝔼 x ∈ Q, f x * star (T.eval x)) =
        (𝔼 x ∈ Q, f x * star (g (ψ x))) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [heval x hx]
    change Real.exp (-((p + q + C) ^ C)) ≤ ‖𝔼 x ∈ Q, f x * star (T.eval x)‖
    rw [hmean]
    exact hcorr.trans (norm_expect_imageExtension_mul_le ψ Q hQ hφ.injOn f (fun y => star (g y)))
  · exact M.norm

end Erdos3
end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerBoxInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_integer_box_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + n + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, htransfer⟩ := exists_intrinsic_inverse_on_cyclic_encoding s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((4 * X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + 4 * (n : ℝ) + A) ^ A ≤ (p + n + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + 4 * (n : ℝ) + A ≤ 4 * (p + n) + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + n) (by positivity)
  obtain ⟨V, hV⟩ := htransfer (integerBox T) (integerBox_nonempty T) (boxIntegerCode T)
    (boxCyclicCode_reflectsPairSums T) (fun x hx => boxIntegerCode_bounds T x hx)
    hp (by positivity : (0 : ℝ) ≤ 4 * n) (boxCode_density_lower T) f hf hGowers
  exact ⟨V.mono hcost, hV⟩

theorem exists_intrinsic_integer_box_inverse_bounded_dimension (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → (n : ℝ) ≤ (p + D) ^ D → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, hinverse⟩ := exists_intrinsic_integer_box_inverse s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + (X + Polynomial.C D) ^ D + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp hn f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + n + A) ^ A ≤ (p + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + (n : ℝ) + A ≤ p + (p + D) ^ D + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp0
  obtain ⟨V, hV⟩ := hinverse T hp f hf hGowers
  exact ⟨V.mono hcost, hV⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeTranslatedBoxInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

noncomputable def NativeSampleCorrelation.translateInput {σ : Type*} [Fintype σ] [DecidableEq σ]
    {s : ℕ} {p : ℝ} {Q : Finset (σ → ℤ)} {f : (σ → ℤ) → ℂ}
    (a : σ → ℤ) (V : NativeSampleCorrelation (fun _ : σ => 1) s p Q id (fun x => f (a + x))) :
    NativeSampleCorrelation (fun _ : σ => 1) s p (translateSupport a Q) id f where
  L := V.L
  dim := V.dim
  model := V.model
  test := V.test.translate (fun _ => by decide) (-a)
  complexity := V.complexity
  correlation := by
    change Real.exp (-p) ≤ ‖𝔼 x ∈ Q.image (fun y => a + y),
      f x * star ((V.test.translate (fun _ => by decide) (-a)).eval x)‖
    have hinj : Set.InjOn (fun x : σ → ℤ => a + x) (Q : Set (σ → ℤ)) :=
      fun _ _ _ _ h => add_left_cancel h
    rw [Finset.expect_image hinj]
    have heq (x : σ → ℤ) : a + x + -a = x := by abel
    simpa only [RationalFilteredNilmanifold.Niltest.eval_translate, heq, id_eq] using V.correlation

theorem NativeSampleCorrelation.translateInput_norm {σ : Type*} [Fintype σ] [DecidableEq σ]
    {s : ℕ} {p : ℝ} {Q : Finset (σ → ℤ)} {f : (σ → ℤ) → ℂ}
    (a : σ → ℤ) (V : NativeSampleCorrelation (fun _ : σ => 1) s p Q id (fun x => f (a + x))) :
    (V.translateInput a).test.normBound = V.test.normBound := rfl

theorem exists_intrinsic_translated_box_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℤ) (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ translatedIntegerBox a T, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a T) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + n + C) ^ C)
        (translatedIntegerBox a T) id f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_intrinsic_integer_box_inverse s hs
  refine ⟨C, hC, ?_⟩
  intro n a T _ p hp f hf hGowers
  have hshift : ∀ x ∈ integerBox T, ‖f (a + x)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [translatedIntegerBox_norm_eq] at hGowers
  obtain ⟨V, hV⟩ := hinverse T hp (fun x => f (a + x)) hshift hGowers
  exact ⟨V.translateInput a, hV⟩

theorem exists_intrinsic_translated_box_inverse_bounded_dimension (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℤ) (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → (n : ℝ) ≤ (p + D) ^ D → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ translatedIntegerBox a T, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a T) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + C) ^ C)
        (translatedIntegerBox a T) id f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_intrinsic_integer_box_inverse_bounded_dimension s hs D
  refine ⟨C, hC, ?_⟩
  intro n a T _ p hp hn f hf hGowers
  have hshift : ∀ x ∈ integerBox T, ‖f (a + x)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [translatedIntegerBox_norm_eq] at hGowers
  obtain ⟨V, hV⟩ := hinverse T hp hn (fun x => f (a + x)) hshift hGowers
  exact ⟨V.translateInput a, hV⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerIntervalInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_integer_interval_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (a : ℤ) (L : ℕ) [NeZero L] {p : ℝ}, 2 ≤ p →
      ∀ f : ℤ → ℂ, (∀ x ∈ Finset.Ico a (a + L), ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico a (a + L)) f →
      ∃ V : NativeSampleCorrelation (fun _ : Unit => 1) s ((p + C) ^ C)
        (Finset.Ico a (a + L)) (fun x _ => x) f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hbox⟩ := exists_intrinsic_translated_box_inverse_bounded_dimension s hs 1
  refine ⟨C, hC, ?_⟩
  intro a L _ p hp f hf hGowers
  have hdim : (1 : ℝ) ≤ (p + (1 : ℕ)) ^ (1 : ℕ) := by norm_num; linarith
  have hcap : ∀ x ∈ translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L), ‖f (x 0)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_Ico.mpr ((mem_translatedIntegerBox _ _ _).mp hx 0)
  have hnorm : Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1)
      (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) (fun x => f (x 0)) := by
    rw [oneDimensionalBox_norm]
    exact hGowers
  obtain ⟨V, hV⟩ := hbox (fun _ : Fin 1 => a) (fun _ => L) hp (by simpa only [Nat.cast_one] using hdim)
    (fun x => f (x 0)) hcap hnorm
  let A : Fin 1 → ((Unit → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x (), map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨{
    L := V.L
    dim := V.dim
    model := V.model
    test := V.test.linearPullbackHom A
    complexity := V.complexity
    correlation := ?_ }, hV⟩
  have hh := V.correlation
  change Real.exp (-((p + C) ^ C)) ≤ ‖finiteCorrelation
    (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) (fun x => f (x 0)) V.test.eval‖ at hh
  rw [oneDimensionalBox_correlation] at hh
  simpa only [finiteCorrelation, RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, A,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hh

end Erdos3

end

end OAI
end

-- Chowla.Direct.Inverse
/-! # The intrinsic inverse theorem as a witness on a zero-based interval -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

local instance instNativeSampleCorrelationLieInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- The complexity budget for every detected test is the same as the
exponent in its correlation lower bound. -/
theorem exists_intrinsic_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)) := by
  obtain ⟨C,hC,hinv⟩ := exists_intrinsic_integer_interval_inverse s hs
  refine ⟨C,hC,?_⟩
  intro p hp M hM f hf hG
  let : NeZero M := ⟨hM.ne'⟩
  have h := hinv 0 M hp f
  rw [zero_add] at h
  obtain ⟨V,hV⟩ := h hf hG.le
  let D : Geometry s V.dim := { L := V.L, model := V.model }
  exact ⟨fun x => V.test.eval (fun _ => x),
    ⟨V.dim,D,V.test,V.complexity,hV,rfl⟩, V.correlation⟩

end Chowla.Direct
end

-- Chowla.Direct.Main
/-! # A simultaneous intrinsic witness and detector

The source below may be chosen once for the required inverse threshold.
Its witnesses, dictionaries and direct estimates then work at every
positive interval length.
-/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.Direct

theorem exists_source (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A :=
  source_of_intrinsic s hs δ hδ (exists_intrinsic_inverse s hs) (exists_roster s) (exists_cyclic_intrinsic s)

end Chowla.Direct
end
