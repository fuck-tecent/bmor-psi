import Mathlib

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M51105 -/
section
namespace Arithmetic.V.w618655
open MvPolynomial

def ValH (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, G^[99] b ≤ G' b

def v383889 (i : ℕ) (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, jump^[i] G b ≤ G' b

def ChainValid (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def BddDegA (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def w596923 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, BddDegA g (q.coeff k)

def w536890 (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ BddDegA e H ∧ aeval t H = 0

def w854558 (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  w536890 g fun o : Option τ => o.elim x y

def w913216 (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, BddDegA g a ∧ BddDegA g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def w991101 {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def w440010 {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def w648276 : Prop := ∀ G, ValH G → (∀ b, b < G b) ∧ (∀ i, ValH G^[i + 1]) ∧ ValH (jump G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ jump G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump G b) ∧
  (∀ i j, v383889 i G (jump^[i + j] G)) ∧ ∀ i G', v383889 (i + 1) G G' → Lift G G' ∧ v383889 i (jump G) G'

def w011933 : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (jump G)

def w450958 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → BddDegA g P → BddDegA g' P) ∧ BddDegA g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, BddDegA 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → BddDegA g (C m : MvPolynomial σ ℤ)) ∧ (BddDegA g P → BddDegA g (-P)) ∧
  (BddDegA g P → BddDegA g Q → BddDegA (g + 1) (P + Q)) ∧ (BddDegA g P → BddDegA g' Q → BddDegA (g + g') (P * Q)) ∧
  (BddDegA g P → ∀ k, BddDegA (k * g) (P ^ k)) ∧ (BddDegA g P → ∀ i, BddDegA (2 * g) (pderiv i P)) ∧
  (BddDegA g P → ∀ f : σ → τ, BddDegA g (rename f P)) ∧ (BddDegA g P → P.support.card ≤ 2 ^ g) ∧
  (BddDegA g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, BddDegA g' (f i)) → BddDegA (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, BddDegA g (f i)) →
    BddDegA (g + s.card) (∑ i ∈ s, f i) ∧ BddDegA (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, BddDegA g (M i j)) →
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, BddDegA g R → ∀ a, BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, BddDegA g R → w596923 g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, w596923 g (optionEquivLeft ℤ σ R) → BddDegA (2 * g + 1) R

end Arithmetic.V.w618655
end

/- P.M34407 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open MvPolynomial

structure w198150 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

instance (P : w198150) : Field P.K := P.field
instance (P : w198150) : CharZero P.K := P.charZero
instance (P : w198150) : Fintype P.τ := P.fintype

def w198150.FamA (E : w198150) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, w854558 g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace CardAbs
variable (G : ℕ → ℕ)

def w353828 : Prop := ∀ (E : w198150) (g : ℕ) (a b : E.K), w854558 g E.y a → w854558 g E.y b →
  w854558 (G g) E.y (a + b) ∧ w854558 (G g) E.y (a * b) ∧ w854558 (G g) E.y (-a) ∧ w854558 (G g) E.y a⁻¹ ∧
    (∀ i, w854558 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) E.y (m : E.K)

def v801307 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, w854558 g E.y (w l)) → w913216 g w x → w854558 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, w854558 g E.y (M i j)) →
    w854558 (G g) E.y M.det

def Count : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamA g z →
  Fintype.card E.τ < Fintype.card ι → w536890 (G g) z

def v834387 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamA g z →
  ¬ AlgebraicIndependent ℚ z → w536890 (G g) z

def w016549 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamA g c → E.FamA g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, BddDegA (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def w709135 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → w596923 g W → W.eval q = 0 → BddDegA (G g) q

def w556011 : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → w854558 g E.y x →
  w913216 (G g) E.y x

def w199437 : Prop := ∀ (E : w198150) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ w854558 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ w854558 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ w854558 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def w112208 : Prop := ∀ (E : w198150) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.FamA g z → w854558 g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ w854558 (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.FamA g w →
  w854558 g E.y x → x ∈ gen w → w913216 (G g) w x

def Span : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.FamA g c → E.FamA g z → w854558 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ w854558 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def SmCol : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), w854558 g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  BddDegA (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def v687292 : Prop := ∀ (E : w198150) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.FamA g (fun i => D (E.y i)) →
  w854558 g E.y x → w854558 (G g) E.y (D x)

def v047363 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, w854558 g E.y (w l)) → BddDegA g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ BddDegA (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def w541891 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, BddDegA g (f o)) → w536890 (G g) f

def w560482 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), w991101 T ρ x →
  w536890 g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    w854558 g (fun t : T => x t) (aeval x h)

def v961944 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, BddDegA g (ρ i)) → w991101 T ρ x →
    ∀ l, w854558 (G g) (fun t : T => x t) (x l)

def w068381 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamA g c → E.FamA g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamA (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def w234781 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.FamA g c → E.FamA g z → w854558 g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, w854558 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def v661921 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.FamA g c → E.FamA g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, w854558 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def ColumnAxioms : Prop := w353828 G ∧ v801307 G ∧ v834387 G ∧ w016549 G ∧ Quot G ∧ Span G ∧ SmCol G ∧ v687292 G ∧
  v047363 G ∧ v961944 G ∧ Integral G ∧ v661921 G

def w567249 : Prop := ∀ G G', Lift G G' → w353828 G'
def w935471 : Prop := ∀ G G', v383889 1 G G' → w353828 G → v801307 G'
def LiftCountCond : Prop := ∀ G G', Lift G G' → Count G'
def w856814 : Prop := ∀ G G', Lift G G' → w353828 G → Count G → v834387 G'
def w132104 : Prop := ∀ G G', Lift G G' → v834387 G → w016549 G'
def w609052 : Prop := ∀ G G', Lift G G' → w709135 G'
def w512911 : Prop := ∀ G G', Lift G G' → w709135 G → w556011 G'
def w769760 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → w199437 G'
def w527163 : Prop := ∀ G G', Lift G G' → w353828 G → w199437 G → w112208 G'
def w621287 : Prop := ∀ G G', Lift G G' → v801307 G → v834387 G → w556011 G → w112208 G → Quot G'
def w556550 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → v834387 G → w199437 G → w112208 G → Quot G → Span G'
def w378464 : Prop := ∀ G G', Lift G G' → SmCol G'
def w546834 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → SmCol G → v687292 G'
def w081894 : Prop := ∀ G G', Lift G G' → v801307 G → v047363 G'
def w131980 : Prop := ∀ G G', Lift G G' → Count G → w541891 G'
def w418181 : Prop := ∀ G G', Lift G G' → w560482 → w541891 G → v961944 G'
def w862428 : Prop := ∀ G G', v383889 1 G G' → w353828 G → w016549 G → w068381 G'
def w985652 : Prop := ∀ G G', Lift G G' → w234781 → v801307 G → w016549 G → Span G →
  w068381 G → Integral G'
def w723332 : Prop := ∀ G G', Lift G G' → v801307 G → w016549 G → v661921 G'

def w880038 : Prop := w567249 → w935471 → LiftCountCond → w856814 → w132104 → w609052 → w512911 →
  w769760 → w527163 → w621287 → w556550 → w378464 → w546834 → w081894 → w131980 → w560482 → w418181 →
  w862428 → w234781 → w985652 → w723332 → ∀ G G', v383889 3 G G' → ColumnAxioms G'

end CardAbs
end Arithmetic.V.w618655
end
end

/- P.M12160 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655 Arithmetic.V.w618655.CardAbs

variable {ι : Type} [DecidableEq ι]

def w764712 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def w247467 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (w764712 T) W)

def w981541 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end Arithmetic.v262029.w374723.CardAbs

namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655 Arithmetic.V.w618655.CardAbs

def w945950 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), w991101 T ρ x → aeval x (w981541 T ρ).det ≠ 0

def w038262 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (w981541 T ρ).det else 0

def w058201 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def w365717 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → BddDegA g W → ∃ β : {i // i ∉ T} →₀ ℕ, (w247467 T W).coeff β ≠ 0 ∧ BddDegA g ((w247467 T W).coeff β) ∧
    ∀ β' ∈ (w247467 T W).support, β.degree ≤ β'.degree

def w377930 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (w247467 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def w049744 : Prop := w945950 → w038262 → w058201 → w365717 →
  w377930 → w560482

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M63833 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655 Arithmetic.V.w618655.CardAbs

def w390203 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (w981541 T ρ).det else 0

def w654823 : Prop := w945950 → w390203 → w058201 →
  w365717 → w377930 → w560482

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M11694 -/
section
namespace Arithmetic.submoduleMatrix.w451509

def w277345 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def w256589 (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def w688275 (b : ℕ) : ℕ := 27 * w277345 b * b ^ 2 * w256589 b

def w344139 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def w418307 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def w441042 (b : ℕ) : ℕ := b * ((2 * w688275 b + w256589 b + b + 3) * w344139 b + 2)

def w393435 (b : ℕ) : ℕ := 2 ^ w441042 b * b * (w441042 b + w256589 b) + w256589 b

def w523678 (b : ℕ) : ℕ := 2 ^ w441042 b + 1

def w861966 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := w929030 b (w523678 b) * (4 * w393435 b + 1)

def w041537 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := w393435 b + w861966 w929030 b

def w429763 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  w041537 w929030 b + 2 ^ (w441042 b + 1) + w688275 b + 4 * w393435 b + b + 2 * w344139 b + 1

def w539110 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * w041537 w929030 b + 1) ^ b

def w378936 (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def w876331 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + w523678 b + 4 * w393435 b + w429763 w929030 b + (4 * b + 2 + 3 * w539110 w929030 b) +
    w378936 b (w041537 w929030 b) (w441042 b) (w688275 b) (w393435 b)

def w491716 (w929030 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  w876331 w929030 b + w418307 b + 2 * w041537 w929030 b + 2 * (w688275 b + w393435 b + w041537 w929030 b * b ^ 2) + 1

end Arithmetic.submoduleMatrix.w451509
end

/- P.M62565 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial

namespace w058201

variable {S N : Type} [CommRing S] [DecidableEq N]

def v044204 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)

omit [DecidableEq N] in
theorem v007950 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (v044204 f P).coeff m = f (P.coeff m) := rfl

theorem w829576 (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (v044204 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : v044204 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [v007950, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : v044204 D.toLinearMap.toAddMonoidHom (p + q) =
        v044204 D.toLinearMap.toAddMonoidHom p + v044204 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [v007950]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : v044204 D.toLinearMap.toAddMonoidHom (p * X j) =
        v044204 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [v007950, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true, map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj, ite_false,
        map_zero]
      ring

theorem w937450 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]

theorem w218351 {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← w937450 φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, hlowAux => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have hdegAux : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := v044204 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← w829576 (D k) z d k (hD k), hP, map_zero]
    have w965036 : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := hlowAux α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        hlowAux _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, v007950, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := w218351 φ z d D hz hd hD n Q (β - Finsupp.single k 1) hdegAux hQz w965036
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := hlowAux _ (by omega)
    rw [hQ] at key
    simp [v007950, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)

end w058201

theorem w189661 : w058201 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP hminAux
  refine w058201.w218351 φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (hminAux α (mem_support_iff.2 h)) (not_le.2 hα)

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M62181 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655

private theorem w604862 {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (w764712 T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [w764712, hb] at hab
  · by_cases ha : a ∈ T <;> simp [w764712, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [w764712, ha, hb] at hab <;> simp [hab]

private theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem w672789 {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem w789454 {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem w887712 {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : BddDegA g V) (β : S →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [w672789] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [w789454] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem w829807 : w365717 := by
  intro ι _ T W g hW hg
  have hNeA : w247467 T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (w604862 T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [w247467] using h
  obtain ⟨β, hβ, hminAux⟩ :=
    (w247467 T W).support.exists_min_image Finsupp.degree (support_nonempty.2 hNeA)
  exact ⟨β, mem_support_iff.1 hβ,
    w887712 (w903527 (w604862 T) hg) β, hminAux⟩

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M90528 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655 Arithmetic.V.w618655.CardAbs

namespace w519494

theorem w420331 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end w519494

theorem w204158 : w654823 := by
  intro w758730 w188932 w184002 w652742 w606282 ι F _ _ _ _ T ρ x h g hx ⟨W, hPolyGtMap, hTotalDegreeLeG, hW⟩
  obtain ⟨β, hH0, w783283, hminAux⟩ := w652742 ι T W g hPolyGtMap hTotalDegreeLeG
  obtain ⟨D, hD⟩ := w188932 ι T ρ
  refine ⟨(w247467 T W).coeff β, hH0, w783283, ?_⟩
  rw [← w519494.w420331]
  have key := w184002 (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (w981541 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (w247467 T W)) β
    (fun j => hx.1 j j.2) (w758730 ι F T ρ x hx) (fun k j => hD k j) ((w606282 ι T ρ h W).trans hW)
    (fun β' hβ' => hminAux β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M90216 -/
section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial Arithmetic.V.w618655 Arithmetic.V.w618655.CardAbs

private theorem w732418 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem w692937 : w945950 := by
  intro ι F _ _ _ T ρ x hx hdetAux
  set M := (w981541 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetAux, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [w732418 T _ fun l hl => by simp [w, hl]]
    have w731994 := congrFun hvAux ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, w981541, Matrix.of_apply,
      Pi.zero_apply] at w731994
    rw [← w731994]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Aux (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end Arithmetic.v262029.w374723.CardAbs
end

/- P.M86795 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial

namespace w377930

variable {ι : Type} [DecidableEq ι]

theorem w734631 (T : Finset ι) (a : ℤ) : w247467 T (C a) = C (C a) := by
  simp [w247467]

theorem w743170 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    w247467 T (p + q) = w247467 T p + w247467 T q := by
  simp [w247467]

theorem w778514 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    w247467 T (p * q) = w247467 T p * w247467 T q := by
  simp [w247467]

end w377930

open w377930 in
theorem w279220 : w377930 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [w734631]; simp
  | add p q hp hq => simp only [w743170, map_add, hp, hq]
  | mul_X p n hp =>
    rw [w778514, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [w247467, w764712]
    · by_cases hi : i ∈ T
      · simp [w247467, w764712, hi]
      · simp [w247467, w764712, hi]

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M45253 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.CardAbs
open MvPolynomial

theorem w425407 : w390203 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (w981541 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (w981541 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (w981541 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  · by_cases hj : j = k
    · rw [if_pos hj, if_pos hj.symm, smul_eq_mul, mul_one]
    · rw [if_neg hj, if_neg (Ne.symm hj), smul_zero]

end Arithmetic.v262029.w374723.CardAbs
end
end

/- P.M27929 -/
section
open Polynomial

namespace Arithmetic.submoduleMatrix.w451509

def w134115 : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * w277345 b ^ s) * (2000 * w277345 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def w383660 : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def v167466 : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end Arithmetic.submoduleMatrix.w451509
end

/- P.M78351 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs.w323727
open MvPolynomial

variable {σ α β : Type}

def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

theorem w572046 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 support_add,
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  rw [w572046 support_monomial_subset]
  simp

theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have hsum : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ ℤ),
      w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) :=
    Finset.le_sum_of_subadditive _ (by simp [w661807]) w983077
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (hsum _ _).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (hsum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simp [w502933, Int.natAbs_mul]

theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using w502933 (0 : σ →₀ ℕ) 1

theorem w586498 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w002415 : BddDegA 0 (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem w248387 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA a P) (hQ : BddDegA b Q) :
    BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), (w366653 P Q).trans <| by
    rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e : ℕ}
    (h : ∀ i ∈ s, BddDegA e (f i)) : BddDegA (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact w248387 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w672789 (R : MvPolynomial (α ⊕ β) ℤ) (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff m).coeff n = R.coeff (Finsupp.sumElim m n) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial k r =>
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
    simp only [sumAlgEquiv, monomial, AlgEquiv.trans_apply,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h₁ : k₁ = m
    · subst h₁
      by_cases h₂ : k₂ = n
      · simp [h₂]
      · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim k₁ n := fun h => h₂ <| by
          ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
        simp [h, h₂]
    · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim m n := fun h => h₁ <| by
        ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
      simp [h, h₁]
  | add p q hp hq => simp [hp, hq]

theorem v396151 (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((Finsupp.sumElim m n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
  rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

theorem w887712 {g : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : BddDegA g R)
    (m : α →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ α β R).coeff m) := by
  classical
  set p := (sumAlgEquiv ℤ α β R).coeff m
  have hmem : ∀ n ∈ p.support, Finsupp.sumElim m n ∈ R.support := fun n hn => by
    rw [mem_support_iff, ← w672789]; exact mem_support_iff.mp hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · refine le_trans ?_ ((le_totalDegree (hmem n hn)).trans hR.1)
    rw [v396151]; exact Nat.le_add_left _ _
  · refine le_trans ?_ hR.2
    have hinj : Set.InjOn (Finsupp.sumElim m) (p.support : Set (β →₀ ℕ)) := fun a _ b _ h => by
      ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    calc w661807 p = ∑ n ∈ p.support.image (Finsupp.sumElim m), (R.coeff n).natAbs := by
          rw [Finset.sum_image hinj]; simp [w661807, p]
      _ ≤ w661807 R := Finset.sum_le_sum_of_subset (by
          intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact hmem n hn)

theorem w630738 {L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : α → K)
    (v : β → L) (R : MvPolynomial (α ⊕ β) ℤ) :
    aeval u (map (aeval (R := ℤ) v : MvPolynomial β ℤ →+* L) (sumAlgEquiv ℤ α β R)) =
      aeval (Sum.elim u (algebraMap L K ∘ v)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

end Arithmetic.V.w618655.CardAbs.w323727
end
end

/- P.M61785 -/
section
open MvPolynomial

namespace Arithmetic.submoduleMatrix.w451509

variable {σ : Type}

theorem w910047 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

theorem w498248 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      (∑ a ∈ P.support, (P.coeff a).natAbs) + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        w910047 MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _
    _ = (∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs) +
          ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs := Finset.sum_add_distrib
    _ = (∑ a ∈ P.support, (P.coeff a).natAbs) + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [← w910047 Finset.subset_union_left,
          ← w910047 Finset.subset_union_right]

theorem w353815 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w498248 _ _).trans (Nat.add_le_add_left ih _)

theorem w143759 (m : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial m c).support, ((monomial m c).coeff a).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [MvPolynomial.support_monomial, hc]

theorem w064786 (P Q : MvPolynomial σ ℤ) :
    P * Q = ∑ x ∈ P.support, ∑ y ∈ Q.support, monomial (x + y) (P.coeff x * Q.coeff y) := by
  conv_lhs => rw [P.as_sum, Q.as_sum]
  rw [Finset.sum_mul_sum]
  simp_rw [MvPolynomial.monomial_mul_monomial]

theorem w634529 : w383660 := by
  intro σ P Q
  rw [w064786 P Q]
  calc _ ≤ ∑ x ∈ P.support, ∑ a ∈ (∑ y ∈ Q.support,
          monomial (x + y) (P.coeff x * Q.coeff y)).support,
          ((∑ y ∈ Q.support, monomial (x + y) (P.coeff x * Q.coeff y)).coeff a).natAbs :=
        w353815 _ _
    _ ≤ ∑ x ∈ P.support, ∑ y ∈ Q.support, (P.coeff x * Q.coeff y).natAbs :=
        Finset.sum_le_sum fun x _ => (w353815 _ _).trans_eq
          (Finset.sum_congr rfl fun y _ => w143759 _ _)
    _ = _ := by simp_rw [Int.natAbs_mul, Finset.sum_mul_sum]

end Arithmetic.submoduleMatrix.w451509
end

/- P.M70657 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

def w358923 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (w854558 g y a → w854558 g y (-a) ∧ w854558 (2 * g) y a⁻¹) ∧ (∀ i, w854558 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (g + 1) y (m : K)

def w774416 : Prop := ∀ (E : w198150) (g : ℕ) (a : E.K), w854558 g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), BddDegA g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    w596923 (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def w373506 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, BddDegA s (M i j)) → w596923 ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def w466299 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → w596923 n V → w596923 n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, BddDegA (2 * n) (S i j) ∧ BddDegA (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def w517305 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), BddDegA s c → aeval y c ≠ 0 → W.Monic → w596923 s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → w854558 ((s + 2) ^ 2) y x

def w431754 : Prop :=
  w358923 → w774416 → w373506 → w466299 → w517305 → w567249

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M73362 -/
section
namespace Arithmetic.V.w618655.CardAbs

theorem w510258 : w560482 :=
  Arithmetic.v262029.w374723.CardAbs.w204158 Arithmetic.v262029.w374723.CardAbs.w692937
    Arithmetic.v262029.w374723.CardAbs.w425407 Arithmetic.v262029.w374723.CardAbs.w189661
    Arithmetic.v262029.w374723.CardAbs.w829807 Arithmetic.v262029.w374723.CardAbs.w279220

end Arithmetic.V.w618655.CardAbs
end

/- P.M91104 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w358923

def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  unfold w661807
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem w502933 {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : w661807 (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [w661807, hc]
  · simp [w661807, support_monomial, hc]

theorem w396325 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ S, F i) ≤ ∑ i ∈ S, w661807 (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w661807]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

theorem w292321 {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : BddDegA g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    BddDegA g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = w661807 (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, w661807 (monomial (f s) (c s)) := w396325 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [w502933, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem w993214 {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem w877722 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem w741692 {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem w770116 {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem w572795 {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← w770116, w741692]

theorem w147476 {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem w516809 {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← w741692 s]
  rw [map_add, Finsupp.degree_single]

def w100545 {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem w495503 {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    w100545 g (w100545 g s) = s := by
  ext i
  cases i <;> simp [w100545, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem w149517 {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : BddDegA g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem w058813 {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : w854558 g y a) : 1 ≤ g := by
  obtain ⟨H, hH0, hH, w627908⟩ := h
  by_contra hg
  have hdegAux : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at hdegAux
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => hH0 (by rw [hdegAux, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = w661807 H from rfl, hdegAux, C_apply,
      w502933] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have hcKImpl : (c : K) = 0 := by rw [hdegAux, aeval_C] at w627908; simpa using w627908
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at hcKImpl <;> simp at hcKImpl

theorem w254724 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : w854558 g y a) :
    w854558 g y (-a) := by
  classical
  obtain ⟨H, hH0, hH, w627908⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    w993214 id _ hH0 hc (Set.injOn_id _),
    w292321 id _ hH le_rfl hc fun s hs => w149517 hH hs, ?_⟩
  refine Eq.trans ?_ w627908
  rw [w877722 _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [w572795 (fun o : Option τ => o.elim (-a) y) s, w572795 (fun o : Option τ => o.elim a y) s,
    w147476 (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hLtAux_10 : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * hLtAux_10

theorem w794293 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : w854558 g y a) :
    w854558 (2 * g) y a⁻¹ := by
  classical
  have hg1 := w058813 h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = w661807 (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, w502933]
    exact Nat.one_le_two_pow
  obtain ⟨H, hH0, hH, w627908⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← w516809]; exact w149517 hH hs
  have hinj : Set.InjOn (w100545 g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← w495503 (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← w495503 (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (w100545 g s) (H.coeff s), w993214 _ _ hH0 hc hinj,
    w292321 _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [w100545, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (w100545 g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [w877722 _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [w100545, w770116, w572795 (fun o : Option τ => o.elim a y) s,
      w147476 (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have hpowA : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hcancelA : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [hpowA, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * hcancelA
  rw [w627908] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem w731864 {τ K : Type} [Field K] (y : τ → K) (i : τ) : w854558 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = w661807 (X none - X (some i)) from rfl,
      hsplit]
    refine (w983077 _ _).trans ?_
    rw [w502933, w502933]
    norm_num

theorem w701293 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = w661807 (X none - C m) from rfl, hsplit]
    refine (w983077 _ _).trans ?_
    rw [w502933, w502933, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end w358923

theorem w374720 : w358923 := fun y g a =>
  ⟨fun h => ⟨w358923.w254724 y g a h, w358923.w794293 y g a h⟩,
    w358923.w731864 y, fun m hm => w358923.w701293 y g m hm⟩

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M41167 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private def w879643 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w533389 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w879643 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem w940600 {σ : Type} (P Q : MvPolynomial σ ℤ) : w879643 (P + Q) ≤ w879643 P + w879643 Q := by
  classical
  rw [w533389 (P + Q) support_add, w533389 P Finset.subset_union_left,
    w533389 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w714868 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : w879643 (monomial m c) ≤ c.natAbs := by
  classical
  rw [w533389 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem w807457 {σ : Type} (P Q : MvPolynomial σ ℤ) : w879643 (P * Q) ≤ w879643 P * w879643 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have hzeroA : w879643 (0 : MvPolynomial σ ℤ) = 0 := by simp [w879643]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, w879643 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive w879643 hzeroA.le w940600 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive w879643 hzeroA.le w940600 _ _).trans
          (Finset.sum_le_sum fun b _ => (w714868 _ _).trans (Int.natAbs_mul _ _).le)
    _ = w879643 P * w879643 Q := by rw [w879643, w879643, Finset.sum_mul_sum]

private theorem w586498Aux41167 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w069882 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498Aux41167 h (hq.2 k)⟩

private theorem w968506Aux41167 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498Aux41167 h hb, hz⟩

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w807457 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w191211 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change w879643 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [w533389 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem w878092 {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : BddDegA n c) :
    w596923 n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [BddDegA] using hc
  · simpa using w191211 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using w191211 (σ := σ) (g := n) (m := 0) (by simp)

private theorem w813906 (hM : w466299) (hC : w373506) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (hVbAux : w596923 n V)
    (w703229 : w596923 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ w596923 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW hVbAux w703229 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, w069882 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, w069882 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem w759716 {G : ℕ → ℕ} (hG : ValH G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (w424165 hG _))

private theorem coeffLeCard {G : ℕ → ℕ} (hG : ValH G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem w329055 : w431754 := by
  intro w832024 w781371 hC hM w613273 G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with hn0Aux
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set n2A := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have w601588 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [hn0Aux]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w286172 : n1 ≤ G (G g) := coeffLeCard hG w601588 (by have := w424165 hG g; omega)
  have w678412 : n2A ≤ G (G (G g)) := coeffLeCard hG w286172 (by have := w424165 hG (G g); omega)
  have w743664 : (n2A + 2) ^ 2 ≤ G' g := by
    have h4 : (n2A + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := w424165 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : n2A + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have w832365 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact w759716 hG 95 _
    exact h4.trans (w832365.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [hn0Aux]; nlinarith
  have h01Aux : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ n2A := by rw [hn2]; nlinarith
  have hT : n2A ≤ (n2A + 2) ^ 2 := by nlinarith
  have w143655 : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := w832024 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, w968506Aux41167 (by omega) hia.1, w968506Aux41167 (by omega) hia.2,
    fun i => w968506Aux41167 (by omega) (hy i), fun m hm' => w968506Aux41167 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨caA, w989068, hca, w843030, w752705, w281817, w106201⟩ := w781371 E g a ha
    obtain ⟨cbA, sm29, hcb, w759915, w703229, w222611, w630311⟩ := w781371 E g b hb
    have w614525 : w596923 n0 w989068 := w069882 (by omega) w281817
    have w642615 : w596923 n0 sm29 := w069882 (by omega) w222611
    have hc : BddDegA n2A (caA * cbA) := w586498Aux41167 (by omega) (w248387 hca hcb)
    have hc0 : aeval E.y (caA * cbA) ≠ 0 := by rw [map_mul]; exact mul_ne_zero w843030 w759915
  ·
    have oneLeExpExp : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, U1Impl, extAux, w658320, w740870⟩ := w813906 hM hC E.y n0 w989068 _ _ _ w752705 (Polynomial.monic_X_sub_C cbA)
      w614525 (w878092 w143655 (w586498Aux41167 (by omega) hcb)) w106201 (oneLeExpExp cbA)
    obtain ⟨-, U2Impl, w315701, w224210, w516656⟩ := w813906 hM hC E.y n0 sm29 _ _ _ w703229 (Polynomial.monic_X_sub_C caA)
      w642615 (w878092 w143655 (w586498Aux41167 (by omega) hca)) w630311 (oneLeExpExp caA)
    obtain ⟨⟨U, hU, w623420, w510741⟩, -⟩ := w813906 hM hC E.y n1 U1Impl U2Impl _ _ extAux w315701 w658320 w224210 w740870 w516656
    refine w968506Aux41167 w743664 (w613273 E.y n2A (caA * cbA) U (a + b) hc hc0 hU w623420 ?_)
    rw [← w510741, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, w623420, w510741⟩ := w813906 hM hC E.y n0 w989068 sm29 _ _ w752705 w703229 w614525 w642615 w106201 w630311
    refine w968506Aux41167 w743664 (w613273 E.y n2A (caA * cbA) U (a * b) hc hc0 hU (w069882 h12 w623420) ?_)
    rw [← w510741, map_mul]; ring_nf

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M72554 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs.w323727
open MvPolynomial

variable {G : ℕ → ℕ}

theorem w914967 (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem w424165 (hG : ValH G) (b : ℕ) : b ≤ G b := by
  nlinarith [w914967 hG b]

theorem w759716 (hG : ValH G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w424165 hG _)

theorem w383997 (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact w759716 hG k _

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH0, w954584, hH⟩ := hx
  ⟨H, hH0, w586498 h w954584, hH⟩

theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH0, -, hH⟩ := hx
  refine not_not.mp fun h => hH0 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem w325191 {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem w612647 {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, w049951⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, hJA⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have w780335 := AlgebraicIndependent.matroid_isBasis_iff.mp w049951
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp hJA
  refine ⟨Y₂, J, w780335.2.1, hJ'.2.1, w780335.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hJA]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (w780335.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem w416535 {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem w259308 (hG : ValH G) (w890316 : v801307 G) (w050874 : w199437 G)
    (E : w198150) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, w854558 g E.y (c i)) (hgeAux : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, BddDegA e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (w050337 : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ w854558 (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let algMapA : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) algMapA
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval algMapA _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have htRank : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [w630738]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let logAck : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (logAck j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, htRank, logAck]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, logAck, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ w854558 (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (w890316 E e γ).1 c _ (fun l => w968506 hgeAux (hc l))
      ⟨_, 1, w887712 (hR k b) m, w586498 (Nat.zero_le _) w002415,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', w417855⟩ := w050874 E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (w424165 hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (w050337 p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← w417855 (b, m)]
  simp [mul_comm]

end Arithmetic.V.w618655.CardAbs.w323727
end
end

/- P.M36096 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w517305

def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w572046 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w661807 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) : w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (P + Q) support_add, w572046 P Finset.subset_union_left,
    w572046 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem w396325 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

theorem w979642 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : w661807 (monomial m r) ≤ r.natAbs := by
  classical
  rw [w572046 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem w366653 {σ : Type} (P Q : MvPolynomial σ ℤ) : w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w396325 _ _).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (w396325 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact w979642 _ _

theorem w370471 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : w661807 (P ^ k) ≤ w661807 P ^ k := by
  induction k with
  | zero =>
    have h := w979642 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w366653 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w402108 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact w979642 _ _

def injEqMap {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem w819596 {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (injEqMap c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [injEqMap, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem w809582 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w764507 {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : injEqMap c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [injEqMap, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    w809582, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem w774905 {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : BddDegA s c) (hW : w596923 s W) : BddDegA ((s + 2) ^ 2) (injEqMap c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have htermA : ∀ k ∈ Finset.range (W.natDegree + 1),
        w661807 (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : w661807 (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact w979642 _ _
      calc w661807 (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ w661807 (W.coeff k) * w661807 c ^ k * 1 :=
            (w366653 _ _).trans (Nat.mul_le_mul ((w402108 _ _).trans
              ((w366653 _ _).trans (Nat.mul_le_mul_left _ (w370471 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (w396325 _ _).trans (Finset.sum_le_sum htermA)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc w661807 (injEqMap c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end w517305

open w517305 in
theorem w979415 : w517305 := by
  intro τ K _ y s c W x hc w924030 hW w703229 oneLeExpExp
  have hc0 : c ≠ 0 := fun h => w924030 (by rw [h, map_zero])
  exact ⟨injEqMap c W, w764507 hc0 hW, w774905 hc w703229, by rw [w819596, oneLeExpExp]⟩

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M66481 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial Arithmetic.submoduleMatrix.w451509

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w342055 {σ : Type} (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg]

private theorem w823625 {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    w661807 (u • P) = w661807 P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, w342055]

private theorem w705428 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, w661807 (f i) ≤ B) : w661807 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (w634529 σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem w557535 {τ : Type} (P : MvPolynomial τ ℤ) :
    w661807 (rename (Option.some : τ → Option τ) P) = w661807 P := by
  classical
  unfold w661807
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem w151104 {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w657289 {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    w661807 ((optionEquivLeft ℤ τ P).coeff k) ≤ w661807 P := by
  classical
  unfold w661807
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem w121723 {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : BddDegA s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      w661807 ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have honeA : w661807 (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (w143759 (Finsupp.single none 1) 1).le
    · simp [w661807]
  have hdegAux : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (hdegAux.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (w498248 _ _).trans ?_
    change w661807 _ + w661807 _ ≤ _
    rw [w342055, w557535, pow_succ]
    have h2 : w661807 P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem w561071 {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ w661807 (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      w661807 A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (w353815 _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, w661807 (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [w823625]
          exact w705428 _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem w481262 (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem w627986 : w373506 := by
  intro τ ι _ _ M s hM
  set N := Fintype.card ι
  let A : Matrix ι ι (MvPolynomial (Option τ) ℤ) := fun i j => (optionEquivLeft ℤ τ).symm (Matrix.charmatrix M i j)
  have hA : M.charpoly = optionEquivLeft ℤ τ A.det := by
    have h : ((optionEquivLeft ℤ τ : MvPolynomial (Option τ) ℤ →+* Polynomial (MvPolynomial τ ℤ))).mapMatrix A =
        Matrix.charmatrix M := by
      ext i j : 1
      exact (optionEquivLeft ℤ τ).apply_symm_apply (Matrix.charmatrix M i j)
    rw [Matrix.charpoly, ← h, ← RingHom.map_det]
    rfl
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ w661807 (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, w151104]
      split_ifs <;> simp
    rw [h]
    exact w121723 s (i = j) (M i j) (hM i j)
  obtain ⟨hdegAux, hnorm⟩ := w561071 A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (hdegAux.trans (by nlinarith))
  · rw [hA]
    exact (w657289 _ _).trans (hnorm.trans (w481262 N s))

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M20268 -/
section

end

/- P.M38784 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private lemma w440158 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 1 ≤ G b := by
  have h1 : b + 1 ≤ (b + 2) ^ (b + 2) :=
    calc b + 1 ≤ b + 2 := by omega
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact h1.trans (hG.2 b)

private lemma w586498Aux38784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506Aux38784 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498Aux38784 h hb, he⟩

private lemma w590140 {E : w198150} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g')
    (hw : E.FamA g w) : E.FamA g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => w968506Aux38784 h (hw.2.2 l)⟩

private lemma w633641 {ι : Type} (s : ι →₀ ℕ) (i : ι) : s i ≤ s.sum fun _ e => e := by
  classical
  by_cases h : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact Nat.zero_le _

private lemma w522420 {σ : Type} (s : σ →₀ ℕ) (e : ℤ) (g : ℕ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : BddDegA g (monomial s e) := by
  classical
  refine ⟨(totalDegree_monomial_le s e).trans hs, ?_⟩
  calc ∑ a ∈ (monomial s e).support, ((monomial s e).coeff a).natAbs
      ≤ ∑ a ∈ ({s} : Finset (σ →₀ ℕ)), ((monomial s e).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = e.natAbs := by simp
    _ ≤ 2 ^ g := he.trans Nat.one_le_two_pow

private lemma w648163 {G : ℕ → ℕ} (hR : v801307 G) (E : w198150) {g : ℕ} {κ : Type} (w : κ → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (s : κ →₀ ℕ) (e : ℤ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : w854558 (G g) E.y (aeval w (monomial s e)) := by
  refine (hR E g κ).1 w _ hw ⟨monomial s e, 1, w522420 s e g hs he, ?_, by simp, by simp⟩
  simpa using w522420 (0 : κ →₀ ℕ) 1 g (by simp) (by simp)

private lemma w152765 {σ τ R : Type} [CommRing R] (F : σ → MvPolynomial τ R)
    (hF : ∀ i, (F i).totalDegree ≤ 1) (P : MvPolynomial σ R) : (bind₁ F P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hs))
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hF i))

private lemma w955726 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f P)

private lemma w101122 {A K : Type} [Field A] [Field K] [Algebra A K] {ι κ : Type} (z : ι → K)
    (u : κ → K) (x : K) (hz : ∀ i, IsIntegral (Algebra.adjoin A (Set.range u)) (z i))
    (hx : IsIntegral (Algebra.adjoin A (Set.range z)) x) : IsIntegral (Algebra.adjoin A (Set.range u)) x := by
  let R := Algebra.adjoin A (Set.range u)
  let S := Algebra.adjoin R (Set.range z)
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hz i)
  have hle : ∀ t ∈ Algebra.adjoin A (Set.range z), t ∈ S := fun t ht =>
    (Algebra.adjoin_le (s := Set.range z) (S := S.restrictScalars A) Algebra.subset_adjoin) ht
  let φ : Algebra.adjoin A (Set.range z) →+* S :=
    { toFun := fun t => ⟨t.1, hle t.1 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hxS : IsIntegral S x := by
    obtain ⟨p, hp, he⟩ := hx
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact he
  exact isIntegral_trans (R := R) (A := S) x hxS

private lemma w526819 {K : Type} [Field K] [CharZero K] {γ κ : Type} (A : IntermediateField ℚ K) (c : γ → K)
    (hCNotMemAdjoin : ∀ i, c i ∈ A) (v : κ → K) (P : MvPolynomial (γ ⊕ κ) ℤ) (he : aeval (Sum.elim c v) P = 0) (i0 : κ)
    (hd : aeval (Sum.elim c v) (pderiv (.inr i0) P) ≠ 0) :
    ∃ Q : MvPolynomial κ A, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ aeval v Q = 0 := by
  classical
  let F : γ ⊕ κ → MvPolynomial κ A := Sum.elim (fun i => C ⟨c i, hCNotMemAdjoin i⟩) X
  let φ : MvPolynomial (γ ⊕ κ) ℤ → MvPolynomial κ A := fun R => bind₁ F (map (algebraMap ℤ A) R)
  have htRank : ∀ R, aeval v (φ R) = aeval (Sum.elim c v) R := by
    intro R
    simp only [φ]
    have hF : (fun s => aeval v (F s)) = Sum.elim c v := by
      funext s
      cases s <;> simp [F]
    rw [aeval_bind₁, aeval_map_algebraMap, hF]
  have hpd : ∀ R, pderiv i0 (φ R) = φ (pderiv (.inr i0) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [φ, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p n hp =>
      simp only [φ, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at hp ⊢
      rw [hp]
      cases n with
      | inl j => simp [F, pderiv_X]
      | inr j => by_cases h : j = i0 <;> simp [F, pderiv_X, h]
  refine ⟨φ P, fun h0 => hd ?_, ?_, by rw [htRank, he]⟩
  · rw [← htRank, ← hpd, h0, map_zero, map_zero]
  · refine (w152765 F ?_ _).trans (w955726 _ _)
    rintro (i | i)
    · simp [F]
    · simp [F]

private def eeA {ι : Type} [Fintype ι] {D : ℕ} (β : ι → Fin (D + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)

private lemma inj21 {ι : Type} [Fintype ι] {D : ℕ} : Function.Injective (eeA (ι := ι) (D := D)) := by
  intro β β' h
  funext i
  exact Fin.ext (by simpa [eeA] using DFunLike.congr_fun h i)

private def mono {K : Type} [CommRing K] {ι : Type} [Fintype ι] (x : K) (z : ι → K) (N D : ℕ) :
    Fin N × (ι → Fin (D + 1)) → K :=
  fun p => x ^ (p.1 : ℕ) * ∏ i, z i ^ (p.2 i : ℕ)

private lemma w059617 {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι]
    (z : ι → K) (x : K) (N D : ℕ) (q : MvPolynomial ι A) (hq : q.totalDegree ≤ D) (j : Fin N) :
    aeval z q * x ^ (j : ℕ) ∈ Submodule.span A (Set.range (mono x z N D)) := by
  classical
  rw [q.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsi : ∀ i, s i < D + 1 := fun i => Nat.lt_succ_of_le ((w633641 s i).trans ((le_totalDegree hs).trans hq))
  have : aeval z (monomial s (q.coeff s)) * x ^ (j : ℕ) =
      q.coeff s • mono x z N D (j, fun i => ⟨s i, hsi i⟩) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def, mono]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)


private lemma w825070 {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι] {r : ℕ}
    (z : ι → K) (ℓ : Fin r → ι → ℤ) (x : K) (D : ℕ) (W : Polynomial (MvPolynomial (Fin r) A))
    (w939007 : W.Monic) (hWcImpl : ∀ k, (W.coeff k).totalDegree ≤ D)
    (w179694 : W.eval₂ (aeval fun k => ∑ i, (ℓ k i : K) * z i).toRingHom x = 0) :
    -x ^ W.natDegree ∈ Submodule.span A (Set.range (mono x z W.natDegree D)) := by
  classical
  let L : Fin r → MvPolynomial ι A := fun k => ∑ i, C (ℓ k i : A) * X i
  have hL : ∀ k, (L k).totalDegree ≤ 1 := fun k =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add])))
  have w917961 : (fun k => aeval z (L k)) = fun k => ∑ i, (ℓ k i : K) * z i := by
    funext k
    simp [L]
  have h2 : ∑ i ∈ Finset.range W.natDegree, aeval (fun k => ∑ i, (ℓ k i : K) * z i) (W.coeff i) * x ^ i +
      x ^ W.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w939007.coeff_natDegree] at w179694
    simpa using w179694
  have hsum : -x ^ W.natDegree = ∑ j : Fin W.natDegree, aeval z (bind₁ L (W.coeff j)) * x ^ (j : ℕ) := by
    rw [← Finset.sum_range (fun j => aeval z (bind₁ L (W.coeff j)) * x ^ j)]
    simp only [aeval_bind₁, w917961]
    linear_combination (-1 : K) * h2
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    w059617 z x _ D _ ((w152765 L hL _).trans (hWcImpl j)) j

section Relation
variable {A : Type} [Field A] {ι : Type} [Fintype ι] [DecidableEq ι] {N D : ℕ} (a : Fin N × (ι → Fin (D + 1)) → A)

private def w171812 (j : Fin N) : MvPolynomial ι A :=
  ∑ β, monomial (eeA β) (a (j, β))

private def w252928 : Polynomial (MvPolynomial ι A) :=
  Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (w171812 a j) * Polynomial.X ^ (j : ℕ)

private lemma w926064 : (w252928 a).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private lemma w235139 : (w252928 a).natDegree = N := by
  rw [w252928, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt _

private lemma w913562 (k : ℕ) :
    (w252928 a).coeff k = if h : k < N then w171812 a ⟨k, h⟩ else if k = N then 1 else 0 := by
  simp only [w252928, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : k < N
  · have hk : k ≠ N := by omega
    simp only [h1, hk, ↓reduceDIte, ↓reduceIte, zero_add]
    rw [Fintype.sum_eq_single ⟨k, h1⟩ fun j hj => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
  · have hz : ∀ j : Fin N, (if k = (j : ℕ) then w171812 a j else 0) = 0 := fun j => by
      have := j.isLt
      simp only [ite_eq_right_iff]
      intro h
      omega
    simp only [h1, ↓reduceDIte, hz, Finset.sum_const_zero, add_zero]

private lemma w718938 (j : Fin N) : (w171812 a j).totalDegree ≤ Fintype.card ι * D := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc ∑ i, id (eeA β i) = ∑ i, (β i : ℕ) := by simp [eeA]
    _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (β i).isLt
    _ = Fintype.card ι * D := by simp

private lemma w903979 (j : Fin N) (s : ι →₀ ℕ) :
    (w171812 a j).coeff s = 0 ∨ ∃ p, (w171812 a j).coeff s = a p := by
  classical
  simp only [w171812, coeff_sum, coeff_monomial]
  by_cases h : ∃ β : ι → Fin (D + 1), eeA β = s
  · obtain ⟨β, rfl⟩ := h
    refine Or.inr ⟨(j, β), ?_⟩
    rw [Fintype.sum_eq_single β fun β' hβ' => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (inj21 h) hβ'
  · refine Or.inl (Finset.sum_eq_zero fun β _ => ?_)
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd ⟨β, h'⟩ h

private lemma w005442 (k : ℕ) (s : ι →₀ ℕ) :
    ((w252928 a).coeff k).coeff s = 0 ∨ ((w252928 a).coeff k).coeff s = 1 ∨
      ∃ p, ((w252928 a).coeff k).coeff s = a p := by
  classical
  rw [w913562]
  split_ifs with h1 h2
  · rcases w903979 a _ s with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [coeff_one]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · exact Or.inl (by simp)

private lemma w836669 (k : ℕ) :
    ((w252928 a).coeff k).totalDegree ≤ Fintype.card ι * D := by
  rw [w913562]
  split_ifs
  · exact w718938 a _
  · simp
  · simp

private lemma w759263 {K : Type} [Field K] [Algebra A K] (z : ι → K) (x : K)
    (h : -x ^ N = ∑ p, algebraMap A K (a p) * mono x z N D p) :
    (w252928 a).eval₂ (aeval z).toRingHom x = 0 := by
  have hc : ∀ j, aeval z (w171812 a j) = ∑ β, algebraMap A K (a (j, β)) * ∏ i, z i ^ (β i : ℕ) := by
    intro j
    simp [w171812, aeval_monomial, eeA, Finsupp.prod_fintype]
  have hs : ∑ j : Fin N, aeval z (w171812 a j) * x ^ (j : ℕ) = -x ^ N := by
    rw [h, Fintype.sum_prod_type]
    simp only [hc, Finset.sum_mul, mono]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [w252928, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hs]
  ring

end Relation

private theorem w639035 {G : ℕ → ℕ} (hG : ValH G) (w682920 : w234781) (hR : v801307 G)
    (w886360 : w016549 G) (hS : Span G) (hN : w068381 G) (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K) (hc : E.FamA g c) (hz : E.FamA g z)
    (hx : w854558 g E.y x) (hxi : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x) :
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G (G (G (G (G (G g))))) ∧
      (∀ k, (W.coeff k).totalDegree ≤ G (G (G (G (G (G g))))) ∧
        ∀ a, w854558 (G (G (G (G (G (G g)))))) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0 := by
  classical
  have hidAux := w440158 hG
  obtain ⟨r, ℓ, hu, hind, hint⟩ := hN E g γ ι c z hc hz
  have hxu := w101122 z _ x hint hxi
  have h1 := hidAux g
  have h2 := hidAux (G g)
  have h3 := hidAux (G (G g))
  have hw1 : E.FamA (G (G g)) (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · have := hu.2.1
      simp only [Fintype.card_option, Fintype.card_fin] at this ⊢
      omega
    · rintro (_ | k)
      · exact w968506Aux38784 (by omega) hx
      · exact w968506Aux38784 (by omega) (hu.2.2 k)
  have hDepPos_3 : ¬ AlgebraicIndependent (gen c)
      (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) :=
    fun h => (AlgebraicIndependent.option_iff.1 h).2 hxu.isAlgebraic
  obtain ⟨P, hPb, hPe, i0, w513159⟩ :=
    w886360 E (G (G g)) γ (Option (Fin r)) c _ (w590140 (by omega) hc) hw1 hDepPos_3
  obtain ⟨Q, hAevalGtElim, w308868, hQe⟩ := w526819 (gen c) c
    (fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) _ P hPe i0 w513159
  obtain ⟨W, w939007, w041106, hWcImpl, w179694⟩ :=
    w682920 (gen c) E.K (Fin r) _ x (G (G (G g))) Q hind hxu hAevalGtElim (w308868.trans hPb.1) hQe
  have hmem := w825070 z ℓ x _ W w939007 hWcImpl w179694
  set D := G (G (G g))
  set N := W.natDegree
  have w003901 : g ≤ D := by omega
  have hcard := hz.2.1
  have h4 := hidAux D
  have h5 := hidAux (G D)
  have h6Aux := hidAux (G (G D))
  have hD2Aux : (D + 2) ^ (D + 2) ≤ G D := hG.2 D
  have hsq : (D + 2) * (D + 2) ≤ (D + 2) ^ (D + 2) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : Fintype.card ι * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
  have hDD : D + D * D ≤ (D + 2) * (D + 2) := by nlinarith
  have hdegAux : N + Fintype.card ι * D ≤ G D :=
    calc N + Fintype.card ι * D ≤ D + D * D := Nat.add_le_add w041106 hm
      _ ≤ (D + 2) * (D + 2) := hDD
      _ ≤ (D + 2) ^ (D + 2) := hsq
      _ ≤ G D := hD2Aux
  have hw : ∀ l, w854558 (G D) E.y ((fun o : Option ι => o.elim x z) l) := by
    rintro (_ | i)
    · exact w968506Aux38784 (by omega) hx
    · exact w968506Aux38784 (by omega) (hz.2.2 i)
  have hmono : ∀ p, w854558 (G (G D)) E.y (mono x z N D p) := by
    intro p
    have hβ : ∑ i, (p.2 i : ℕ) ≤ Fintype.card ι * D :=
      calc ∑ i, (p.2 i : ℕ) ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (p.2 i).isLt
        _ = Fintype.card ι * D := by simp
    have hp1 := p.1.isLt
    have hs : ((Finsupp.equivFunOnFinite.symm fun o : Option ι => o.elim (p.1 : ℕ) fun i => (p.2 i : ℕ)).sum
        fun _ k => k) ≤ G D := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Option.elim_none, Option.elim_some]
      omega
    have := w648163 hR E _ hw _ 1 hs (by simp)
    convert this using 1
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [mono, Fintype.prod_option]
  have hneg : w854558 (G (G D)) E.y (-x ^ N) := by
    have := w648163 hR E _ hw (Finsupp.single none N) (-1) (by simp; omega) (by simp)
    convert this using 1
    simp [aeval_monomial]
  have hfam : E.FamA (G (G D)) (mono x z N D) := by
    refine ⟨by have := hc.1; omega, ?_, hmono⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hpowA : (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have : N * (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 2) := by
      rw [show D + 2 = D + 1 + 1 by rfl, pow_succ']
      exact Nat.mul_le_mul (by omega) hpowA
    omega
  obtain ⟨a, ha, hsum⟩ := hS E (G (G D)) γ (Fin N × (ι → Fin (D + 1))) c (mono x z N D) (-x ^ N)
    (w590140 (by omega) hc) hfam hneg hmem
  let a' : Fin N × (ι → Fin (D + 1)) → gen c := fun p => ⟨a p, (ha p).1⟩
  refine ⟨w252928 a', w926064 a', ?_, fun k => ⟨?_, fun s => ?_⟩, w759263 a' z x hsum⟩
  · rw [w235139]
    omega
  · refine (w836669 a' k).trans (hm.trans ?_)
    have : D * D ≤ G D := le_trans (by nlinarith) (hsq.trans hD2Aux)
    omega
  · have hcst : ∀ e : ℤ, e.natAbs ≤ 1 → w854558 (G (G (G D))) E.y (e : E.K) := fun e he => by
      simpa using w648163 hR E (g := G (G D)) (fun t : Empty => t.elim) (fun t => t.elim) 0 e
        (by simp) he
    rcases w005442 a' k s with h | h | ⟨p, h⟩
    · rw [h]
      simpa using hcst 0 (by simp)
    · rw [h]
      simpa using hcst 1 (by simp)
    · rw [h]
      exact (ha p).2

theorem w172511 : w985652 := by
  intro G G' hL w682920 hR w886360 hS hN E g γ ι _ _ c z x hc hz hx hxi
  obtain ⟨W, w939007, w041106, hWcImpl, w179694⟩ := w639035 hL.1 w682920 hR w886360 hS hN E g γ ι c z x hc hz hx hxi
  have hle : G (G (G (G (G (G g))))) ≤ G' g := by
    refine le_trans ?_ (hL.2 g)
    have hidAux : id ≤ G := fun b => (Nat.le_succ b).trans (w440158 hL.1 b)
    exact Function.monotone_iterate_of_id_le hidAux (show 6 ≤ 99 by norm_num) g
  exact ⟨W, w939007, w041106.trans hle, fun k => ⟨(hWcImpl k).1.trans hle, fun a => w968506Aux38784 hle ((hWcImpl k).2 a)⟩, w179694⟩

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M50987 -/
section
noncomputable section
open MvPolynomial

namespace Arithmetic.V.w618655.CardAbs
namespace w068381

theorem w321573 {σ F : Type*} [CommSemiring F] {Q : MvPolynomial σ F}
    (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  classical
  have hNeA : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
  obtain ⟨α, hα, hdegAux⟩ := Finset.exists_mem_eq_sup Q.support hNeA (fun s => s.sum fun _ e => e)
  intro h
  have := congrArg (fun p : MvPolynomial σ F => p.coeff α) h
  have hd : α.degree = Q.totalDegree := by rw [totalDegree, hdegAux]; rfl
  simp [coeff_homogeneousComponent, hd] at this
  exact (mem_support_iff.mp hα) this

theorem w302445 {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α i) (hf i))).trans ?_)
  exact le_totalDegree hα

theorem w736995 {R σ : Type*} [CommSemiring R] (v : σ → Polynomial R) (hvAux : ∀ i, (v i).natDegree ≤ 1)
    (s : Finset σ) (e : σ → ℕ) :
    (∏ i ∈ s, v i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, v i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (v i).coeff 1 ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (v a ^ e a).natDegree ≤ e a := by
      simpa using Polynomial.natDegree_pow_le_of_le (e a) (hvAux a)
    have h2 : (v a ^ e a).coeff (e a) = (v a).coeff 1 ^ e a := by
      simpa using Polynomial.coeff_pow_of_natDegree_le (m := e a) (hvAux a)
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1), by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, ih.2, h2]⟩

theorem w191003 {F R σ : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R] (v : σ → Polynomial R)
    (hvAux : ∀ i, (v i).natDegree ≤ 1) (Q : MvPolynomial σ F) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval v Q).coeff d = aeval (fun i => (v i).coeff 1) (homogeneousComponent d Q) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [aeval_monomial, aeval_monomial, Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  have hdegAux : α.degree ≤ d := (le_totalDegree hα).trans hd
  obtain ⟨h1, h2⟩ := w736995 v hvAux α.support α
  have hsum : ∑ i ∈ α.support, α i = α.degree := rfl
  split_ifs with h
  · rw [Finsupp.prod, ← h, ← hsum, h2]
    rfl
  · rw [Finsupp.prod, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [hsum] at h1
    omega

theorem w021125 {γ ι F : Type*} [CommRing F] (a : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) (j : ι) :
    pderiv j (aeval (Sum.elim (fun k => C (a k)) X) P : MvPolynomial ι F) =
      aeval (Sum.elim (fun k => C (a k)) X) (pderiv (Sum.inr j) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rcases s with k | l
    · simp [hp]
    · simp [hp, pderiv_X, Pi.single_apply]
      split_ifs <;> simp

theorem addLeReal {F σ : Type*} [Field F] [CharZero F] [Finite σ] {H : MvPolynomial σ F} (hH : H ≠ 0) {D : ℕ}
    (hD : H.totalDegree ≤ D) : ∃ u : σ → ℕ, (∀ i, 1 ≤ u i ∧ u i ≤ D + 1) ∧ eval (fun i => (u i : F)) H ≠ 0 := by
  classical
  by_contra hNeA
  push Not at hNeA
  apply hH
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.Icc 1 (D + 1)).image (Nat.cast : ℕ → F))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    have := (degreeOf_le_totalDegree H i).trans hD
    omega
  · choose u hu w960908 using fun i => Finset.mem_image.mp (hx i)
    have : x = fun i => (u i : F) := funext fun i => (w960908 i).symm
    subst this
    exact hNeA u fun i => Finset.mem_Icc.mp (hu i)

theorem w707222 {F K : Type*} [Field F] [Field K] [Algebra F K] (R : Subalgebra F K) (s : Set K)
    (hs : ∀ a ∈ s, IsIntegral R a) {x : K} (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral R x := by
  let T := integralClosure R K
  have hle : Algebra.adjoin F s ≤ T.restrictScalars F :=
    Algebra.adjoin_le fun a ha => (mem_integralClosure_iff R K).mpr (hs a ha)
  let φ : Algebra.adjoin F s →+* T :=
    { toFun := fun b => ⟨b, hle b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpx⟩ := hx
  have hT : IsIntegral T x := ⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans x hT

theorem w737085 {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] {m : ℕ}
    (w : Fin (m + 1) → K) (Q : MvPolynomial (Fin (m + 1)) F) (hQ : Q ≠ 0) (hAevalEqZero_2 : aeval w Q = 0) {D : ℕ}
    (hD : Q.totalDegree ≤ D) : ∃ u : Fin (m + 1) → ℕ, (∀ i, 1 ≤ u i ∧ u i ≤ D + 1) ∧
      IsIntegral (Algebra.adjoin F (Set.range fun j : Fin m =>
        (u (Fin.last m) : K) * w j.castSucc - (u j.castSucc : K) * w (Fin.last m)))
        ((u (Fin.last m) : K)⁻¹ * w (Fin.last m)) := by
  classical
  have hH := w321573 hQ
  have w830699 : (homogeneousComponent Q.totalDegree Q).totalDegree ≤ D := by
    rw [(homogeneousComponent_isHomogeneous _ Q).totalDegree hH]
    exact hD
  obtain ⟨u, hu, hNeA⟩ := addLeReal hH w830699
  refine ⟨u, hu, ?_⟩
  set S := Algebra.adjoin F (Set.range fun j : Fin m =>
    (u (Fin.last m) : K) * w j.castSucc - (u j.castSucc : K) * w (Fin.last m))
  have ht : (u (Fin.last m) : K) ≠ 0 := by
    have := (hu (Fin.last m)).1
    exact_mod_cast (by omega : u (Fin.last m) ≠ 0)
  let z : Fin m → S := fun j => ((u (Fin.last m) : F)⁻¹) • ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : Fin (m + 1) → Polynomial S := Fin.lastCases
    (Polynomial.C (algebraMap F S (u (Fin.last m))) * Polynomial.X)
    fun j => Polynomial.C (z j) + Polynomial.C (algebraMap F S (u j.castSucc)) * Polynomial.X
  have hvAux : ∀ i, (v i).natDegree ≤ 1 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [v, Fin.lastCases_last]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    | cast j =>
      simp only [v, Fin.lastCases_castSucc]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hv1 : (fun i => (v i).coeff 1) = fun i => algebraMap F S (u i : F) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [v]
    | cast j => simp [v]
  set x : K := (u (Fin.last m) : K)⁻¹ * w (Fin.last m)
  have hvx : (fun i => Polynomial.aeval x (v i)) = w := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp [v, x]
      field_simp
    | cast j =>
      simp [v, x, z, Algebra.smul_def]
      field_simp
      ring
  have hp0 : Polynomial.aeval x (aeval v Q) = 0 := by
    have := MvPolynomial.comp_aeval_apply (R := F) v ((Polynomial.aeval x).restrictScalars F) Q
    simp only [AlgHom.coe_restrictScalars'] at this
    rw [this, hvx, hAevalEqZero_2]
  have hdegAux : (aeval v Q).natDegree ≤ Q.totalDegree := by
    rw [← MvPolynomial.aeval_map_algebraMap (A := S)]
    have hm : (map (algebraMap F S) Q).totalDegree ≤ Q.totalDegree := Finset.sup_mono (support_map_subset _ _)
    have h := MvPolynomial.aeval_natDegree_le (map (algebraMap F S) Q) hm v hvAux
    rwa [mul_one] at h
  have hcoeff : (aeval v Q).coeff Q.totalDegree =
      algebraMap F S (eval (fun i => (u i : F)) (homogeneousComponent Q.totalDegree Q)) := by
    rw [w191003 v hvAux Q le_rfl, hv1, ← MvPolynomial.coe_aeval_eq_eval]
    exact (MvPolynomial.comp_aeval_apply (R := F) (fun i => (u i : F)) (Algebra.ofId F S) _).symm
  set e := eval (fun i => (u i : F)) (homogeneousComponent Q.totalDegree Q)
  refine ⟨Polynomial.C (algebraMap F S e⁻¹) * aeval v Q, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
      (Polynomial.natDegree_C_mul_le _ _ |>.trans hdegAux) ?_
    rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hNeA, map_one]
  · rw [← Polynomial.aeval_def, map_mul, hp0, mul_zero]

variable {G : ℕ → ℕ}

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem w590140 (E : w198150) {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.FamA g w) :
    E.FamA g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => w968506 h (hw.2.2 l)⟩

theorem w162517 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w324033 (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => w162517 hG b) hij b

theorem w513940 (hG : ValH G) (hA : w353828 G) (E : w198150) {h : ℕ} {a b : E.K} (ha : w854558 h E.y a)
    (hb : w854558 h E.y b) {t s : ℕ} (ht : t ≤ 2 ^ G h) (hs : s ≤ 2 ^ G h) :
    w854558 (G^[4] h) E.y ((t : E.K) * a - (s : E.K) * b) := by
  have h1 := w162517 hG h
  have h2 := h1.trans (w162517 hG (G h))
  have hab := hA E (G h) _ _ (w968506 h1 ha) (w968506 h1 hb)
  have addBd2 := hab.2.2.2.2.2 (t : ℤ) (by simpa using ht)
  have cs := hab.2.2.2.2.2 (-(s : ℤ)) (by simpa using hs)
  have p1 := (hA E (G (G h)) _ _ addBd2 (w968506 h2 ha)).2.1
  have p2 := (hA E (G (G h)) _ _ cs (w968506 h2 hb)).2.1
  have hsum := (hA E (G (G (G h))) _ _ p1 p2).1
  have heq : ((t : ℤ) : E.K) * a + ((-(s : ℤ) : ℤ) : E.K) * b = (t : E.K) * a - (s : E.K) * b := by
    push_cast
    ring
  rw [heq] at hsum
  exact hsum

theorem w820226 (E : w198150) {γ : Type} (c : γ → E.K) {m h h' : ℕ} (hh : h ≤ h') (w : Fin m → E.K)
    (hw : ∀ j, w854558 h E.y (w j)) (hi : AlgebraicIndependent (gen c) w) :
    ∃ (r : ℕ) (ℓ : Fin r → Fin m → ℤ), r ≤ m ∧ (∀ k, w854558 h' E.y (∑ j, ℓ k j * w j)) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ j, ℓ k j * w j) ∧
      ∀ j, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ j, ℓ k j * w j)) (w j) := by
  classical
  have hk : ∀ k, ∑ j, ((if k = j then 1 else 0 : ℤ) : E.K) * w j = w k := by
    intro k
    simp
  refine ⟨m, fun k j => if k = j then 1 else 0, le_rfl, ?_⟩
  beta_reduce
  have hf : (fun k => ∑ j, ((if k = j then 1 else 0 : ℤ) : E.K) * w j) = w := funext hk
  rw [hf]
  simp only [hk]
  exact ⟨fun k => w968506 hh (hw k), hi, fun j =>
    isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range w)) (x := ⟨w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)⟩

theorem mvPNeEval3 (hG : ValH G) (hA : w353828 G) (hD : w016549 G) (E : w198150) {γ : Type} [Fintype γ]
    (c : γ → E.K) : ∀ (m h : ℕ) (w : Fin m → E.K), E.FamA h c → m ≤ h → (∀ j, w854558 h E.y (w j)) →
      ∃ (r : ℕ) (ℓ : Fin r → Fin m → ℤ), r ≤ m ∧ (∀ k, w854558 (G^[4 * m] h) E.y (∑ j, ℓ k j * w j)) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ j, ℓ k j * w j) ∧
        ∀ j, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ j, ℓ k j * w j)) (w j) := by
  classical
  intro m
  induction m with
  | zero =>
    intro h w _ _ hw
    exact w820226 E c le_rfl w hw algebraicIndependent_empty_type
  | succ m ih =>
    intro h w hc hm hw
    by_cases hi : AlgebraicIndependent (gen c) w
    · exact w820226 E c (w324033 hG (Nat.zero_le _) h) w hw hi
    obtain ⟨P, hPb, hP0, i, hPi⟩ := hD E h γ (Fin (m + 1)) c w hc ⟨hc.1, by simpa using hm, hw⟩ hi
    let a : γ → gen c := fun k => ⟨c k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
    have htRank : ∀ P' : MvPolynomial (γ ⊕ Fin (m + 1)) ℤ,
        aeval w (aeval (Sum.elim (fun k => C (a k)) X) P' : MvPolynomial (Fin (m + 1)) (gen c)) =
          aeval (Sum.elim c w) P' := by
      intro P'
      have := MvPolynomial.comp_aeval_apply (R := ℤ) (Sum.elim (fun k => C (a k)) X)
        ((aeval w).restrictScalars ℤ) P'
      simp only [AlgHom.coe_restrictScalars'] at this
      rw [this]
      congr 2
      funext s
      cases s <;> simp [a]
    set Q : MvPolynomial (Fin (m + 1)) (gen c) := aeval (Sum.elim (fun k => C (a k)) X) P with hQEqAdd
    have hAevalEqZero_2 : aeval w Q = 0 := by rw [htRank, hP0]
    have hQ : Q ≠ 0 := by
      intro h0
      apply hPi
      rw [← htRank, ← w021125, ← hQEqAdd, h0, map_zero, map_zero]
    have w308868 : Q.totalDegree ≤ G h :=
      (w302445 _ (fun s => by cases s <;> simp) P).trans hPb.1
    obtain ⟨u, hu, hint⟩ := w737085 w Q hQ hAevalEqZero_2 w308868
    set t := u (Fin.last m)
    let w' : Fin m → E.K := fun j => (t : E.K) * w j.castSucc - (u j.castSucc : E.K) * w (Fin.last m)
    have h2 : G h + 1 ≤ 2 ^ G h := Nat.lt_two_pow_self
    have hw' : ∀ j, w854558 (G^[4] h) E.y (w' j) := fun j =>
      w513940 hG hA E (hw _) (hw _) ((hu _).2.trans h2) ((hu _).2.trans h2)
    have h4 : h ≤ G^[4] h := w324033 hG (Nat.zero_le 4) h
    obtain ⟨r, hMap_8, hr, htLeRk, hind, hint'⟩ := ih (G^[4] h) w' (w590140 E h4 hc) (by omega) hw'
    let ℓ : Fin r → Fin (m + 1) → ℤ := fun k =>
      Fin.lastCases (-(∑ j, hMap_8 k j * (u j.castSucc : ℤ))) fun j => hMap_8 k j * (t : ℤ)
    have hform : (fun k => ∑ i, (ℓ k i : E.K) * w i) = fun k => ∑ j, (hMap_8 k j : E.K) * w' j := by
      funext k
      rw [Fin.sum_univ_castSucc]
      simp only [ℓ, Fin.lastCases_castSucc, Fin.lastCases_last, w']
      push_cast
      rw [neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨r, ℓ, hr.trans (Nat.le_succ m), ?_⟩
    rw [hform]
    have hitAux : G^[4 * m] (G^[4] h) = G^[4 * (m + 1)] h := by
      rw [← Function.iterate_add_apply]
      ring_nf
    refine ⟨fun k => ?_, hind, ?_⟩
    · rw [congrFun hform k, ← hitAux]
      exact htLeRk k
    set midFrame := Algebra.adjoin (gen c) (Set.range fun k => ∑ j, (hMap_8 k j : E.K) * w' j)
    have w083233 : ∀ n : ℕ, IsIntegral midFrame (n : E.K) := fun n => by
      simpa using isIntegral_algebraMap (R := midFrame) (A := E.K) (x := (n : midFrame))
    have ht0Aux : (t : E.K) ≠ 0 := by
      have := (hu (Fin.last m)).1
      exact_mod_cast (by omega : t ≠ 0)
    have hx := w707222 midFrame _ (by rintro _ ⟨j, rfl⟩; exact hint' j) hint
    have hlast : IsIntegral midFrame (w (Fin.last m)) := by
      have := (w083233 t).mul hx
      rwa [← mul_assoc, mul_inv_cancel₀ ht0Aux, one_mul] at this
    have hinv : IsIntegral midFrame ((t : E.K)⁻¹) := by
      have := isIntegral_algebraMap (R := midFrame) (A := E.K) (x := algebraMap (gen c) midFrame ((t : gen c)⁻¹))
      simpa [← IsScalarTower.algebraMap_apply] using this
    intro i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j =>
      have := hinv.mul ((hint' j).add ((w083233 (u j.castSucc)).mul hlast))
      have heq : (t : E.K)⁻¹ * (w' j + (u j.castSucc : E.K) * w (Fin.last m)) = w j.castSucc := by
        simp only [w']
        field_simp
        ring
      rwa [heq] at this

end w068381

open w068381 in
theorem w138827 : w862428 := by
  intro G G' hJA hA hD E g γ ι _ _ c z hc hz
  classical
  have hG := hJA.1
  let e := Fintype.equivFin ι
  obtain ⟨r, ℓ, hr, htLeRk, hind, hint⟩ := mvPNeEval3 hG hA hD E c (Fintype.card ι) g (z ∘ e.symm) hc hz.2.1
    (fun j => hz.2.2 _)
  have hform : (fun k => ∑ i, ((ℓ k (e i) : ℤ) : E.K) * z i) =
      fun k => ∑ j, (ℓ k j : E.K) * (z ∘ e.symm) j := by
    funext k
    rw [← e.sum_comp]
    simp
  have hbound : G^[4 * Fintype.card ι] g ≤ G' g := by
    have h1 : 4 * Fintype.card ι ≤ G^[99] g := by
      have h4 : 4 * g ≤ G g := by
        have := hG.2 g
        have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have w832365 : G^[1] g ≤ G^[99] g := w324033 hG (by norm_num) g
      have := hz.2.1
      simp only [Function.iterate_one] at w832365
      omega
    exact (w324033 hG h1 g).trans (hJA.2 g)
  have w839725 : g ≤ G' g := (w324033 hG (Nat.zero_le _) g).trans hbound
  refine ⟨r, fun k i => ℓ k (e i), ?_⟩
  beta_reduce
  rw [hform]
  refine ⟨⟨hc.1.trans w839725, ?_, fun k => ?_⟩, hind, fun i => ?_⟩
  · simpa using hr.trans (hz.2.1.trans w839725)
  · exact w968506 hbound (htLeRk k)
  · simpa using hint (e i)

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M25546 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private lemma w586498Aux25546 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA a P) (hab : a ≤ b) :
    BddDegA b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private lemma w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma w339404 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (h : BddDegA g R) (k : ℕ) :
    BddDegA g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans h.1, le_trans ?_ h.2⟩
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := by
    intro d e hde
    ext i
    simpa using congrArg (fun m : Option σ →₀ ℕ => m (some i)) hde
  calc ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (((optionEquivLeft ℤ σ R).coeff k).coeff d).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ R).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (R.coeff m).natAbs := by
        rw [Finset.sum_image fun d _ e _ hde => hinj hde]
        simp [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hd

private lemma w599472 {σ K : Type} [CommRing K] (x : K) (y : σ → K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n with
    | none => simp [hp, optionEquivLeft_X_none]
    | some i => simp [hp, optionEquivLeft_X_some]

private lemma w499395 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hidAux : id ≤ G := fun c => by
    have h1 := hL.1.2 c
    have h2 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    show c ≤ G c
    omega
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le hidAux 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hL.2 b

theorem w382330 : w081894 := by
  intro G G' hL w890316 E g ι w T h hT hw hh hNeA
  classical
  obtain ⟨R, hR0Aux, hRb, hEvalGt⟩ :=
    (w890316 E g ι).1 w (aeval w h) hw ⟨h, 1, hh, w002415 g, by simp, by simp⟩
  set p := optionEquivLeft ℤ E.τ R with w218842
  have hp : p ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 hR0Aux
  obtain ⟨k, hk⟩ : ∃ k, k = p.natTrailingDegree := ⟨_, rfl⟩
  have hpk : p.coeff k ≠ 0 := hk ▸ mt Polynomial.trailingCoeff_eq_zero.1 hp
  obtain ⟨q, hq⟩ : Polynomial.X ^ k ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : p.coeff k = q.coeff 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨p.coeff k, hpk,
    w586498Aux25546 (w339404 hRb _) (w499395 hL g), ?_⟩
  intro F _ w' hs hw'
  have hq0Aux : q.eval₂ (aeval E.y).toRingHom (aeval w h) = 0 := by
    have h1 := hEvalGt
    rw [w599472, ← w218842, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hNeA)
  have hcomp : ∀ (L : Type) [CommRing L] (v : ι → L),
      (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom.comp (rename (R := ℤ) T).toRingHom =
        (aeval (v ∘ T)).toRingHom := by
    intro L _ v
    ext a <;> simp
  have hS : aeval w (q.eval₂ (rename T).toRingHom h) = 0 := by
    have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w).toRingHom h
    rw [hcomp, hT] at this
    exact this.trans hq0Aux
  have h2 := hs _ hS
  have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w').toRingHom h
  rw [hcomp] at this
  rw [hcoeff]
  simpa [hw', Polynomial.eval₂_at_zero] using this.symm.trans h2

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M86504 -/
section

end

/- P.M80889 -/
section

end

/- P.M15695 -/
section

end
