import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 计算坐标乘积与导子在多项式上的作用，估计可能取值的数量。 -/

/- P.M29086 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.SumAssocPolyTheory
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 由Fin构造该量。 -/
abbrev ArithFixedDegreeCarrier (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))
/-- 由MvPolynomial构造Poly。 -/
abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ ArithFixedDegreeCarrier s r φ) ℤ
/-- 由Fin构造该量。 -/
abbrev ArithFixedDegreeCarrier_2 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit
variable {s r : ℕ} {φ γ : Type}
/-- 取coordA为X (.inr (.inl l))。 -/
def coordA (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
/-- 取polyAux为X (.inr (.inr (.inl (l, k))))。 -/
def polyAux (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
/-- 由inr构造valE2。 -/
def valE2 (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
/-- 按条件分段定义size。 -/
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
/-- 按条件分段定义coordinateMatrixEntry。 -/
def coordinateMatrixEntry (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
/-- 按条件分段定义radial。 -/
def radial (P : ShapeKind s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0
/-- 组合各分量定义polyAux_6。 -/
def polyAux_6 : IterateClass s r φ (Poly γ s r φ) :=
  ⟨coordA, polyAux, valE2, size, 0, 0, 0, coordinateMatrixEntry, 0⟩
/-- 由P.fldE构造polyAux_7。 -/
def polyAux_7 (P : ShapeKind s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.fldE (polyAux_6 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det
/-- 逐点定义matrixMvPoly_7。 -/
def matrixMvPoly_7 (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (matrixDependent fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))
/-- 逐点定义polyAux_4。 -/
def polyAux_4 (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) : ArithFixedDegreeCarrier_2 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim coordA <| Sum.elim valE2 <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => polyAux_7 P j) <| Sum.elim (fun q => coordinateMatrixEntry q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => matrixMvPoly_7 𝓛
/-- 取stageMultiplicity为3 * (g + 2) ^ 2。 -/
def stageMultiplicity (g : ℕ) : ℕ := 3 * (g + 2) ^ 2
/-- 以乘积定义polynomialMvPoly_5。 -/
def polynomialMvPoly_5 [Fintype φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, polyAux_4 P 𝓛 i ^ stageMultiplicity g
/-- 以乘积定义basicOpenEqPresheaf。 -/
def basicOpenEqPresheaf [Fintype φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ) (k : ArithFixedDegreeCarrier_2 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, polyAux_4 P 𝓛 i ^ (stageMultiplicity g - k i)
/-- 给出DecidableEq的实例。 -/
instance instDecidableEqAux_2 [DecidableEq φ] : DecidableEq (ArithFixedDegreeCarrier_2 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))
/-- 给出DecidableEq的实例。 -/
instance instDecidableEqAux [DecidableEq φ] : DecidableEq (ArithFixedDegreeCarrier s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))
section ArithCarrier_6
variable [DecidableEq φ]
/-- 按条件分段定义derEqSeries。 -/
def derEqSeries (i : ArithFixedDegreeCarrier_2 s r φ) (n : ℕ) : ArithFixedDegreeCarrier_2 s r φ → ℕ := fun i' => if i' = i then n else 0
/-- 取inrInl_6为.inr (.inl a)。 -/
def inrInl_6 (a : Bool) : ArithFixedDegreeCarrier_2 s r φ := .inr (.inl a)
/-- 取inrInl_17为.inr (.inr (.inl ()))。 -/
def inrInl_17 : ArithFixedDegreeCarrier_2 s r φ := .inr (.inr (.inl ()))
/-- 取inlInr_21为.inl l。 -/
def inlInr_21 (l : Fin s ⊕ Fin r) : ArithFixedDegreeCarrier_2 s r φ := .inl l
/-- 由inr构造inrInl_16。 -/
def inrInl_16 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : ArithFixedDegreeCarrier_2 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end ArithCarrier_6
section Values
variable [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (D W T e t g : ℕ)
/-- 用幂运算定义polyAux_9。 -/
def polyAux_9 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  coordA l * valE2 (P.shape f).real ^ (-(P.shape f).e l).toNat
/-- 按条件分段定义polyAux_11。 -/
def polyAux_11 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  valE2 (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
/-- 逐点定义matrixPoly。 -/
def matrixPoly (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => valE2 (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.fldE (polyAux_6 (γ := 𝓛.γ)) j l k
/-- 逐点定义matrixPoly_2。 -/
def matrixPoly_2 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => coordinateMatrixEntry j f (i, k)
/-- 以乘积定义polyAux_13。 -/
def polyAux_13 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * radial P j f i * ∏ i', coordinateMatrixEntry j f (i', i')
/-- 以乘积定义polyAux_10。 -/
def polyAux_10 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, coordA l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      coordinateMatrixEntry j f (i, i)) ^ (T - 2 * P.y j - 1)
/-- 按条件分段定义polyAux_8。 -/
def polyAux_8 (f : φ) : Poly 𝓛.γ s r φ :=
  coordA P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
/-- 以求和定义inrInlShape_2。 -/
def inrInlShape_2 (j : Fin (s + 1)) (f : φ) : ArithFixedDegreeCarrier_2 s r φ → ℕ :=
  derEqSeries (inrInl_6 (P.shape f).real) 1 + ∑ i, derEqSeries (inrInl_16 j f i) 1
/-- 按条件分段定义inrInlShape。 -/
def inrInlShape (j : Fin (s + 1)) (f : φ) : ArithFixedDegreeCarrier_2 s r φ → ℕ :=
  derEqSeries (inrInl_6 (P.shape f).real) ((P.shape f).valuationEqOne_2 D W) +
    if (P.shape f).real then derEqSeries inrInl_17 (P.G j) else 0
/-- 逐点定义mvPolyBase。 -/
def mvPolyBase (j : Fin (s + 1)) (f : φ) : LeadCarrier s r → Poly 𝓛.γ s r φ :=
  let fr := basicOpenEqPresheaf P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (valE2 κ.real)) fun l => fr (derEqSeries (inrInl_6 κ.real) (κ.e l).toNat)
      (polyAux_9 P 𝓛 f l))
    (fun l => fr (derEqSeries (inlInr_21 l) 1 + derEqSeries (inrInl_6 κ.real) (-κ.e l).toNat)
        (polyAux_11 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (radial P j f q.2)) fun l =>
        fr (inrInlShape_2 P j f) (polyAux_13 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (coordinateMatrixEntry j f q)
/-- 逐点定义polyAux_12。 -/
def polyAux_12 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (basicOpenEqPresheaf P 𝓛 g 0 (polyAux_8 P 𝓛 e t f)) fun j =>
    basicOpenEqPresheaf P 𝓛 g (inrInlShape P D W j f) (polyAux_10 P 𝓛 D T j f)
open Classical in
/-- 以求和定义polynomialFractionRing。 -/
def polynomialFractionRing (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coordA l * polyAux l a)
/-- 逐点定义sub9。 -/
def sub9 : MvPLenD 𝓛.γ (ArithFixedDegreeCarrier s r φ) (LeadCarrier s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨polynomialMvPoly_5 P 𝓛 g, fun o f => mvPolyBase P 𝓛 g (o.getD 0) f, fun o f =>
      polyAux_12 P 𝓛 D W T e t g o f,
    polynomialFractionRing 𝓛⟩
/-- 逐点定义derivationCoord。 -/
def derivationCoord {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R) :
    IterateClass s r φ R :=
  let ev := derivationAux_2 c x
  ⟨fun l => ev (coordA l), fun l k => ev (polyAux l k), fun a => ev (valE2 a), fun a => ev (size a),
    fun f l => E * ev (mvPolyBase P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (mvPolyBase P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (mvPolyBase P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (coordinateMatrixEntry j f q), fun o f => E * ev (polyAux_12 P 𝓛 D W T e t g o f)⟩
end Values
/-- 逐点定义algHomLiftEquiv。 -/
def algHomLiftEquiv {F : Type} (z : IterateClass s r φ F) : ArithFixedDegreeCarrier s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)
end Arithmetic.FixedDegree.SumAssocPolyTheory
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 要求P.NumHt等条件同时成立。 -/
def CardCond_19 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : ShapeKind s r φ)
    (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) : Prop :=
  P.NumHt W T θ g ∧ 𝓛.CardAbs g ∧ s + r + D + W + T + e + t + card φ ≤ g
/-- 要求card的上界。 -/
def CardCond_27 : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (ArithFixedDegreeCarrier s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3
/-- 要求BddDegA。 -/
def MvPolyBddDegreeCond_9 : Prop := MvPolyBddDegreeCond → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), BddDegA b a → (∀ i, BddDegA B (F i)) →
    BddDegA (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))
/-- 要求BddDegA。 -/
def CardCondBddDegreeCond : Prop := MvPolyBddDegreeCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
    ∀ i, BddDegA (3 * (g + 2) ^ 2) (polyAux_4 P 𝓛 i)
/-- 要求BddDegA等条件同时成立。 -/
def CardCondBddDegreeCond_8 : Prop := MvPolyBddDegreeCond → MvPolyBddDegreeCond_9 → CardCondBddDegreeCond →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
    CardCond_19 D W T θ e t g P 𝓛 → BddDegA ((g + 2) ^ 20) (polynomialMvPoly_5 P 𝓛 g) ∧
      ∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)
/-- 要求Fin等条件同时成立。 -/
def CardCondBddDegreeCond_4 : Prop := MvPolyBddDegreeCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, BddDegA ((g + 2) ^ 4) (coordA (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), BddDegA ((g + 2) ^ 4) (polyAux (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, BddDegA ((g + 2) ^ 4) (valE2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, BddDegA ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        BddDegA ((g + 2) ^ 4) (coordinateMatrixEntry (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, BddDegA ((g + 2) ^ 4) (radial (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, BddDegA ((g + 2) ^ 4) (polyAux_9 P 𝓛 f l)) ∧
    (∀ f l, BddDegA ((g + 2) ^ 4) (polyAux_11 P 𝓛 f l)) ∧ ∀ f,
        BddDegA ((g + 2) ^ 4) (polyAux_8 P 𝓛 e t f)
/-- 要求BddDegA。 -/
def CardCondBddDegreeCond_2 : Prop := MvPolyBddDegreeCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
    ∀ j f l i, BddDegA ((g + 2) ^ 4) (polyAux_13 P 𝓛 j f l i)
/-- 要求BddDegA。 -/
def CardCondBddDegreeCond_5 : Prop := MvPolyBddDegreeCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
    ∀ j f, BddDegA ((g + 2) ^ 4) (polyAux_10 P 𝓛 D T j f)
/-- 要求BddDegA。 -/
def CardCondBddDegreeCond_7 : Prop := MvPolyBddDegreeCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
    ∀ i, BddDegA ((g + 2) ^ 20) (polynomialFractionRing (φ := φ) 𝓛 i)
/-- 要求BddDegA等条件同时成立。 -/
def BddDegreeValEq : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
    (∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
    (∀ a, BddDegA ((g + 2) ^ 4) (valE2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, BddDegA ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        BddDegA ((g + 2) ^ 4) (coordinateMatrixEntry (γ := 𝓛.γ) j f q)) →
    (∀ j f i, BddDegA ((g + 2) ^ 4) (radial (γ := 𝓛.γ) P j f i)) →
    (∀ f l, BddDegA ((g + 2) ^ 4) (polyAux_9 P 𝓛 f l)) →
    (∀ f l, BddDegA ((g + 2) ^ 4) (polyAux_11 P 𝓛 f l)) →
        (∀ f, BddDegA ((g + 2) ^ 4) (polyAux_8 P 𝓛 e t f)) →
    (∀ j f l i, BddDegA ((g + 2) ^ 4) (polyAux_13 P 𝓛 j f l i)) →
    (∀ j f, BddDegA ((g + 2) ^ 4) (polyAux_10 P 𝓛 D T j f)) →
    (∀ j f i, BddDegA ((g + 2) ^ 20) (mvPolyBase P 𝓛 g j f i)) ∧
      ∀ o f, BddDegA ((g + 2) ^ 20) (polyAux_12 P 𝓛 D W T e t g o f)
/-- 要求乘积恒等式。 -/
def ArithFixedDegreeCond_3 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a
/-- 要求derivationAux_2等条件同时成立。 -/
def DerivationPolyCond : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : ShapeKind s r φ) (c : γ → R)
  (x : ArithFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R), (∀ l k, z.ν l k = derivationAux_2 c x (polyAux l k)) →
    (∀ j l k, derivationAux_2 c x (P.fldE (polyAux_6 (γ := γ)) j l k) = P.fldE z j l k) ∧
      ∀ j, derivationAux_2 c x (polyAux_7 (γ := γ) P j) = ((P.fldE z j).submatrix finSumFinEquiv.symm id).det
/-- 要求求值恒等式。 -/
def EvalDerivationCond : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
  (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R),
    eval (fun l => derivationAux_2 c x (coordA l)) (matrixDependent fun i => subst c (𝓛.ρ i)) =
      derivationAux_2 c x (matrixMvPoly_7 (φ := φ) 𝓛)
/-- 要求evalEqZero_4恒等式。 -/
def DerivationCoordCond : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
  (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R), (∀ l, z.x l = derivationAux_2 c x (coordA l)) →
    (∀ l k, z.ν l k = derivationAux_2 c x (polyAux l k)) →
      ∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = derivationAux_2 c x (polynomialFractionRing (φ := φ) 𝓛 i)
/-- 要求derivationCoord恒等式。 -/
def CardCondDerivationCond : Prop := ArithFixedDegreeCond_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)
/-- 要求derivationCoord等条件同时成立。 -/
def CardCondDerivationCond_2 : Prop := ArithFixedDegreeCond_3 → DerivationPolyCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
      CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.fldE z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)
/-- 要求赋值恒等式。 -/
def CardCondDerivationCond_3 : Prop := ArithFixedDegreeCond_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
/-- 要求所需的A存在。 -/
def CardCondBddDegreeCond_3 : Prop := ArithFixedDegreeCond_3 → DerivationPolyCond → EvalDerivationCond → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
  CardCond_19 D W T θ e t g P 𝓛 →
  (∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * derivationAux_2 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := derivationCoord P 𝓛 D W T e t g c x E
    P.FieldEqSubmatrixCond z q' ∧ q' (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)))
/-- 要求所需的A存在。 -/
def CardCondBddDegreeCond_6 : Prop := ArithFixedDegreeCond_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
  (∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
  (∀ j f i, BddDegA ((g + 2) ^ 20) (mvPolyBase P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * derivationAux_2 c x A
    P.EvalEqShapeCond (derivationCoord P 𝓛 D W T e t g c x E) q
/-- 要求和式恒等式。 -/
def CardCondDerivationCond_4 : Prop := ArithFixedDegreeCond_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r), CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R),
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * derivationAux_2 c x (polyAux_12 P 𝓛 D W T e t g j f) ∧
      ∀ i, P.evalE2 z j f i = E * derivationAux_2 c x (mvPolyBase P 𝓛 g (j.getD 0) f i)
/-- 要求algHomLiftEquiv。 -/
def IterateClassCond : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : ShapeKind s r φ) (z : IterateClass s r φ F)
  (q : F → Prop), P.EvalEqShapeCond z q → ∀ l, q (algHomLiftEquiv z l)
/-- 要求derivationAux_2非零。 -/
def CardCondEvalCond_2 : Prop := DerivationPolyCond → EvalDerivationCond → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
      CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.FieldEqSubmatrixCond z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 → derivationAux_2 c (algHomLiftEquiv z) (polynomialMvPoly_5 P 𝓛 g) ≠ 0
/-- 要求ev等条件同时成立。 -/
def CardCondEvalCond : Prop := ArithFixedDegreeCond_3 → DerivationPolyCond → EvalDerivationCond → CardCondEvalCond_2 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
  CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignVec z D W T e t →
      P.FieldEqSubmatrixCond z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationAux_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPoly_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (mvPolyBase P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.evalE2 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (mvPolyBase P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.evalE2 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (mvPolyBase P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.evalE2 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (mvPolyBase P 𝓛 g j f (.inr o)) / δ = P.evalE2 z j f (.inr o)) ∧
      ∀ o, ev (polyAux_12 P 𝓛 D W T e t g o f) / δ = z.β o f
/-- 要求和式恒等式。 -/
def CardCondEvalCond_3 : Prop := ArithFixedDegreeCond_3 → DerivationPolyCond → EvalDerivationCond → CardCondEvalCond_2 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
  CardCond_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignVec z D W T e t →
      P.FieldEqSubmatrixCond z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationAux_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPoly_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (mvPolyBase P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
/-- 化简后证明该结论。 -/
theorem cardCond_15 (hcard : CardCond_27) (hfb : MvPolyBddDegreeCond_9)
    (hubAux : CardCondBddDegreeCond) (hdb : CardCondBddDegreeCond_8) (hln : CardCondBddDegreeCond_4)
    (hcnAux : CardCondBddDegreeCond_2) (hgn : CardCondBddDegreeCond_5) (depGt_2 : CardCondBddDegreeCond_7) (get2 : BddDegreeValEq)
    (hfe : ArithFixedDegreeCond_3) (hfr : DerivationPolyCond) (hje : EvalDerivationCond) (hreImpl : DerivationCoordCond)
    (hul : CardCondDerivationCond) (huf : CardCondDerivationCond_2) (hugImpl : CardCondDerivationCond_3)
    (hIdealGtElim : CardCondBddDegreeCond_3) (maxAux_112 : CardCondBddDegreeCond_6) (hunImpl : CardCondDerivationCond_4) (hfp : IterateClassCond)
    (hfd : CardCondEvalCond_2) (hfl : CardCondEvalCond) (hfc : CardCondEvalCond_3) : CardCondLenCondCond_2 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hsetAux : CardCond_19 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hValEq⟩ := hdb hL hfb hubAux s r D W T θ e t g φ P 𝓛 hsetAux
  obtain ⟨-, -, hu, hvAux, htriAux, hradAux, hloc, hinv, hend⟩ := hln hL s r D W T θ e t g φ P 𝓛 hsetAux
  obtain ⟨hNormLeX, hSphereMem⟩ := get2 s r D W T θ e t g φ P 𝓛 hValEq hu hvAux htriAux hradAux hloc hinv hend
    (hcnAux hL s r D W T θ e t g φ P 𝓛 hsetAux) (hgn hL s r D W T θ e t g φ P 𝓛 hsetAux)
  refine ⟨ArithFixedDegreeCarrier s r φ, inferInstance, sub9 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hNormLeX _ _ _, fun j f => hSphereMem _ _, depGt_2 hL s r D W T θ e t g φ P 𝓛 hsetAux⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hsetAux R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hsetAux R c x E hE
    have hCastLeEq_3 := hugImpl hfe s r D W T θ e t g φ P 𝓛 hsetAux R c x E hE
    have hu' := hIdealGtElim hfe hfr hje s r D W T θ e t g φ P 𝓛 hsetAux hValEq R c x E hE
    refine ⟨derivationCoord P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hCastLeEq_3 f j⟩⟩⟩, hu'.1, hu'.2,
      maxAux_112 hfe s r D W T θ e t g φ P 𝓛 hsetAux hValEq hNormLeX R c x E hE,
      hunImpl hfe s r D W T θ e t g φ P 𝓛 hsetAux R c x E hE,
      hreImpl s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hJA hE
    have hδ := hfd hfr hje s r D W T θ e t g φ P 𝓛 hsetAux F c z hU hJA
    have hLogGt := hfl hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetAux F c z hF hU hJA
    have hcol := hfc hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetAux F c z hF hU hJA
    refine ⟨algHomLiftEquiv z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hLogGt (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hreImpl s r φ F 𝓛 c (algHomLiftEquiv z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hLogGt (j.getD 0) f).1 o
      · exact (hLogGt (j.getD 0) f).2.1 l
      · exact (hLogGt (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hLogGt (j.getD 0) f).2.2.2.1 o
    · simp [coordA, algHomLiftEquiv, derivationAux_2]
    · simp [polyAux, algHomLiftEquiv, derivationAux_2]
end Arithmetic.FixedDegree
end
end

/- P.M67222 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam SumAssocPolyTheory
namespace CardCondDerivationCond_3
variable {s r : ℕ} {φ : Type}
/-- 化简后证明乘积恒等式。 -/
theorem powEq_21 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : ArithFixedDegreeCarrier_2 s r φ → R) (i₀ : ArithFixedDegreeCarrier_2 s r φ) (n : ℕ) :
    ∏ i, F i ^ SumAssocPolyTheory.derEqSeries i₀ n i = F i₀ ^ n := by
  simp [SumAssocPolyTheory.derEqSeries, pow_ite]
/-- 由整数约束推出赋值的上界。 -/
theorem natAbsBound_2 {ι : Type} [Fintype ι] (κ : DepTauDep ι) (D W : ℕ) :
    κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold DepTauDep.valuationEqOne_2
  generalize κ.kind = k
  fin_cases k <;> simp
  omega
/-- 逐步推得和式的上界。 -/
theorem iccBound_5 {κ : DepTauDep (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.ShiftCond W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp
/-- 由多项式不等式推出inrInlShape的上界。 -/
theorem shapeIccBoundLe [Fintype φ] [DecidableEq φ] {P : ShapeKind s r φ} {D W T θ g : ℕ}
    (hP : P.NumHt W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : ArithFixedDegreeCarrier_2 s r φ) : inrInlShape P D W j f i ≤ stageMultiplicity g := by
  obtain ⟨-, -, -, hValueNeZero_21, hG, -⟩ := hP
  have h1 := natAbsBound_2 (P.shape f) D W
  have h2 := iccBound_5 (hValueNeZero_21 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : ArithFixedDegreeCarrier_2 s r φ) n, SumAssocPolyTheory.derEqSeries i₀ n i ≤ n := fun i₀ n => by
    unfold SumAssocPolyTheory.derEqSeries
    split_ifs <;> omega
  have hk : inrInlShape P D W j f i ≤ (P.shape f).valuationEqOne_2 D W + P.G j := by
    have h5 := hs (inrInl_6 (P.shape f).real) ((P.shape f).valuationEqOne_2 D W)
    have h6Aux := hs inrInl_17 (P.G j)
    simp only [inrInlShape, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold stageMultiplicity
  nlinarith
/-- 化简后证明乘积恒等式。 -/
theorem prodEqValEq [Fintype φ] [DecidableEq φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ inrInlShape P D W j f i =
      derivationAux_2 c x (valE2 (P.shape f).real) ^ (P.shape f).valuationEqOne_2 D W *
        derivationAux_2 c x (size (P.shape f).real) ^ P.G j := by
  simp only [inrInlShape, Pi.add_apply, pow_add, Finset.prod_mul_distrib, powEq_21]
  cases (P.shape f).real
  · simp [polyAux_4, inrInl_6, size]
  · simp only [↓reduceIte, powEq_21]
    simp [polyAux_4, inrInl_6, inrInl_17, size]
end CardCondDerivationCond_3
open CardCondDerivationCond_3 in
/-- 由整数约束推出该结论。 -/
theorem mulCommMapProd : CardCondDerivationCond_3 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 hsetAux R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := hsetAux
  have hden : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [mul_comm, ← hE]
    simp [polynomialMvPoly_5, map_prod, map_pow]
  have key := hFE R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g)
    (inrInlShape P D W j f) E (derivationAux_2 c x (polyAux_10 P 𝓛 D T j f))
    (fun i => shapeIccBoundLe hP (by omega) j f i) hden
  rw [prodEqValEq] at key
  calc z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j
      = E * (derivationAux_2 c x (polyAux_10 P 𝓛 D T j f) * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^
          (stageMultiplicity g - inrInlShape P D W j f i)) * (derivationAux_2 c x (valE2 (P.shape f).real) ^
          (P.shape f).valuationEqOne_2 D W * derivationAux_2 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, derivationCoord, polyAux_12, basicOpenEqPresheaf, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = derivationAux_2 c x (polyAux_10 P 𝓛 D T j f) := key
    _ = _ := by simp [z, derivationCoord, polyAux_10, map_prod, map_pow]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace CardCondBddDegreeCond_3
variable {s r : ℕ} {φ : Type} (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegree {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : BddDegA a p) : BddDegA b p :=
  (boundedDegree_2 σ σ a b p 0).1 h hp
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegreeMvPoly {σ : Type} (v : σ) : BddDegA 1 (X v : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 v
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_2 {σ : Type} : BddDegA 1 (1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegreeMvPoly_3 {σ : Type} : BddDegA 1 (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.1
/-- 由ShapeKind.fldE推出BddDegA。 -/
private theorem boundedDegreeFieldEq (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    BddDegA 1 (P.fldE (polyAux_6 (γ := 𝓛.γ)) j l k) := by
  unfold ShapeKind.fldE
  split_ifs
  · exact boundedDegreeMvPoly _
  · exact boundedDegreeMvPoly_2
  · exact boundedDegreeMvPoly_3
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreePoly (j : ℕ) :
    BddDegA ((s + r) * (1 + (s + r))) (polyAux_7 (γ := 𝓛.γ) P j) := by
  have h := (boundedDegree_2 (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.fldE (polyAux_6 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => boundedDegreeFieldEq P 𝓛 j _ _)
  simpa [polyAux_7, Fintype.card_fin] using h
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_73 {g : ℕ} (sumAssocA : 𝓛.CardAbs g) :
    BddDegA (r * (2 * g + r)) (matrixMvPoly_7 (φ := φ) 𝓛) := by
  have hρ : ∀ i, BddDegA g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (boundedDegree_2 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (sumAssocA.2.2 i) _
  have hd : ∀ i (k : Fin r), BddDegA (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have hdetAux := (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at hdetAux
  exact (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 hdetAux _
/-- 由多项式不等式推出BddDegA。 -/
private theorem boundedDegreePoly_4 [Fintype φ] {D W T θ e t g : ℕ}
    (hsetAux : CardCond_19 D W T θ e t g P 𝓛)
    (i : ArithFixedDegreeCarrier_2 s r φ) : BddDegA ((g + 2) ^ 4) (polyAux_4 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := hsetAux.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact boundedDegree h1 (boundedDegreeMvPoly _)
  · exact boundedDegree h1 (boundedDegreeMvPoly _)
  · exact boundedDegree h1 (boundedDegreeMvPoly _)
  · refine boundedDegree ?_ (boundedDegreePoly P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show BddDegA _ (coordinateMatrixEntry j f (k, k))
    simp only [coordinateMatrixEntry, le_refl, ↓reduceIte]
    exact boundedDegree h1 (boundedDegreeMvPoly _)
  · refine boundedDegree ?_ (boundedDegree_73 𝓛 hsetAux.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega
variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R)
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEq_58 (g : ℕ) :
    derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) = ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g := by
  simp [polynomialMvPoly_5, map_prod, map_pow]
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEq_16 (g : ℕ) (k : ArithFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g k a) =
      derivationAux_2 c x a * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ (stageMultiplicity g - k i) := by
  simp [basicOpenEqPresheaf, map_mul, map_prod, map_pow]
/-- 改写后证明所需的A存在。 -/
private theorem totalDegreeEqDerivation (hFE : ArithFixedDegreeCond_3) {g : ℕ}
    (hValEq : ∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : BddDegA ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      derivationAux_2 c x a = E * derivationAux_2 c x A := by
  have hEImpl : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [← derivationEq_58, mul_comm]; exact hE
  have h := hFE R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g) 0 E
    (derivationAux_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨basicOpenEqPresheaf P 𝓛 g 0 a, (hValEq 0 a ha).1, ?_⟩
  rw [derivationEq_16]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm
/-- 由整数约束推出所需的a'存在。 -/
private theorem derivationEqMvPoly_3 [DecidableEq φ] (hFE : ArithFixedDegreeCond_3) {g : ℕ}
    (hValEq : ∀ k a, BddDegA ((g + 2) ^ 4) a → BddDegA ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1) (i : ArithFixedDegreeCarrier_2 s r φ) :
    ∃ a', derivationAux_2 c x (polyAux_4 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * derivationAux_2 c x A := by
  have hEImpl : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [← derivationEq_58, mul_comm]; exact hE
  have hk : ∀ i', derEqSeries i 1 i' ≤ stageMultiplicity g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold derEqSeries stageMultiplicity
    split_ifs <;> omega
  have h := hFE R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g)
    (derEqSeries i 1) E 1 hk hEImpl
  have hprodA : ∏ i', derivationAux_2 c x (polyAux_4 P 𝓛 i') ^ derEqSeries i 1 i' =
      derivationAux_2 c x (polyAux_4 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [derEqSeries]
    · intro b _ hb; simp [derEqSeries, hb]
    · simp
  rw [hprodA] at h
  refine ⟨E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g (derEqSeries i 1) 1), ?_,
    basicOpenEqPresheaf P 𝓛 g (derEqSeries i 1) 1, (hValEq _ 1
        (boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPoly_2)).1, rfl⟩
  rw [derivationEq_16, map_one]
  linear_combination h
end CardCondBddDegreeCond_3
open CardCondBddDegreeCond_3 in
/-- 由整数约束推出该结论。 -/
theorem keyDerivation : CardCondBddDegreeCond_3 := by
  intro hFE hLinearIndependentGt hJA s r D W T θ e t g φ _ _ P 𝓛 hsetAux hValEq R _ c x E hE q q' z
  have key : ∀ i, q' (derivationAux_2 c x (polyAux_4 P 𝓛 i)) := fun i =>
    ⟨totalDegreeEqDerivation P 𝓛 c x hFE hValEq E hE _ (boundedDegreePoly_4 P 𝓛 hsetAux i),
      derivationEqMvPoly_3 P 𝓛 c x hFE hValEq E hE i⟩
  have honeA : q' 1 := by
    have h1 : BddDegA ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPoly_2
    obtain ⟨A, hA, hA'⟩ := totalDegreeEqDerivation P 𝓛 c x hFE hValEq E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (derivationAux_2 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact honeA
    · exact key (.inr (.inr (.inl ())))
  · rw [← (hLinearIndependentGt s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => derivationAux_2 c x (coordA l)) _)
    rw [hJA s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeMvPoly_25 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    BddDegA n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeMvPoly_40 {σ : Type} (n : ℕ) : BddDegA n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow
/-- 由hn推出BddDegA。 -/
private lemma boundedDegreeSize {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    BddDegA n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact boundedDegreeMvPoly_40 n
  · exact boundedDegreeMvPoly_25 hn _
/-- 改写后证明derivationAux_2恒等式。 -/
private lemma derivationEq_55 (hF : ArithFixedDegreeCond_3) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : ArithFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : derivationAux_2 c x a = E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) := by
  have hEImpl : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [mul_comm]
    simpa [polynomialMvPoly_5, map_prod, map_pow] using hE
  have h := hF R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g) 0 E
    (derivationAux_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm
/-- 由整数约束推出该结论。 -/
theorem oneLePowFree : CardCondBddDegreeCond_6 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr hNormLeX R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, BddDegA ((g + 2) ^ 4) a → q (derivationAux_2 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, derivationEq_55 hF P 𝓛 g c x E hE a⟩
  have existsNeZeroInjective : ∀ j f i, q (E * derivationAux_2 c x (mvPolyBase P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (hNormLeX j f i).1, rfl⟩
  have mvPolyEqEval : ∀ j f i a, mvPolyBase P 𝓛 g j f i = basicOpenEqPresheaf P 𝓛 g 0 a → q (derivationAux_2 c x a) :=
    fun j f i a h => ⟨_, (hNormLeX j f i).1, by rw [h]; exact derivationEq_55 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (boundedDegreeMvPoly_25 hpos _), fun k => free _ (boundedDegreeMvPoly_25 hpos _)⟩,
    fun a => ⟨free _ (boundedDegreeMvPoly_25 hpos _), free _ (boundedDegreeSize hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact mvPolyEqEval 0 f (.inl (.inl (.inl none))) _ rfl
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective _ f _
  · exact mvPolyEqEval 0 f (.inr none) _ rfl
  · exact mvPolyEqEval (j.getD 0) f (.inr (some q')) _ rfl
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace CardCondDerivationCond_4
variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]
/-- 改写后证明乘积恒等式。 -/
theorem derivationEq_23 (hF : ArithFixedDegreeCond_3) (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
    (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R)
    (hden : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) = derivationAux_2 c x a := by
  have hE : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [polynomialMvPoly_5, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g) 0 E
    (derivationAux_2 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [basicOpenEqPresheaf, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h
end CardCondDerivationCond_4
open CardCondDerivationCond_4 in
/-- 化简后证明该结论。 -/
theorem evalEqDerivationCoord : CardCondDerivationCond_4 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, ShapeKind.evalE2, derivationCoord, mvPolyBase, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (derivationEq_23 hF P 𝓛 c x E hden _).symm
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open SumAssocPolyTheory
/-- 由hx推出IterateClassCond。 -/
theorem inrInl_19 : IterateClassCond := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace CardCondEvalCond_2
variable {s r : ℕ} {φ γ F : Type} [Field F]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationCoord_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) :
    derivationAux_2 c (algHomLiftEquiv z) (coordA (γ := γ) (φ := φ) l) = z.x l := by
  simp [derivationAux_2, coordA, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationPoly_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    derivationAux_2 c (algHomLiftEquiv z) (polyAux (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [derivationAux_2, polyAux, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationValEq_2 (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationAux_2 c (algHomLiftEquiv z) (valE2 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [derivationAux_2, valE2, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationSize (c : γ → F) (z : IterateClass s r φ F) :
    derivationAux_2 c (algHomLiftEquiv z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [derivationAux_2, size, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationPoly (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    derivationAux_2 c (algHomLiftEquiv z) (coordinateMatrixEntry (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [derivationAux_2, coordinateMatrixEntry, algHomLiftEquiv]
end CardCondEvalCond_2
open CardCondEvalCond_2 in
/-- 改写后证明CardCondEvalCond_2。 -/
theorem mapProdProdNeZeroIff : CardCondEvalCond_2 := by
  intro hF hJA s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU hjacImpl
  rw [polynomialMvPoly_5, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show polyAux_4 P 𝓛 (.inl l) = coordA l from rfl, derivationCoord_2]
    exact hU.1 l
  · rw [show polyAux_4 P 𝓛 (.inr (.inl a)) = valE2 a from rfl, derivationValEq_2]
    exact (hU.2.1 a).1
  · rw [show polyAux_4 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, derivationSize]
    exact (hU.2.1 true).2
  · rw [show polyAux_4 P 𝓛 (.inr (.inr (.inr (.inl j)))) = polyAux_7 P j from rfl,
      (hF s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => (derivationPoly_2 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show polyAux_4 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      coordinateMatrixEntry j f (i, i) from rfl, derivationPoly]
    exact (hU.2.2 j).2 f i
  · rw [show polyAux_4 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = matrixMvPoly_7 𝓛 from rfl,
      ← hJA s r φ F 𝓛 c (algHomLiftEquiv z)]
    simpa only [derivationCoord_2] using hjacImpl
end Arithmetic.FixedDegree
end
end

/- P.M86936 -/
/- 控制消元所需的次数和系数的增长。 -/
section
namespace Arithmetic.FixedDegree
open Fintype (card)
open SumAssocPolyTheory (ArithFixedDegreeCarrier)
namespace CardCond_27
/-- 整理多项式得card恒等式。 -/
theorem cardEq_105 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (ArithFixedDegreeCarrier s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [ArithFixedDegreeCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_321 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLeMax_3 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]
end CardCond_27
/-- 由多项式不等式推出CardCond_27。 -/
theorem cardEqLeAddRight : CardCond_27 := by
  intro s r φ _
  rw [CardCond_27.cardEq_105]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := CardCond_27.powBoundAux_321 (n := s + r) hs
  have h2 := CardCond_27.addLeMax_3 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 化简后证明该结论。 -/
theorem boundedDegreeMulLeMulRight : MvPolyBddDegreeCond_9 := by
  intro hL σ ι _ F a N B b k ha hF
  have hpowA : ∀ i, BddDegA (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have hprodA : BddDegA (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => hpowA i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha hprodA
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)
namespace CardCondBddDegreeCond
variable {σ : Type}
/-- 由hL推出BddDegA。 -/
theorem boundedDegree (hL : MvPolyBddDegreeCond) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hL σ σ g g' P P).1 h hP
/-- 由hL推出BddDegA。 -/
theorem boundedDegreeMvPoly_3 (hL : MvPolyBddDegreeCond) (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1
/-- 由hL推出BddDegA。 -/
theorem boundedDegreeMvPoly (hL : MvPolyBddDegreeCond) (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (hL : MvPolyBddDegreeCond) : BddDegA 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
/-- 由hL推出BddDegA。 -/
theorem boundedDegreeMvPoly_5 (hL : MvPolyBddDegreeCond) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (i : σ) :
    BddDegA (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i
/-- 由hL推出BddDegA。 -/
theorem boundedDegreeRename {τ : Type} (hL : MvPolyBddDegreeCond) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P)
    (f : σ → τ) : BddDegA g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeCard (hL : MvPolyBddDegreeCond) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, BddDegA g (M i j)) : BddDegA (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 由ShapeKind.fldE推出BddDegA。 -/
theorem derivationFieldEq (hL : MvPolyBddDegreeCond) {s r : ℕ} {φ γ : Type} (P : ShapeKind s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    BddDegA 1 (P.fldE (polyAux_6 (γ := γ) (φ := φ)) j l k) := by
  unfold ShapeKind.fldE
  split_ifs
  · exact boundedDegreeMvPoly hL _
  · exact boundedDegreeMvPoly_2 hL
  · exact boundedDegreeMvPoly_3 hL 1
/-- 由hL推出BddDegA。 -/
theorem boundedDegreePoly_2 (hL : MvPolyBddDegreeCond) {s r : ℕ} {φ γ : Type} (P : ShapeKind s r φ) (j : ℕ) :
    BddDegA ((s + r) * (1 + (s + r))) (polyAux_7 (γ := γ) (φ := φ) P j) :=
  boundedDegreeCard hL _ fun _ _ => derivationFieldEq hL P j _ _
/-- 由matrixMvPoly_7推出BddDegA。 -/
theorem boundedDegree_82 (hL : MvPolyBddDegreeCond) {s r g : ℕ} {φ : Type} (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
    (h : 𝓛.CardAbs g) : BddDegA (r * (2 * g + r)) (matrixMvPoly_7 (φ := φ) 𝓛) := by
  unfold matrixMvPoly_7 matrixDependent
  refine boundedDegreeRename hL (boundedDegreeCard hL _ fun i j => ?_) _
  exact boundedDegreeMvPoly_5 hL (boundedDegreeRename hL (h.2.2 i) _) _
end CardCondBddDegreeCond
open CardCondBddDegreeCond in
/-- 由多项式不等式推出该结论。 -/
theorem hsizeBddDegree : CardCondBddDegreeCond := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact boundedDegree hL h1 (boundedDegreeMvPoly hL _)
  · exact boundedDegree hL h1 (boundedDegreeMvPoly hL _)
  · exact boundedDegree hL h1 (by simpa [polyAux_4, size] using boundedDegreeMvPoly hL _)
  · refine boundedDegree hL ?_ (boundedDegreePoly_2 hL P j)
    nlinarith
  · refine boundedDegree hL h1 ?_
    show BddDegA 1 (coordinateMatrixEntry _ _ _)
    simpa [coordinateMatrixEntry] using boundedDegreeMvPoly hL _
  · refine boundedDegree hL ?_ (boundedDegree_82 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)
namespace CardCondBddDegreeCond_8
/-- 由多项式不等式推出card的上界。 -/
theorem cardLePow_47 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (ArithFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [ArithFixedDegreeCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegree_66 (hL : MvPolyBddDegreeCond) (hF : MvPolyBddDegreeCond_9) (hU : CardCondBddDegreeCond)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : ShapeKind s r φ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r}
    (hP : CardCond_19 D W T θ e t g P 𝓛) (k : ArithFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : BddDegA b a) : BddDegA (b + 9 * (g + 2) ^ 7) (basicOpenEqPresheaf P 𝓛 g k a) := by
  have hc : card (ArithFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 :=
    cardLePow_47 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (polyAux_4 P 𝓛) a (stageMultiplicity g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (ArithFixedDegreeCarrier_2 s r φ) * (stageMultiplicity g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (stageMultiplicity g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have e7A : (g + 2) ^ 3 * (stageMultiplicity g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [stageMultiplicity]; ring
  omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_872 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)
end CardCondBddDegreeCond_8
open CardCondBddDegreeCond_8 in
/-- 由整数约束推出该结论。 -/
theorem powLePowRightPowBound : CardCondBddDegreeCond_8 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h10Aux := powBoundAux_872 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : BddDegA 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ ArithFixedDegreeCarrier s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := boundedDegree_66 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : basicOpenEqPresheaf P 𝓛 g (fun _ => 0) 1 = polynomialMvPoly_5 P 𝓛 g := by
      simp [basicOpenEqPresheaf, polynomialMvPoly_5]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := boundedDegree_66 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace CardCondBddDegreeCond_4
variable {σ : Type}
/-- 由hL推出BddDegA。 -/
private lemma mono (hL : MvPolyBddDegreeCond) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hL σ σ g g' P P).1 h hP
/-- 由hL推出BddDegA。 -/
private lemma boundedDegreeMvPoly_50 (hL : MvPolyBddDegreeCond) (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i
/-- 由hL推出BddDegA。 -/
private lemma boundedDegreeMvPoly_61 (hL : MvPolyBddDegreeCond) (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1
/-- 化简后证明BddDegA。 -/
private lemma boundedDegreeMvPoly_63 (hL : MvPolyBddDegreeCond) (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h
/-- 化简后证明BddDegA。 -/
private lemma boundedDegreeMvPoly_52 (hL : MvPolyBddDegreeCond) (i : σ) (k : ℕ) :
    BddDegA k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPoly_50 hL i) k
/-- 由hL推出BddDegA。 -/
private lemma boundedDegreeMvPoly_56 (hL : MvPolyBddDegreeCond) (i i' : σ) (k : ℕ) :
    BddDegA (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (boundedDegreeMvPoly_50 hL i) (boundedDegreeMvPoly_52 hL i' k)
end CardCondBddDegreeCond_4
open CardCondBddDegreeCond_4 in
/-- 由整数约束推出该结论。 -/
theorem shapeNatAbs : CardCondBddDegreeCond_4 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, BddDegA ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (boundedDegreeMvPoly_50 hL i)
  have h0 : BddDegA ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := boundedDegreeMvPoly_61 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact boundedDegreeMvPoly_63 hL _
  · unfold coordinateMatrixEntry
    split_ifs
    · exact hX _
    · exact h0
  · unfold radial
    split_ifs
    · exact hX _
    · exact h0
  · unfold polyAux_9 coordA valE2
    have := hW f l
    exact mono hL (by omega) (boundedDegreeMvPoly_56 hL _ _ _)
  · unfold polyAux_11 valE2
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPoly_52 hL _ _)
  · unfold polyAux_8 coordA
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPoly_52 hL _ _)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
/-- 由hL推出BddDegA。 -/
private theorem boundedDegree (hL : MvPolyBddDegreeCond) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  (hL σ σ g g' P P).1 h hP
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_2 (hL : MvPolyBddDegreeCond) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : BddDegA 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz
/-- 由hL推出BddDegA。 -/
private theorem boundedDegreeMvPoly_19 (hL : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]
/-- 由hL推出BddDegA。 -/
private theorem boundedDegree_5 (hL : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) : BddDegA g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP
/-- 由hL推出BddDegA。 -/
private theorem boundedDegree_6 (hL : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ
/-- 由hL推出BddDegA。 -/
private theorem boundedDegree_3 (hL : MvPolyBddDegreeCond) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由hL推出BddDegA。 -/
private theorem boundedDegree_4 (hL : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k
/-- 由hL推出BddDegA等条件同时成立。 -/
private theorem boundedDegreeMembership_5 (hL : MvPolyBddDegreeCond) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) ∧ BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf
/-- 由hL推出BddDegA。 -/
private theorem boundedDegreeCard (hL : MvPolyBddDegreeCond) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, BddDegA g (M i j)) :
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM
variable {s r : ℕ} {φ : Type}
/-- 由定义得BddDegA。 -/
private theorem boundedDegreePoly_3 (hL : MvPolyBddDegreeCond) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : BddDegA 1 (coordinateMatrixEntry (γ := γ) j f q) := by
  apply boundedDegreeMvPoly_2 hL
  unfold coordinateMatrixEntry
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeCard_3 (hL : MvPolyBddDegreeCond) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    BddDegA ((s + r) * (1 + (s + r))) ((matrixPoly_2 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := boundedDegreeCard hL (g := 1) ((matrixPoly_2 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply boundedDegreeMvPoly_2 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact boundedDegreePoly_3 hL j f (a, b))
  simpa using h
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeMatrixPoly_2 (hL : MvPolyBddDegreeCond) {g : ℕ} (P : ShapeKind s r φ)
    (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : BddDegA (g + 2) (matrixPoly P 𝓛 j f l k) := by
  have hu : BddDegA 1 (valE2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    boundedDegreeMvPoly_2 hL (Or.inl ⟨_, rfl⟩)
  have hvAux : BddDegA 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply boundedDegreeMvPoly_2 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : BddDegA 1 (P.fldE (polyAux_6 (γ := 𝓛.γ)) j l k) := by
    apply boundedDegreeMvPoly_2 hL
    unfold ShapeKind.fldE
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := boundedDegree_3 hL (boundedDegree_3 hL hu (boundedDegree_4 hL hvAux (P.σ j k))) hF
  refine boundedDegree hL ?_ h
  have := hσ j k
  omega
/-- 由多项式不等式推出该结论。 -/
theorem boundedDegreeMatrixPoly : CardCondBddDegreeCond_2 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, hShape, hShape_4, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (hShape_4 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : BddDegA (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (boundedDegreeMembership_5 hL Finset.univ _ (fun k _ =>
      boundedDegree_3 hL (boundedDegreeMatrixPoly_2 hL P 𝓛 hσ j f l k) (boundedDegreeCard_3 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : BddDegA g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply boundedDegreeMvPoly_19 hL
    have h1 := (hShape f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : BddDegA 1 (radial (γ := 𝓛.γ) P j f i) := by
    apply boundedDegreeMvPoly_2 hL
    unfold radial
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : BddDegA ((s + r) * 1) (∏ i' : Fin (s + r), coordinateMatrixEntry (γ := 𝓛.γ) j f (i', i')) := by
    have h := (boundedDegreeMembership_5 hL Finset.univ _ (fun i' _ =>
      boundedDegreePoly_3 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := boundedDegree_3 hL (boundedDegree_3 hL he hy) hd
  have hB' : BddDegA (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := boundedDegree hL (by omega) hB
  have hsub := boundedDegree_6 hL hA (boundedDegree_5 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine boundedDegree hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith
end Arithmetic.FixedDegree
end
end

/- P.M52773 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace CardCondBddDegreeCond_5
variable {σ : Type}
/-- 由hL推出BddDegA。 -/
theorem boundedDegree (hL : MvPolyBddDegreeCond) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hL σ σ g g' P 0).1 h hP
/-- 由hL推出BddDegA。 -/
theorem boundedDegreeMvPoly (hL : MvPolyBddDegreeCond) (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i
/-- 由hmul推出BddDegA。 -/
theorem boundedDegree_3 (hL : MvPolyBddDegreeCond) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ
/-- 由hpowA推出BddDegA。 -/
theorem boundedDegree_4 (hL : MvPolyBddDegreeCond) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) :
    BddDegA (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, hpowA, -⟩ := hL σ σ g 0 P 0
  exact hpowA hP k
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMembership_3 {τ : Type} (hL : MvPolyBddDegreeCond) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, BddDegA 1 (F i)) : BddDegA n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hspImpl, -⟩ := hL σ τ 1 1 0 0
  have h := (hspImpl t F hF).2
  rw [mul_one] at h
  exact boundedDegree hL ht h
/-- 由多项式不等式推出乘积的上界。 -/
theorem logBound_6 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
end CardCondBddDegreeCond_5
open CardCondBddDegreeCond_5 in
/-- 由整数约束推出该结论。 -/
theorem boundedDegreeCoord : CardCondBddDegreeCond_5 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : BddDegA (s + r) (∏ l, coordA (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    boundedDegreeMembership_3 hL Finset.univ _ (by simp) fun l _ => boundedDegreeMvPoly hL _
  have hd : BddDegA (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, coordinateMatrixEntry (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    boundedDegreeMembership_3 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [coordinateMatrixEntry, le_refl, ↓reduceIte]
      exact boundedDegreeMvPoly hL _
  unfold polyAux_10
  exact boundedDegree hL (logBound_6 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (boundedDegree_3 hL (boundedDegree_4 hL hc D) (boundedDegree_4 hL hd _))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
/-- 由hF推出BddDegreeValEq。 -/
theorem arithmeticFixedDegree_14 : BddDegreeValEq := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs htrAux hra hl hi hend hcol hSphereMem
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (htrAux j f q)
  · rcases o with _ | j
    · exact hF _ _ (hend f)
    · exact hF _ _ (hSphereMem j f)
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 改写后证明乘积恒等式。 -/
private theorem prodEq_87 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]
/-- 整理多项式得该结论。 -/
theorem prodEqMulOne : ArithFixedDegreeCond_3 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prodEq_87 F N k hk, hE, mul_one]
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace DerivationPolyCond
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationFieldEq {s r : ℕ} {φ γ R : Type} [CommRing R] (P : ShapeKind s r φ) (c : γ → R)
    (x : ArithFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R)
    (hν : ∀ l k, z.ν l k = derivationAux_2 c x (polyAux l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    derivationAux_2 c x (P.fldE (polyAux_6 (γ := γ)) j l k) = P.fldE z j l k := by
  unfold ShapeKind.fldE
  split_ifs <;> simp [polyAux_6, hν]
end DerivationPolyCond
/-- 用外延性验证DerivationPolyCond。 -/
theorem ringHomMapDet : DerivationPolyCond := by
  intro s r φ γ R _ P c x z hν
  refine ⟨DerivationPolyCond.derivationFieldEq P c x z hν, fun j => ?_⟩
  rw [polyAux_7, RingHom.map_det]
  congr 1
  ext a b
  simp [DerivationPolyCond.derivationFieldEq P c x z hν]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace EvalDerivationCond
variable {s r : ℕ} {φ γ R : Type} [CommRing R]
/-- 逐点定义surjIffVal。 -/
abbrev surjIffVal : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ ArithFixedDegreeCarrier s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))
/-- 由map_add推出和式恒等式。 -/
theorem addEq_362 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q
/-- 由map_mul推出乘积恒等式。 -/
theorem mulEq_366 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q
/-- 用归纳法证明求值恒等式。 -/
theorem mvPolyEq_31 (c : γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationAux_2 c x (coordA l)) (subst c P) =
      derivationAux_2 c x (rename surjIffVal (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, derivationAux_2]
  | add p q hp hq => simp only [addEq_362, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [mulEq_366, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, derivationAux_2, coordA, surjIffVal]
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqDerivation_7 (c : γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationAux_2 c x (coordA l)) (pderiv (Sum.inr j) (subst c P)) =
      derivationAux_2 c x (rename surjIffVal (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [addEq_362, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => derivationAux_2 c x (coordA l)) (pderiv (Sum.inr j) (subst c (X v))) =
        derivationAux_2 c x (rename surjIffVal (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, derivationAux_2, coordA, surjIffVal, pderiv_X, Pi.single_apply]
    simp only [mulEq_366, map_mul, pderiv_mul, map_add, hp, hX, mvPolyEq_31]
end EvalDerivationCond
open EvalDerivationCond in
/-- 用外延性验证EvalDerivationCond。 -/
theorem matrixDependentRingHom : EvalDerivationCond := by
  intro s r φ R _ 𝓛 c x
  simp only [matrixDependent, matrixMvPoly_7]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact evalEqDerivation_7 c x j (𝓛.ρ i)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace DerivationCoordCond
variable {s r : ℕ} {φ γ R : Type} [CommRing R]
/-- 化简后证明求值恒等式。 -/
theorem mvPolyEq_31 (c : γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = derivationAux_2 c x (coordA (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = derivationAux_2 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (derivationAux_2 c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → ArithFixedDegreeCarrier s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [derivationAux_2]) fun i => by
      rcases i with g | l
      · simp [derivationAux_2]
      · simp [hw l, coordA, derivationAux_2]
  exact RingHom.congr_fun h Q
/-- 分情形证明pderiv恒等式。 -/
theorem pderivEq_21 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderivEq_21 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]
end DerivationCoordCond
open DerivationCoordCond in
/-- 改写后证明DerivationCoordCond。 -/
theorem elimMapSum : DerivationCoordCond := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact mvPolyEq_31 c x z.x hx (𝓛.ρ i)
  · simp only [evalEqZero_4, polynomialFractionRing, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderivEqAeval_2, mvPolyEq_31 c x z.x hx]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V SumAssocPolyTheory
namespace CardCondDerivationCond_2
variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]
/-- 化简后证明乘积恒等式。 -/
theorem powEq_21 {α : Type} [CommMonoid α] (F : ArithFixedDegreeCarrier_2 s r φ → α) (a : ArithFixedDegreeCarrier_2 s r φ)
    (n : ℕ) : ∏ x, F x ^ derEqSeries a n x = F a ^ n := by
  simp [derEqSeries, pow_ite]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqShape {α : Type} [CommMonoid α] (P : ShapeKind s r φ) (j : Fin (s + 1)) (f : φ)
    (F : ArithFixedDegreeCarrier_2 s r φ → α) :
    ∏ x, F x ^ inrInlShape_2 P j f x = F (inrInl_6 (P.shape f).real) * ∏ i, F (inrInl_16 j f i) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, powEq_21]
  rw [Finset.prod_comm]
  simp only [powEq_21, pow_one]
omit [Fintype φ] in
/-- 逐步推得inrInlShape_2的上界。 -/
theorem addBound_136 (P : ShapeKind s r φ) (j : Fin (s + 1)) (f : φ) (x : ArithFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : ArithFixedDegreeCarrier_2 s r φ, derEqSeries a 1 x ≤ 1 := fun a => by
    unfold derEqSeries; split_ifs <;> simp
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp
end CardCondDerivationCond_2
open CardCondDerivationCond_2 in
/-- 由多项式不等式推出该结论。 -/
theorem dsimpHk : CardCondDerivationCond_2 := by
  intro hIsFractionRingEqHB hLinearIndependentGt s r D W T θ e t g φ _ _ P 𝓛 hsetAux R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (radial P j f i)) = 0
    simp [basicOpenEqPresheaf, radial, hk']
  · show derivationAux_2 c x (coordinateMatrixEntry j f q) = 0
    simp [coordinateMatrixEntry, not_le.mpr hq]
  set F : ArithFixedDegreeCarrier_2 s r φ → R := fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)
  have hE : E * ∏ i, F i ^ stageMultiplicity g = 1 := by
    rw [← hden, mul_comm]
    simp [polynomialMvPoly_5, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := hsetAux; omega
  have hk : ∀ i, inrInlShape_2 P j f i ≤ stageMultiplicity g := fun i =>
    (addBound_136 P j f i).trans (by unfold stageMultiplicity; nlinarith)
  have hfr : ∀ (k : ArithFixedDegreeCarrier_2 s r φ → ℕ) a,
      derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g k a) = derivationAux_2 c x a * ∏ i, F i ^ (stageMultiplicity g - k i) := by
    intro k a
    simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixPoly_2 𝓛 j f).map (derivationAux_2 c x)
  set M := (matrixPoly P 𝓛 j f).map (derivationAux_2 c x)
  have hdetAux : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show derivationAux_2 c x (coordinateMatrixEntry j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [coordinateMatrixEntry, hki']
  have hProdEqDerivation : ∏ i, F i ^ inrInlShape_2 P j f i = derivationAux_2 c x (valE2 (P.shape f).real) * B.det := by
    rw [prodEqShape, hdetAux]; rfl
  set w := E * ∏ i, F i ^ (stageMultiplicity g - inrInlShape_2 P j f i) with hw
  have hwu : w * (derivationAux_2 c x (valE2 (P.shape f).real) * B.det) = 1 := by
    have := hIsFractionRingEqHB R (ArithFixedDegreeCarrier_2 s r φ) F (stageMultiplicity g) (inrInlShape_2 P j f) E 1 hk hE
    rwa [one_mul, hProdEqDerivation] at this
  have hCoeffEqMulPos : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map (derivationAux_2 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (derivationAux_2 c x) _
  have hcol : ∀ i, derivationAux_2 c x (polyAux_13 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * derivationAux_2 c x (radial P j f i) * B.det := by
    intro i
    rw [polyAux_13, map_sub, map_mul, map_mul, map_intCast, map_prod, hdetAux, ← hCoeffEqMulPos]
    rfl
  have hY : ∀ i, E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyAux_13 P 𝓛 j f l i)) =
      w * derivationAux_2 c x (polyAux_13 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have hradAux : ∀ i, E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (radial P j f i)) =
      derivationAux_2 c x (radial P j f i) := by
    intro i
    have := hIsFractionRingEqHB R (ArithFixedDegreeCarrier_2 s r φ) F (stageMultiplicity g) 0 E (derivationAux_2 c x (radial P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have hDerivationEq_10 : M l k = derivationAux_2 c x (valE2 (P.shape f).real) * derivationAux_2 c x (size (P.shape f).real) ^
      P.σ j k * P.fldE (derivationCoord P 𝓛 D W T e t g c x E) j l k := by
    show derivationAux_2 c x (matrixPoly P 𝓛 j f l k) = _
    simp only [matrixPoly, map_mul, map_pow]
    rw [(hLinearIndependentGt s r φ 𝓛.γ R P c x (derivationCoord P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show derivationAux_2 c x (valE2 (P.shape f).real) * derivationAux_2 c x (size (P.shape f).real) ^ P.σ j k *
      P.fldE (derivationCoord P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (derivationAux_2 c x (valE2 (P.shape f).real) *
      (E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyAux_13 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (radial P j f i)))) * B i k
  simp only [hY, hradAux, hcol, ← hDerivationEq_10]
  have key : ∀ i, (derivationAux_2 c x (valE2 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * derivationAux_2 c x (radial P j f i) * B.det)) +
      ((P.shape f).e l : R) * derivationAux_2 c x (radial P j f i)) * B i k =
      derivationAux_2 c x (valE2 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * derivationAux_2 c x (radial P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu
end Arithmetic.FixedDegree
end
end

/- P.M52849 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam SumAssocPolyTheory
namespace CardCondDerivationCond
variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]
omit [Fintype φ] in
/-- 由整数约束推出derEqSeries的上界。 -/
theorem matLeAckMem (i i' : ArithFixedDegreeCarrier_2 s r φ) (n : ℕ) : derEqSeries i n i' ≤ n := by
  unfold derEqSeries; split_ifs <;> omega
/-- 改写后证明乘积恒等式。 -/
theorem powEq_21 (F : ArithFixedDegreeCarrier_2 s r φ → R) (i : ArithFixedDegreeCarrier_2 s r φ) (n : ℕ) :
    ∏ i', F i' ^ derEqSeries i n i' = F i ^ n := by
  simp only [derEqSeries, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp
omit [DecidableEq φ] in
/-- 改写后证明乘积恒等式。 -/
theorem derivationEq_16 (hfe : ArithFixedDegreeCond_3) (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1)
    (k : ArithFixedDegreeCarrier_2 s r φ → ℕ) (hk : ∀ i, k i ≤ stageMultiplicity g) (a : Poly 𝓛.γ s r φ) :
    E * derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g k a) * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ k i =
      derivationAux_2 c x a := by
  have hD : E * ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ stageMultiplicity g = 1 := by
    rw [mul_comm, ← hE, polynomialMvPoly_5, map_prod]
    simp only [map_pow]
  have h := hfe R (ArithFixedDegreeCarrier_2 s r φ) (fun i => derivationAux_2 c x (polyAux_4 P 𝓛 i)) (stageMultiplicity g) k E
    (derivationAux_2 c x a) hk hD
  rw [basicOpenEqPresheaf, map_mul, map_prod]
  simp only [map_pow]
  exact h
omit [DecidableEq φ] in
/-- 改写后证明IsUnit。 -/
theorem isUnitDerivation_2 (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : ArithFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) * E = 1)
    (i : ArithFixedDegreeCarrier_2 s r φ) : IsUnit (derivationAux_2 c x (polyAux_4 P 𝓛 i)) := by
  have hu : IsUnit (derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [polynomialMvPoly_5, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold stageMultiplicity; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))
omit [Fintype φ] [DecidableEq φ] in
/-- 由定义得polyAux_4恒等式。 -/
theorem polyEqValEq (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (a : Bool) :
    polyAux_4 P 𝓛 (inrInl_6 a) = valE2 a := rfl
omit [Fintype φ] [DecidableEq φ] in
/-- 由定义得polyAux_4恒等式。 -/
theorem polyEqCoord (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (l : Fin s ⊕ Fin r) :
    polyAux_4 P 𝓛 (inlInr_21 l) = coordA l := rfl
end CardCondDerivationCond
open CardCondDerivationCond in
/-- 由整数约束推出该结论。 -/
theorem leSelfPowTwoNeZero : CardCondDerivationCond := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ stageMultiplicity g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold stageMultiplicity; omega
  have key := derivationEq_16 hfe P 𝓛 g c x E hE
  refine ⟨by simp [derivationCoord, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have k1A := key (derEqSeries (inrInl_6 (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (matLeAckMem _ i _).trans (by omega)) (polyAux_9 P 𝓛 f l)
    have k2A := key (derEqSeries (inlInr_21 l) 1 + derEqSeries (inrInl_6 (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (matLeAckMem _ i _) (matLeAckMem _ i _)).trans (by omega))
      (polyAux_11 P 𝓛 f l)
    have e1 : derivationAux_2 c x (polyAux_9 P 𝓛 f l) = derivationAux_2 c x (coordA l) *
        derivationAux_2 c x (valE2 (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [polyAux_9, map_mul, map_pow]
    have e2 : derivationAux_2 c x (polyAux_11 P 𝓛 f l) =
        derivationAux_2 c x (valE2 (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          derivationAux_2 c x (valE2 (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [polyAux_11, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at k1A
    rw [e2] at k2A
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, powEq_21, polyEqValEq,
      polyEqCoord, pow_one] at k1A k2A
    have hu := (isUnitDerivation_2 P 𝓛 g c x E hE (inrInl_6 (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [polyEqValEq] at hu
    have euA : derivationAux_2 c x (mvPolyBase P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g (derEqSeries (inrInl_6 (P.shape f).real) ((P.shape f).e l).toNat)
        (polyAux_9 P 𝓛 f l)) := rfl
    have etaleLam : derivationAux_2 c x (mvPolyBase P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g (derEqSeries (inlInr_21 l) 1 +
        derEqSeries (inrInl_6 (P.shape f).real) (-(P.shape f).e l).toNat) (polyAux_11 P 𝓛 f l)) := rfl
    dsimp only [derivationCoord]
    rw [euA, etaleLam]
    refine ⟨by rw [← k1A]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, k1A, k2A]
  · have k3 := key 0 (fun i => Nat.zero_le _) (polyAux_8 P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at k3
    have evalIdentity : derivationAux_2 c x (polyAux_12 P 𝓛 D W T e t g none f) =
      derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyAux_8 P 𝓛 e t f)) := rfl
    dsimp only [derivationCoord]
    rw [evalIdentity, k3, polyAux_8, map_pow]
end Arithmetic.FixedDegree
end
end

/- P.M67433 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace CardCondBddDegreeCond_7
/-- 由hB推出BddDegA。 -/
lemma mono (hB : MvPolyBddDegreeCond) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hB σ σ g g' P P).1 h hP
/-- 由hB推出BddDegA。 -/
lemma boundedDegreeMvPoly_54 (hB : MvPolyBddDegreeCond) {σ : Type} (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i
/-- 由hB推出BddDegA。 -/
lemma boundedDegree_71 (hB : MvPolyBddDegreeCond) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由hB推出BddDegA。 -/
lemma boundedDegreePderiv (hB : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (i : σ) : BddDegA (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i
/-- 由hB推出BddDegA。 -/
lemma boundedDegreeRename_9 (hB : MvPolyBddDegreeCond) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (f : σ → τ) : BddDegA g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f
/-- 由hB推出BddDegA。 -/
lemma boundedDegreeMembership_8 (hB : MvPolyBddDegreeCond) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
/-- 由多项式不等式推出乘积的上界。 -/
lemma addLePow_19 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith
end CardCondBddDegreeCond_7
open CardCondBddDegreeCond_7 in
/-- 由整数约束推出该结论。 -/
theorem hcardKey : CardCondBddDegreeCond_7 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := addLePow_19 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (boundedDegreeRename_9 hB (hρ i) _)
  · simp only [polynomialFractionRing, Option.elim]
    refine mono hB ?_ (boundedDegreeMembership_8 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      boundedDegree_71 hB (boundedDegreeRename_9 hB (boundedDegreePderiv hB (hρ i) _) _)
        (boundedDegree_71 hB (boundedDegreeMvPoly_54 hB _) (boundedDegreeMvPoly_54 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
end Arithmetic.FixedDegree
end
end

/- P.M22825 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
namespace CardCondEvalCond
variable {s r : ℕ} {φ γ F : Type} [Field F]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem evalEq_115 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) :
    derivationAux_2 c (algHomLiftEquiv z) (coordA (γ := γ) (φ := φ) l) = z.x l := by
  simp [coordA, derivationAux_2, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem valuationEqEq_39 (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationAux_2 c (algHomLiftEquiv z) (valE2 (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [valE2, derivationAux_2, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem sizeEq_9 (c : γ → F) (z : IterateClass s r φ F) (hvAux : z.v false = 1) (a : Bool) :
    derivationAux_2 c (algHomLiftEquiv z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, derivationAux_2, algHomLiftEquiv, hvAux]
/-- 分情形证明derivationAux_2恒等式。 -/
theorem unfoldLe_5 (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    derivationAux_2 c (algHomLiftEquiv z) (coordinateMatrixEntry (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [SumAssocPolyTheory.coordinateMatrixEntry, derivationAux_2, algHomLiftEquiv, h]
  · simp [SumAssocPolyTheory.coordinateMatrixEntry, h, hb q (lt_of_not_ge h)]
/-- 分情形证明derivationAux_2恒等式。 -/
theorem unfoldEqAux_10 (c : γ → F) (z : IterateClass s r φ F) (P : ShapeKind s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    derivationAux_2 c (algHomLiftEquiv z) (radial (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [radial, derivationAux_2, algHomLiftEquiv, h]
  · simp [radial, h, hy h i]
/-- 化简后证明乘积恒等式。 -/
theorem powEq_21 [Fintype φ] [DecidableEq φ] (U : ArithFixedDegreeCarrier_2 s r φ → F) (i : ArithFixedDegreeCarrier_2 s r φ)
    (n : ℕ) :
    ∏ i', U i' ^ derEqSeries i n i' = U i ^ n := by
  simp [derEqSeries, pow_ite]
/-- 由整数约束推出derEqSeries的上界。 -/
theorem matLeAckMem [DecidableEq φ] (i i' : ArithFixedDegreeCarrier_2 s r φ) (n : ℕ) : derEqSeries i n i' ≤ n := by
  unfold derEqSeries; split <;> omega
/-- 改写后证明商恒等式。 -/
theorem derivationEq_73 [Fintype φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : ArithFixedDegreeCarrier s r φ → F) (k : ArithFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ stageMultiplicity g) (hδ : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) ≠ 0) :
    derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g k a) / derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) =
      derivationAux_2 c x a / ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ k i := by
  have hsplit : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) =
      (∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ (stageMultiplicity g - k i)) *
        ∏ i, derivationAux_2 c x (polyAux_4 P 𝓛 i) ^ k i := by
    rw [polynomialMvPoly_5, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [basicOpenEqPresheaf, map_mul, map_prod, mul_comm (derivationAux_2 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)
/-- 改写后证明商恒等式。 -/
theorem derivationEq_23 [Fintype φ] (P : ShapeKind s r φ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : ArithFixedDegreeCarrier s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) ≠ 0) :
    derivationAux_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) / derivationAux_2 c x (polynomialMvPoly_5 P 𝓛 g) = derivationAux_2 c x a := by
  rw [derivationEq_73 P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp
/-- 逐步推得和式的上界。 -/
theorem iccBound_5 (κ : DepTauDep (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.ShiftCond W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW
/-- 由整数约束推出赋值的上界。 -/
theorem natAbsBound_2 (κ : DepTauDep (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.ShiftCond W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.valuationEqOne_2 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := iccBound_5 κ W g hκ hW hsr
  unfold DepTauDep.valuationEqOne_2
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega
end CardCondEvalCond
open CardCondEvalCond in
/-- 由多项式不等式推出CardCondEvalCond。 -/
theorem dsimpAux : CardCondEvalCond := by
  intro _ hClosedBallCons reflAux_10 existsMemOfMeasureNeZeroOfAe s r D W T θ e t g φ _ _ P 𝓛 hsetAux F _ c z elimSym_2 hU hjacImpl
  have hδ := existsMemOfMeasureNeZeroOfAe hClosedBallCons reflAux_10 s r D W T θ e t g φ P 𝓛 hsetAux F c z hU hjacImpl
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, hValueNeZero_21, hShape_4, -⟩, -, hsum⟩ := hsetAux
  obtain ⟨hvAux, hElimEq_2⟩ := elimSym_2
  obtain ⟨hloc, hend, hj⟩ := hElimEq_2 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((hValueNeZero_21 f).1 l).trans (by omega)
  have hexpAux : 3 * (g * g) + 3 * g + 1 ≤ stageMultiplicity g := by unfold stageMultiplicity; nlinarith
  have hfr := fun k a hk => derivationEq_73 P 𝓛 g c (algHomLiftEquiv z) k a hk hδ
  have hFinrankEq_16 := fun a => derivationEq_23 P 𝓛 g c (algHomLiftEquiv z) a hδ
  have hDerivationEq_5 : ∀ a, derivationAux_2 c (algHomLiftEquiv z) (polyAux_4 P 𝓛 (inrInl_6 a)) = z.u a :=
      fun a => valuationEqEq_39 c z a
  have hDerivationEqEvalEq : ∀ l, derivationAux_2 c (algHomLiftEquiv z) (polyAux_4 P 𝓛 (inlInr_21 l)) = z.x l :=
      fun l => evalEq_115 c z l
  have hDerivationEqSizeEq : derivationAux_2 c (algHomLiftEquiv z) (polyAux_4 P 𝓛 inrInl_17) = z.v true := sizeEq_9 c z hvAux true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (valE2 (P.shape f).real)) / derivationAux_2 c (algHomLiftEquiv z)
          (polynomialMvPoly_5 P 𝓛 g) = z.u (P.shape f).real
      rw [hFinrankEq_16, valuationEqEq_39]
    | some l =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g
          (derEqSeries (inrInl_6 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (polyAux_9 P 𝓛 f l)) / derivationAux_2 c (algHomLiftEquiv z) (polynomialMvPoly_5 P 𝓛 g) = z.u' f l
      have hk : ∀ i : ArithFixedDegreeCarrier_2 s r φ, derEqSeries (inrInl_6 (φ := φ) (P.shape f).real)
          ((P.shape f).e l).toNat i ≤ stageMultiplicity g :=
        fun i => (matLeAckMem _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, powEq_21, hDerivationEq_5, polyAux_9, map_mul, map_pow, evalEq_115, valuationEqEq_39,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g
        (derEqSeries (inlInr_21 (φ := φ) l) 1 + derEqSeries (inrInl_6 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (polyAux_11 P 𝓛 f l)) / derivationAux_2 c (algHomLiftEquiv z)
          (polynomialMvPoly_5 P 𝓛 g) = z.t f l
    have hk : ∀ i : ArithFixedDegreeCarrier_2 s r φ, ((derEqSeries (inlInr_21 l) 1 + derEqSeries (inrInl_6 (P.shape f).real)
        (-(P.shape f).e l).toNat : ArithFixedDegreeCarrier_2 s r φ → ℕ)) i ≤ stageMultiplicity g := fun i => by
      have h1 := matLeAckMem (inlInr_21 l) i 1
      have h2 := matLeAckMem (inrInl_6 (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, powEq_21, hDerivationEq_5, hDerivationEqEvalEq,
      polyAux_11, map_mul, map_pow, valuationEqEq_39, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat *
        (hloc l).2
  · show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (radial P j f i)) / derivationAux_2 c (algHomLiftEquiv z)
        (polynomialMvPoly_5 P 𝓛 g) = z.y j f (none, i)
    rw [hFinrankEq_16, unfoldEqAux_10 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (size (P.shape f).real)) / derivationAux_2 c (algHomLiftEquiv z)
          (polynomialMvPoly_5 P 𝓛 g) = z.v (P.shape f).real
      rw [hFinrankEq_16, sizeEq_9 c z hvAux]
    | some q =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (coordinateMatrixEntry j f q)) / derivationAux_2 c (algHomLiftEquiv z)
          (polynomialMvPoly_5 P 𝓛 g) = z.b j f q
      rw [hFinrankEq_16, unfoldLe_5 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (polyAux_8 P 𝓛 e t f)) / derivationAux_2 c (algHomLiftEquiv z)
          (polynomialMvPoly_5 P 𝓛 g) = z.β none f
      rw [hFinrankEq_16, polyAux_8, map_pow, evalEq_115, hend]
    | some j' =>
      show derivationAux_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g (inrInlShape P D W j' f) (polyAux_10 P 𝓛 D T j' f)) /
          derivationAux_2 c (algHomLiftEquiv z) (polynomialMvPoly_5 P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, hSphereMem⟩ := hj j'
      have valuationWithZero_4 := natAbsBound_2 (P.shape f) D W g (hValueNeZero_21 f) (by omega) (by omega) (by omega)
      have hG := (hShape_4 j').1
      have hk : ∀ i, inrInlShape P D W j' f i ≤ stageMultiplicity g := fun i => by
        have h1 := matLeAckMem (inrInl_6 (φ := φ) (P.shape f).real) i ((P.shape f).valuationEqOne_2 D W)
        have h2 : (if (P.shape f).real then derEqSeries inrInl_17 (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact matLeAckMem _ _ _
          · exact Nat.zero_le _
        simp only [inrInlShape, Pi.add_apply]
        omega
      have hprodA : ∏ i, derivationAux_2 c (algHomLiftEquiv z) (polyAux_4 P 𝓛 i) ^ inrInlShape P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).valuationEqOne_2 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold inrInlShape
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, powEq_21, hDerivationEq_5, hvAux,
              one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, powEq_21,
              hDerivationEq_5,
            hDerivationEqSizeEq]
      have hnum : derivationAux_2 c (algHomLiftEquiv z) (polyAux_10 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [polyAux_10, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [evalEq_115, unfoldLe_5 c z j' f hb']
      rw [hfr _ _ hk, hprodA, hnum, ← hSphereMem, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace CardCondEvalCond_3
variable {s r : ℕ} {φ γ F : Type}
/-- 化简后证明derivationAux_2恒等式。 -/
theorem unfoldLe_5 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    derivationAux_2 c (algHomLiftEquiv z) (coordinateMatrixEntry j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold SumAssocPolyTheory.coordinateMatrixEntry
  split_ifs <;> simp [derivationAux_2, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem valuationEqEq_39 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationAux_2 c (algHomLiftEquiv z) (valE2 a) = z.u a := by
  simp [valE2, derivationAux_2, algHomLiftEquiv]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem sizeEq_9 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (hvAux : z.v false = 1) (a : Bool) :
    derivationAux_2 c (algHomLiftEquiv z) (size a) = z.v a := by
  cases a <;> simp [size, derivationAux_2, algHomLiftEquiv, hvAux]
/-- 化简后证明derivationAux_2恒等式。 -/
theorem unfoldEqAux_10 [CommRing F] (c : γ → F) (P : ShapeKind s r φ) (z : IterateClass s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    derivationAux_2 c (algHomLiftEquiv z) (radial P j f i) = z.y j f (none, i) := by
  unfold radial
  split_ifs with hk
  · simp [derivationAux_2, algHomLiftEquiv]
  · simp [h hk]
variable [DecidableEq φ]
/-- 化简后证明乘积恒等式。 -/
theorem powEq_21 [Fintype φ] {R : Type} [CommMonoid R] (E : ArithFixedDegreeCarrier_2 s r φ → R)
    (a : ArithFixedDegreeCarrier_2 s r φ) : ∏ i, E i ^ derEqSeries a 1 i = E a := by
  simp [derEqSeries, pow_ite]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqShape [Fintype φ] {R : Type} [CommMonoid R] (P : ShapeKind s r φ)
    (E : ArithFixedDegreeCarrier_2 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ inrInlShape_2 P j f i = E (inrInl_6 (P.shape f).real) * ∏ k, E (inrInl_16 j f k) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [powEq_21, Finset.prod_comm]
  simp only [powEq_21]
/-- 由整数约束推出inrInlShape_2的上界。 -/
theorem addBound_136 [Fintype φ] (P : ShapeKind s r φ) (j : Fin (s + 1)) (f : φ) (i : ArithFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : ArithFixedDegreeCarrier_2 s r φ, derEqSeries a 1 b ≤ 1 := fun a b => by
    unfold derEqSeries; split_ifs <;> omega
  calc inrInlShape_2 P j f i
      = derEqSeries (inrInl_6 (P.shape f).real) 1 i + ∑ k, derEqSeries (inrInl_16 j f k) 1 i := by
        simp [inrInlShape_2, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp
end CardCondEvalCond_3
open CardCondEvalCond_3 in
/-- 用外延性验证CardCondEvalCond_3。 -/
theorem shapeAux : CardCondEvalCond_3 := by
  intro hF hLinearIndependentGt hJA hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z elimSym_2 hU hjacImpl ev δ j f l i
  have hδ : δ ≠ 0 := hD hLinearIndependentGt hJA s r D W T θ e t g φ P 𝓛 hS F c z hU hjacImpl
  obtain ⟨hvAux, hElimEq_2⟩ := elimSym_2
  obtain ⟨-, -, hj⟩ := hElimEq_2 f
  obtain ⟨hradAux, htriAux, hfr, -⟩ := hj j
  obtain ⟨-, hUuImpl, hPullEqCover⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let matA20 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let mat19 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (hLinearIndependentGt s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => by
    simp [polyAux, derivationAux_2, algHomLiftEquiv]).1 j
  have hM : (matrixPoly P 𝓛 j f).map ev = mat19 * matA20 := by
    ext l k
    simp only [Matrix.map_apply, matrixPoly, map_mul, map_pow, valuationEqEq_39, sizeEq_9 c z hvAux,
      hframe, Matrix.mul_apply, Matrix.of_apply, mat19, matA20, ev]
    exact hfr l k
  have hB : (matrixPoly_2 𝓛 j f).map ev = matA20 := by
    ext i k
    simp only [Matrix.map_apply, matrixPoly_2, Matrix.of_apply, ev, unfoldLe_5, matA20]
    split_ifs with hik
    · rfl
    · exact (htriAux (i, k) (lt_of_not_ge hik)).symm
  have hdetAux : matA20.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => htriAux (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixPoly_2 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map ev = matA20.det • mat19 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (polyAux_13 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [polyAux_13, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      unfoldEqAux_10 c P z j f i (hradAux · i), unfoldLe_5, le_refl, ite_true]
    simp only [Matrix.smul_apply, mat19, Matrix.of_apply, hdetAux, smul_eq_mul]
    ring
  have hN : ∀ k, inrInlShape_2 P j f k ≤ stageMultiplicity g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := addBound_136 P j f k
    unfold stageMultiplicity
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (polyAux_4 P 𝓛 k) ^ stageMultiplicity g = 1 := by
    have hPolyEq : δ = ∏ k, ev (polyAux_4 P 𝓛 k) ^ stageMultiplicity g := by
      simp only [δ, ev, polynomialMvPoly_5, map_prod, map_pow]
    rw [← hPolyEq]
    exact inv_mul_cancel₀ hδ
  have hValEq := hF F _ (fun k => ev (polyAux_4 P 𝓛 k)) (stageMultiplicity g) (inrInlShape_2 P j f) δ⁻¹
    (ev (polyAux_13 P 𝓛 j f l i)) hN hinv
  rw [prodEqShape, hnum] at hValEq
  have hdiag : ∀ k, ev (polyAux_4 P 𝓛 (inrInl_16 j f k)) = z.b j f (k, k) := fun k => by
    simp [polyAux_4, inrInl_16, ev, unfoldLe_5]
  have hunif : ev (polyAux_4 P 𝓛 (inrInl_6 (P.shape f).real)) = u := by
    simp [polyAux_4, inrInl_6, ev, valuationEqEq_39, u, κ]
  simp only [hdiag, hunif] at hValEq
  have hNeA : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (hUuImpl _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (hPullEqCover j).2 f k)
  show ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyAux_13 P 𝓛 j f l i)) / δ = _
  have htRank : ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyAux_13 P 𝓛 j f l i)) =
      ev (polyAux_13 P 𝓛 j f l i) * ∏ k, ev
          (polyAux_4 P 𝓛 k) ^ (stageMultiplicity g - inrInlShape_2 P j f k) := by
    simp [basicOpenEqPresheaf, ev]
  rw [div_eq_inv_mul, htRank, hnum]
  apply mul_right_cancel₀ hNeA
  linear_combination hValEq
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由cardCond_15推出该结论。 -/
theorem cardCondHcardKey : CardCondLenCondCond_2 :=
  cardCond_15 cardEqLeAddRight boundedDegreeMulLeMulRight hsizeBddDegree powLePowRightPowBound
      shapeNatAbs boundedDegreeMatrixPoly boundedDegreeCoord hcardKey arithmeticFixedDegree_14 prodEqMulOne
          ringHomMapDet matrixDependentRingHom elimMapSum leSelfPowTwoNeZero dsimpHk
              mulCommMapProd keyDerivation oneLePowFree evalEqDerivationCoord inrInl_19
                  mapProdProdNeZeroIff dsimpAux shapeAux
end Arithmetic.FixedDegree
end
