import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 -/

section -- P.M80082
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
section Defs
variable (p : ℕ) [Fact p.Prime]
/-- 用维特向量定义 dep6。 -/ def dep6 : MvPolynomial (Fin 2) (PFC p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (PFC p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (PFC p) S]
/-- 用系数定义 addZeroUnfold。 -/ def addZeroUnfold (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
/-- 用代入值定义 natDegreeLtDerivative。 -/ def natDegreeLtDerivative (B A : MvPolynomial (Fin 2) (PFC p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * addZeroUnfold x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
/-- 要求存在 δ 使 B.IsHomogeneous δ。 -/ def EtaleCoordinatesCond_8 (B A : MvPolynomial (Fin 2) (PFC p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
/-- 给出 submodSubfield_25 的逐点定义。 -/ def submodSubfield_25 {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (PFC p) (ExpSr p 2 ι) := ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (PFC p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} * (smDep p _ _ 1 D ⊓ smDep p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs
/-- 用乘方定义 FrameTopSideSideData。 -/ abbrev FrameTopSideSideData (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
/-- 用Fin定义 IhCases。 -/ abbrev IhCases (r : ℕ) : Type := Fin 2 ⊕ FrameTopSideSideData r × Fin 5
namespace FrameTopSideSideData
variable {r : ℕ} (f : FrameTopSideSideData r)
/-- 以 f.elim (·.1) id 定义此量。 -/ def fldE : Fin 3 := f.elim (·.1) id
/-- 以 f.elim (·.2.1) fun _ => false 定义此量。 -/ def shift : Bool := f.elim (·.2.1) fun _ => false
/-- 给出 e 的逐点定义。 -/ def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
/-- 以 f.elim (fun x => x.2.2.2) fun _ => r 定义此量。 -/ def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
/-- 给出 expBd 的逐点定义。 -/ def expBd : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
/-- 以 X (.inr (f, i)) 定义此量。 -/ def szZMod (i : Fin 5) : MvPolynomial (IhCases r) ℤ := X (.inr (f, i))
/-- 用和定义 computableGt。 -/ def computableGt : MvPolynomial (IhCases r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.fldE
/-- 用X定义 snd。 -/ def snd : MvPolynomial (IhCases r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.fldE
/-- 以 if f.shift then f.szZMod 3 else 1 定义此量。 -/ def mvPE : MvPolynomial (IhCases r) ℤ := if f.shift then f.szZMod 3 else 1
/-- 根据条件分段定义 top。 -/ def top : MvPolynomial (IhCases r) ℤ := if f.shift then f.szZMod 3 * f.computableGt - f.szZMod 4 * f.snd else f.computableGt
/-- 用乘方定义 factorizationRelation。 -/ def factorizationRelation : MvPolynomial (IhCases r) ℤ :=
  (f.szZMod 2 * f.top) ^ f.e - f.szZMod 0 ^ f.k * (f.szZMod 1 * (f.mvPE * f.snd)) ^ f.e
/-- 用f.computableGt定义 natDeg。 -/ def natDeg : Fin 6 → MvPolynomial (IhCases r) ℤ := ![f.computableGt, f.snd, f.top, f.szZMod 0, f.szZMod 1, f.szZMod 2]
/-- 根据条件分段定义 inlAux_13。 -/ def inlAux_13 : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.expBd 0, f.expBd 1, f.expBd 2]
/-- 用乘方定义 lead。 -/ def lead : MvPolynomial (IhCases r) ℤ := f.mvPE ^ 2 * f.szZMod 2 ^ f.e * f.top ^ (f.e - 1)
/-- 根据条件分段定义 shiftExpBound。 -/ def shiftExpBound : ℕ := (if f.shift then 14 else 0) + f.e * f.expBd 2 + (f.e - 1) * f.inlAux_13 2
/-- 以 f.e * o 5 + (f.e - 1) * o 2 定义此量。 -/ def leastShift (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
/-- 将 nonneg、least 等组织成一组数据。 -/ structure LeastShiftRelSymbolData (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  mvP4 : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end FrameTopSideSideData
/-- 给出 expBd 的逐点定义。 -/ def expBd (r : ℕ) : IhCases r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.expBd x.2
/-- 以 8 * (r + 1) ^ 3 定义此量。 -/ def symbolAux (r : ℕ) : ℕ := 8 * (r + 1) ^ 3
/-- 要求 (dep6 p).IsHomogeneous p 等条件。 -/ def PrimeDepCond_10 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (dep6 p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (x y : WittVector p S), (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (dep6 p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
/-- 要求存在满足乘方条件的 B、A。 -/ def PrimeMvPolyCond_65 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (PFC p)) (c : PFC p), c ≠ 0 ∧
  (∀ i, EtaleCoordinatesCond_8 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * dep6 p) ∧ B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
/-- 用存在条件刻画与维特向量有关的性质。 -/ def SpacePts : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (PFC p),
  (∀ i v, EtaleCoordinatesCond_8 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (a b : WittVector p S) i v,
    natDegreeLtDerivative (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = natDegreeLtDerivative (B i 0) (A i 0) a b) ∧
  ∀ a b : WittVectorSubfieldCarrier p, IsUnit (a * b * (a + b)) → ∃ i, natDegreeLtDerivative (B i 0) (A i 0) a b ≠ 0
/-- 规定多元多项式所需满足的全称条件。 -/ def PrimeMvPolyCond_32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : ExpSr p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → mvPolySubfield p 2 Λ * P ∈ smDep p _ _ 1 D →
  mvPolySubfield p 2 Λ * P ∈ submodSubfield_25 p w g m o D E V ⊔ submodAux_57 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  InfinitePlaceFinitePlaceCond p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
/-- 规定多元多项式所需满足的全称条件。 -/
def NumFieldFinrankCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : FrameTopSideSideData r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (PFC p)), p ≠ 2 → f.e < p → EtaleCoordinatesCond_8 B A → (∀ v, f.LeastShiftRelSymbolData (o v) (G v)) →
  natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ smDep p _ (PFC p) 1 3 ∧
  mvPolySubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ smDep p _ (PFC p) 1 (symbolAux r) ⊓
    (submodSubfield_25 p (expBd r) f.natDeg f.inlAux_13 o (symbolAux r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
      (fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ submodAux_57 p 2 (symbolAux r) FrameTopSideSideData.factorizationRelation)
/-- 用存在条件刻画与素因子分解有关的性质。 -/ def ModelAlgIccCond : Prop := ∀ (r T k : ℕ) (f : FrameTopSideSideData r), 0 < T → 50 * T * symbolAux r ≤ k →
  (∀ l, 0 < expBd r l ∧ expBd r l ≤ k) ∧ (∃ D, IsForm k (expBd r) f.factorizationRelation D) ∧ IsForm k (expBd r) (f.lead ^ T) (T * f.shiftExpBound) ∧
  (∀ s, (f.natDeg s).totalDegree ≤ 2 ∧ (f.natDeg s).IsWeightedHomogeneous (expBd r) (f.inlAux_13 s)) ∧ ∀ ψ : Fin 6 → Fin (T * symbolAux r + 1),
    IsForm k (expBd r) (∏ s, f.natDeg s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.inlAux_13 s)
/-- 要求满足 PrimeMvPolyCond_65。 -/ def SymbolCond : Prop := PrimeDepCond_10 → PrimeMvPolyCond_65
/-- 要求满足 SpacePts。 -/ def CardH : Prop := PrimeDepCond_10 → PrimeMvPolyCond_65 → SpacePts
/-- 要求满足 NumFieldFinrankCond_27。 -/ def ArithFixedDegreeCond_4 : Prop := PrimeDepCond_10 → NumFieldFinrankCond_27
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M88191
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (PFC p) S]
/-- 证明 (x * y).coeff 0 = x.coeff 0 * y.coeff 0。 -/ theorem coeffEq_46 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y
/-- 证明 (x ^ e).coeff 0 = x.coeff 0 ^ e。 -/ theorem coeffEq_4 (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e
/-- 证明 (-x).coeff 0 = -x.coeff 0。 -/ theorem coeffEq_362 (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x
/-- 证明 (x - y).coeff 0 = x.coeff 0 - y.coeff 0。 -/ theorem coeffEq_99 (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y
variable (hs : PrimeDepCond_10) (hp : p ≠ 2)
include hs hp
/-- 求出 (x + y).coeff 1 的等价表达式。 -/ theorem coeffEq_13 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (dep6 p) := ((hs p hp).2 S x y).1
/-- 求出 (x * y).coeff 1 的等价表达式。 -/ theorem powerSeriesEq_3 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := ((hs p hp).2 S x y).2.1
/-- 求出 (x - y).coeff 1 的等价表达式。 -/ theorem coeffEq_146 (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (dep6 p) := by
  rw [sub_eq_add_neg, coeffEq_13 hs hp, ((hs p hp).2 S y y).2.2, coeffEq_362, ← sub_eq_add_neg]
/-- 求出 (x ^ (e + 1)).coeff 1 的等价表达式。 -/ theorem powerSeriesEq_10 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, powerSeriesEq_3 hs hp, ih, coeffEq_4, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring
/-- 改写后证明代入值的等式。 -/ theorem coeffEq_2 [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * addZeroUnfold L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 - m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (dep6 p) := by
  have hpowA : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [coeffEq_146 hs hp, powerSeriesEq_3 hs hp, powerSeriesEq_3 hs hp, powerSeriesEq_10 hs hp, powerSeriesEq_10 hs hp]
  simp only [coeffEq_99, coeffEq_46, coeffEq_4]
  rw [sub_pow_char, mul_pow, mul_pow, hpowA, hpowA]
  simp only [addZeroUnfold]
  ring
section ExpSr
variable {ι : Type}
omit hs hp
/-- 为类型推断提供 CharP 实例。 -/ instance instCharPAux : CharP (ExpSr p 2 ι) p := inferInstance
/-- 化简后得到多元多项式的等式。 -/ theorem symbolEqElimInr_2 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : inrE fun _ : ι => 2) := by
  simp [symbol, aevalId]; rfl
/-- 化简后得到多元多项式的等式。 -/ theorem symbolEqElimInr (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : inrE fun _ : ι => 2) := by
  simp [symbol, aevalId]; rfl
/-- 求出 mvPolySubfield p 2 f 的等价表达式。 -/ theorem evalEq_112 (f : MvPolynomial ι ℤ) : mvPolySubfield p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (ExpSr p 2 ι) (z : ZMod p) ^ p = ZMod.castHom (dvd_refl p) (ExpSr p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : ExpSr p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := ExpSr p 2 ι)) z
    rw [hw, h1]
    simp [mvPolySubfield, grpOver]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [mvPolySubfield, map_add, map_add, ← mvPolySubfield, ← mvPolySubfield, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [mvPolySubfield, map_mul, map_mul, ← mvPolySubfield, hf, hs, coeffEq_46, mul_pow, symbolEqElimInr_2]
    congr 1
    rw [map_X, grpOver, aeval_X]
    simp [aevalId]
    rfl
/-- 求出 idlEqP p ω (Finsupp.single v k) 的等价表达式。 -/ theorem finsuppEqMul (ω : ι → ℝ) (v : inrE fun _ : ι => 2) (k : ℕ) :
    idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 改写后证明左端元素属于 smDep p _ (PFC p) ω γ。 -/ theorem mvPolyMembership_6 {ω : ι → ℝ} {γ : ℝ} (v : inrE fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * natBd p v) ≤ γ) :
    (X v ^ k : ExpSr p 2 ι) ∈ smDep p _ (PFC p) ω γ := by
  rw [depIffSupp]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]; exact h
/-- 改写后证明左端元素属于 smDep3 p _ (PFC p) ω γ。 -/ theorem depMemSubmodDep_11 {ω : ι → ℝ} {γ : ℝ} (v : inrE fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * natBd p v)) :
    (X v ^ k : ExpSr p 2 ι) ∈ smDep3 p _ (PFC p) ω γ := by
  rw [depIffSupp3]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]; exact h
/-- 清除分母后证明 natBd p v = 1 / p。 -/ theorem valueEqZero_133 (v : inrE fun _ : ι => 2) (h : v.1.2 = 0) : natBd p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd, h]; field_simp; ring
/-- 清除分母后证明 natBd p v = 1。 -/ theorem idealLeOne_2 (v : inrE fun _ : ι => 2) (h : v.1.2 = 1) : natBd p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd, h]; field_simp
end ExpSr
section Rel
variable {ι κ : Type}
omit hs hp
/-- 逐步推得左端元素属于 submodAux_57 p 2 k ρ。 -/ theorem symbolMemSubmod_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ExpSr p 2 ι}
    (hQ : Q ∈ smDep p _ (PFC p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ submodAux_57 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : inrE fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * natBd p v) = 1 := by
    rw [valueEqZero_133 v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨depMemSubmodDep_11 v p hd.ge, mvPolyMembership_6 v p (hd.le.trans (by exact_mod_cast hk))⟩, ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)
/-- 逐步推得左端元素属于 submodAux_57 p 2 k ρ。 -/ theorem symbolMemSubmod {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ExpSr p 2 ι}
    (hQ : Q ∈ smDep p _ (PFC p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ submodAux_57 p 2 k ρ := by
  let v : inrE fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * natBd p v) = 1 := by rw [idealLeOne_2 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨depMemSubmodDep_11 v 1 hd.ge, mvPolyMembership_6 v 1 (hd.le.trans (by exact_mod_cast hk))⟩, ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel
end Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
end
end

section -- P.M22377
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : ExpSr p 2 ι}
/-- 给出 smDep p (fun _ : ι => 2) (PFC p) ω γ 的上界。 -/ theorem qMemDep_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => 2) (PFC p) ω γ ≤ smDep p (fun _ : ι => 2) (PFC p) ω γ' := fun _ hQ a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明 aeval ![x, y] F ∈ N ^ δ。 -/ theorem aevalMemPow {N : Submodule (PFC p) (ExpSr p 2 ι)} {F : MvPolynomial (Fin 2) (PFC p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))
/-- 化简后得到左端元素属于 smDep p _ (PFC p) ω 0。 -/ theorem depMembership_8 (ω : ι → ℝ) : (1 : ExpSr p 2 ι) ∈ smDep p _ (PFC p) ω 0 := by
  simpa using powDep (zero_mem (smDep p (fun _ : ι => 2) (PFC p) ω 0)) 0
/-- 给出 smDep p (fun _ : ι => 2) (PFC p) ω c ^ δ 的上界。 -/ theorem submodDepBound_5 (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    smDep p (fun _ : ι => 2) (PFC p) ω c ^ δ ≤ smDep p (fun _ : ι => 2) (PFC p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (depMembership_8 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mulDep (ih h) h'
variable (p w g m o) in
/-- 给出 submodSubfield_42 的逐点定义。 -/ def submodSubfield_42 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PFC p) (ExpSr p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s), Submodule.span (PFC p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (smDep p _ _ 1 D ⊓ smDep p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
variable (p w g m o) in
/-- 给出 submodSubfield_43 的逐点定义。 -/ def submodSubfield_43 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PFC p) (ExpSr p 2 ι) :=
  submodSubfield_42 p w g m o (D / p) (E / p) fun v => V v / p
/-- 给出 submodSubfield_42 p w g m o k E V 的上界。 -/ theorem submodSubfieldBound_6 (k : ℕ) : submodSubfield_42 p w g m o k E V ≤ submodSubfield_25 p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun hvAux =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le hvAux le_rfl))
/-- 逐步推得 x ∈ submodSubfield_42 p w g m o D' E' V'。 -/
theorem xMemSubmodSubfield (hx : x ∈ submodSubfield_42 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submodSubfield_42 p w g m o D' E' V' := by
  refine (show submodSubfield_42 p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun hvAux => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (hvAux v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (qMemDep_5 hD) (qMemDep_5 (by linarith)) hy)
/-- 用线性估计证明子域的归属条件。 -/ theorem submodSubfieldGtAdd (hx : x ∈ submodSubfield_42 p w g m o D E V) (hy : y ∈ submodSubfield_42 p w g m o D' E' V') :
    x * y ∈ submodSubfield_42 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show submodSubfield_42 p w g m o D E V * submodSubfield_42 p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [submodSubfield_42, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun hvAux => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [hvAux v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) = ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨mulDep hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine qMemDep_5 (le_of_eq ?_) (mulDep hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
/-- 改写后证明子域的归属条件。 -/ theorem submodSubfieldGtZero (hD : 0 ≤ D) (h : x ∈ smDep p _ (PFC p) 1 D) (h' : x ∈ smDep p _ (PFC p) (fun l => (w l : ℝ)) E) :
    x ∈ submodSubfield_42 p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩
/-- 用归纳法证明子域的比较关系。 -/
theorem submodSubfieldBound_9 (δ : ℕ) : submodSubfield_42 p w g m o D E V ^ δ ≤ submodSubfield_42 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (submodSubfieldGtZero le_rfl (depMembership_8 _) (depMembership_8 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => submodSubfieldGtAdd (ih h) h'
/-- 证明子域的归属条件。 -/ theorem submodSubfieldGtMul (hx : x ∈ submodSubfield_42 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submodSubfield_42 p w g m o (δ * D) (δ * E) fun v => δ * V v := submodSubfieldBound_9 δ (Submodule.pow_mem_pow _ hx δ)
/-- 证明 x ∈ submodSubfield_43 p w g m o D' E' V'。 -/
theorem xMemSubmodSubfield_2 (hx : x ∈ submodSubfield_43 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submodSubfield_43 p w g m o D' E' V' :=
  xMemSubmodSubfield hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)
/-- 化简后得到子域的归属条件。 -/ theorem mulGt_2 (hx : x ∈ submodSubfield_43 p w g m o D E V) (hy : y ∈ submodSubfield_43 p w g m o D' E' V') :
    x * y ∈ submodSubfield_43 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [submodSubfield_43, add_div] using submodSubfieldGtAdd hx hy
/-- 化简后得到子域的归属条件。 -/ theorem adjoinRootEqAlgebraMap (hx : x ∈ submodSubfield_43 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submodSubfield_43 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [submodSubfield_43, mul_div_assoc] using submodSubfieldGtMul hx δ
/-- 给出 submodSubfield_43 p w g m o D E V ^ p 的上界。 -/
theorem submodSubfieldBound_7 : submodSubfield_43 p w g m o D E V ^ p ≤ submodSubfield_42 p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [submodSubfield_43, mul_div_cancel₀ _ hp] using
    submodSubfieldBound_9 (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p
/-- 证明 x ^ p ∈ submodSubfield_42 p w g m o D E V。 -/
theorem mvPNeIsHom (hx : x ∈ submodSubfield_43 p w g m o D E V) : x ^ p ∈ submodSubfield_42 p w g m o D E V :=
  submodSubfieldBound_7 (Submodule.pow_mem_pow _ hx p)
/-- 改写后证明子域的归属条件。 -/ theorem symbolGt (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ submodSubfield_43 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨qMemDep_5 (by positivity) (depMembership_8 _), qMemDep_5 (by simp [Pi.single_apply]) (depMembership_8 _)⟩
  simp [Pi.single_apply, pow_ite]
/-- 改写后证明系数的归属条件。 -/ theorem symbolMemSubmodDep (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ smDep p _ (PFC p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ smDep p _ (PFC p) ω (ω l) := by
  have hX : ∀ (v : inrE fun _ : ι => 2) {c : ℝ}, natBd p v = c → (X v : ExpSr p 2 ι) ∈ smDep p _ (PFC p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using mvPolyMembership_6 (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (valueEqZero_133 _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (idealLeOne_2 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [symbolEqElimInr_2, symbolEqElimInr]
  exact ⟨h₀, h₁⟩
/-- 证明子域的归属条件。 -/ theorem symbolGtZero (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ submodSubfield_43 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ submodSubfield_42 p w g m o 1 (w l) fun _ => 0 :=
  ⟨xMemSubmodSubfield (submodSubfieldGtZero (D := 1 / p) (by positivity) (symbolMemSubmodDep 1 l).1 (symbolMemSubmodDep (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le, submodSubfieldGtZero zero_le_one (symbolMemSubmodDep 1 l).2 (symbolMemSubmodDep (fun l => (w l : ℝ)) l).2⟩
/-- 用线性估计证明子域的归属条件。 -/ theorem coeffGtMul (hs : PrimeDepCond_10) (hp : p ≠ 2) {z : WittVector p (ExpSr p 2 ι)}
    (h₀ : z.coeff 0 ∈ submodSubfield_43 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ submodSubfield_42 p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ submodSubfield_42 p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [powerSeriesEq_10 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldGtMul (mvPNeIsHom h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith
end Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
end
end

section -- P.M10239
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.HomFalseNeTrueTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm NumFieldFinrankCond_27
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : FrameTopSideSideData r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}
/-- 求出 symbol p 2 (x * y) 的等价表达式。 -/ private theorem symbolEq_3 (x y : MvPolynomial (IhCases r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _
/-- 证明 symbol p 2 (x ^ k) = symbol p 2 x ^ k。 -/ private theorem symbolEq_7 (x : MvPolynomial (IhCases r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _
/-- 求出 symbol p 2 (x - y) 的等价表达式。 -/ private theorem symbolEq_10 (x y : MvPolynomial (IhCases r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _
/-- 改写后证明系数的归属条件。 -/ private theorem symbolMemSubmodDep_4 : (symbol p 2 f.computableGt).coeff 0 ∈ smDep p _ (PFC p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ smDep p _ (PFC p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ smDep p _ (PFC p) 1 1 := by
  have ha := symbolMemSubmodDep (p := p) 1 (Sum.inl 0 : IhCases r)
  have hb := symbolMemSubmodDep (p := p) 1 (Sum.inl 1 : IhCases r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ)).coeff 0 ∈ smDep p _ (PFC p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold FrameTopSideSideData.computableGt FrameTopSideSideData.snd
  generalize f.fldE = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]
/-- 借助整数运算证明和的比较关系。 -/ private theorem addLtCard : f.e * f.expBd 2 = f.k * f.expBd 0 + f.e * f.expBd 1 ∧ f.expBd 3 = 7 ∧ f.expBd 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ symbolAux r := by
  have h : symbolAux r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold symbolAux; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show FrameTopSideSideData.e (.inl x) * (21 * FrameTopSideSideData.k (.inl x) + 20) =
        FrameTopSideSideData.k (.inl x) * (7 * FrameTopSideSideData.e (.inl x)) + FrameTopSideSideData.e (.inl x) * (14 * FrameTopSideSideData.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega
/-- 选取 u 使 f.inlAux_13 2 = u + 1。 -/ private theorem inlEqExpBound (hs : PrimeDepCond_10) (hp : p ≠ 2) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    ∃ (u : ℕ) (Z : ExpSr p 2 (IhCases r)), f.inlAux_13 2 = u + 1 ∧ f.shiftExpBound = 2 * u + f.e * f.expBd 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.mvPE).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 u fun _ => 0) ∧
      (symbol p 2 f.mvPE).coeff 0 ∈ smDep p _ (PFC p) 1 (1 / p) ∧ (symbol p 2 f.mvPE).coeff 1 ∈ smDep p _ (PFC p) 1 1 ∧
      Z ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.mvPE).coeff 0 ^ p) ^ 2 * addZeroUnfold (symbol p 2 f.computableGt) (symbol p 2 f.snd) =
        addZeroUnfold (symbol p 2 f.top) (symbol p 2 f.mvPE * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.mvPE = 1 := by
      rw [FrameTopSideSideData.mvPE, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [FrameTopSideSideData.inlAux_13, hf], by simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.inlAux_13, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact xMemSubmodSubfield (submodSubfieldGtZero le_rfl (depMembership_8 _) (depMembership_8 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact qMemDep_5 (by positivity) (depMembership_8 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, FrameTopSideSideData.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul, (add_zero)]
  · obtain ⟨-, w₃, w₄, -⟩ := addLtCard f
    have hu : f.mvPE = f.szZMod 3 := by rw [FrameTopSideSideData.mvPE, hf, if_pos rfl]
    have ht : f.top = f.szZMod 3 * f.computableGt - f.szZMod 4 * f.snd := by rw [FrameTopSideSideData.top, hf, if_pos rfl]
    have hε := symbolGtZero (p := p) (w := expBd r) (g := f.natDeg) (m := f.inlAux_13) (o := o) (.inr (f, 3))
    have hA := symbolGtZero (p := p) (w := expBd r) (g := f.natDeg) (m := f.inlAux_13) (o := o) (.inr (f, 4))
    have hd := symbolMemSubmodDep (p := p) 1 (.inr (f, 3) : IhCases r)
    rw [show expBd r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show expBd r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 1 :=
      xMemSubmodSubfield_2 (symbolGt (g := f.natDeg) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 1 := symbolGt (g := f.natDeg) 1
    have z₁ := submodSubfieldGtAdd (submodSubfieldGtMul (mvPNeIsHom hl') 2) (sub_mem (submodSubfieldGtAdd (mvPNeIsHom hA.1) hε.2) (submodSubfieldGtAdd (mvPNeIsHom hε.1) hA.2))
    have z₂ := submodSubfieldGtAdd (mvPNeIsHom (mulGt_2 hε.1 hl'))
      (submodSubfieldBound_7 (aevalMemPow (hs p hp).1 (mulGt_2 hε.1 hl) (neg_mem (mulGt_2 hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [FrameTopSideSideData.inlAux_13, hf], by simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.inlAux_13, hf], hε.1, hd.1, hd.2,
      (add_mem) (xMemSubmodSubfield z₁ (by norm_num) (by norm_num) fun v => ?_) (xMemSubmodSubfield z₂ (by norm_num) (by norm_num) fun v => ?_), ?_⟩
    · have := (hg v).mvP4.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).mvP4.2.2.2 hf]
    · simp only [FrameTopSideSideData.szZMod, symbolEq_10, symbolEq_3, addZeroUnfold, coeffEq_146 hs hp, powerSeriesEq_3 hs hp, coeffEq_46,
        coeffEq_99, sub_pow_char, mul_pow]
      ring
/-- 用线性估计证明子域的归属条件。 -/ private theorem coeffGtAdd (hs : PrimeDepCond_10) (hp : p ≠ 2) {n L Y E M : WittVector p (ExpSr p 2 (IhCases r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 b fun v => o v 3)
    (hCoeffMemExpBound_2 : Y.coeff 1 ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 c fun v => o v 4)
    (hCoeffMemBd : E.coeff 1 ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 - (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1), -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (dep6 p) ∈
      submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [powerSeriesEq_3 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), coeffEq_46, coeffEq_4, coeffEq_4, coeffEq_4]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldGtAdd (mvPNeIsHom hM) (submodSubfieldGtMul (mvPNeIsHom hL) (e + 1)))
      (coeffGtMul hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvP4.2.2.1]]
  · refine xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldGtMul (mvPNeIsHom hM) (e + 2)) (submodSubfieldGtAdd (mvPNeIsHom (adjoinRootEqAlgebraMap hY k))
      (coeffGtMul hs hp hE hCoeffMemBd (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvP4.2.1, rel v]]
  · refine xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldGtMul (mvPNeIsHom hM) (e + 2)) (submodSubfieldGtAdd (mvPNeIsHom (adjoinRootEqAlgebraMap hE (e + 1)))
      (coeffGtMul hs hp hY hCoeffMemExpBound_2 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvP4.1, rel v]]
  · refine xMemSubmodSubfield (submodSubfieldGtAdd (mvPNeIsHom hM) (submodSubfieldBound_7 (aevalMemPow (hs p hp).1
      (xMemSubmodSubfield_2 (mulGt_2 (adjoinRootEqAlgebraMap hn (e + 1)) (adjoinRootEqAlgebraMap hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (mulGt_2 (mulGt_2 (adjoinRootEqAlgebraMap hY k) (adjoinRootEqAlgebraMap hE (e + 1))) (adjoinRootEqAlgebraMap hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith, by linarith [(hg v).mvP4.1, (hg v).nonneg 3, rel v]]
/-- 清除分母后证明子域的归属条件。 -/ private theorem aevalGt_18 (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) {B : MvPolynomial (Fin 2) (PFC p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.computableGt).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ smDep p _ (PFC p) 1 1 ∧
    ∀ x ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o (symbolAux r - 1) (f.shiftExpBound + 2)
      fun v => f.leastShift (o v) + G v, aeval ![(symbol p 2 f.computableGt).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        submodSubfield_25 p (expBd r) f.natDeg f.inlAux_13 o (symbolAux r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
          fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, hSymbol_58, -⟩ := symbolMemSubmodDep_4 (p := p) f
  have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 1 :=
    xMemSubmodSubfield_2 (symbolGt (g := f.natDeg) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 1 := symbolGt (g := f.natDeg) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨qMemDep_5 (by linarith) (submodDepBound_5 _ _ δ (aevalMemPow hB dl hSymbol_58)), fun x hx => submodSubfieldBound_6 _
    (xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldBound_9 δ (aevalMemPow hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]
/-- 改写后证明子域的等式。 -/ private theorem symbolEq_8 {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.factorizationRelation = symbol p 2 (f.szZMod 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.szZMod 0) ^ f.k * symbol p 2 (f.szZMod 1) ^ (e + 1) * (symbol p 2 f.mvPE * symbol p 2 f.snd) ^ (e + 1) ∧
    mvPolySubfield p 2 f.lead = ((symbol p 2 f.mvPE).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.szZMod 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [FrameTopSideSideData.factorizationRelation, he]
    simp only [symbolEq_10, symbolEq_3, symbolEq_7]
    ring
  · rw [evalEq_112, FrameTopSideSideData.lead, he, Nat.add_sub_cancel]
    simp only [symbolEq_3, symbolEq_7, coeffEq_46, coeffEq_4]
    ring
/-- 求出 c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) 的等价表达式。 -/
private theorem sumEqRange {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift
/-- 用线性估计证明子域的归属条件。 -/ theorem leadMemExpBound (hs : PrimeDepCond_10) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (PFC p)}
    (hh : EtaleCoordinatesCond_8 B A) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    mvPolySubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈
    submodSubfield_25 p (expBd r) f.natDeg f.inlAux_13 o (symbolAux r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
      (fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ submodAux_57 p 2 (symbolAux r) FrameTopSideSideData.factorizationRelation := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨dBImpl, castAddNatAdd_2⟩ := aevalGt_18 f hg hB δ₁ δ₂
  obtain ⟨-, hAevalGt_6⟩ := aevalGt_18 f hg hA δ₁ δ₂
  obtain ⟨u, Z, hMinpolyEq_7, hSymbol_84, hU, hSymbol_72, hSymbol_63, hZImpl, hW⟩ := inlEqExpBound f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := addLtCard f
  obtain ⟨-, hSymbol_73, dl₁⟩ := symbolMemSubmodDep_4 (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := symbolEq_8 (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 0 := symbolGt (g := f.natDeg) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (1 : ℕ) fun v => o v 1 := symbolGt (g := f.natDeg) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (u + 1) fun v => o v 2 :=
    xMemSubmodSubfield_2 (symbolGt (g := f.natDeg) 2) le_rfl (by rw [hMinpolyEq_7, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.szZMod 2)).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (f.expBd 2) fun v => o v 5 := symbolGt (g := f.natDeg) 5
  have hM : (symbol p 2 f.mvPE * symbol p 2 f.snd).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 2 (u + 1) fun v => o v 1 := by
    rw [coeffEq_46]
    exact xMemSubmodSubfield_2 (mulGt_2 hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := submodSubfieldGtAdd (mvPNeIsHom (adjoinRootEqAlgebraMap hn (e + 1))) (submodSubfieldGtMul (mvPNeIsHom hL) e)
  rw [← coeffEq_4 (symbol p 2 (f.szZMod 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step hSymbol_84 he
  have step8 : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ symbolAux r := by exact_mod_cast step
  have hExpBoundEq_3 : (f.shiftExpBound : ℝ) = 2 * u + (e + 1) * f.expBd 2 + e * (u + 1) := by exact_mod_cast hSymbol_84
  have order : ∀ v, f.leastShift (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [FrameTopSideSideData.leastShift, hfe, Nat.cast_succ, add_sub_cancel_right]
  have pairwiseEqInjOn : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).mvP4.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).mvP4.2.2.2 hf]
  have t₀ := castAddNatAdd_2 _ (xMemSubmodSubfield (submodSubfieldGtAdd hN hZImpl) (by push_cast; linarith only [step8, e₁, k₁])
    (by push_cast; linarith only [hExpBoundEq_3]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.szZMod 0)).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (f.expBd 0) fun v => o v 3 := symbolGt (g := f.natDeg) 3
  have hE : (symbol p 2 (f.szZMod 1)).coeff 0 ∈ submodSubfield_43 p (expBd r) f.natDeg f.inlAux_13 o 1 (f.expBd 1) fun v => o v 4 := symbolGt (g := f.natDeg) 4
  have second : ∀ i, (symbol p 2 (f.szZMod i)).coeff 1 ∈ submodSubfield_42 p (expBd r) f.natDeg f.inlAux_13 o 1 (f.expBd i) fun _ => 0 := fun i =>
    (symbolGtZero (p := p) (w := expBd r) (g := f.natDeg) (m := f.inlAux_13) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.expBd 2 = f.k * f.expBd 0 + (e + 1) * f.expBd 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := castAddNatAdd_2 _ (xMemSubmodSubfield (coeffGtAdd f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [step8]) (by linarith only [hExpBoundEq_3]) fun v => by linarith only [order v])
  have t₂ := hAevalGt_6 _ (xMemSubmodSubfield (submodSubfieldGtAdd (submodSubfieldGtAdd (submodSubfieldGtMul (mvPNeIsHom hU) 2) hN) (submodSubfieldGtAdd (mvPNeIsHom hl) (mvPNeIsHom hl')))
    (by push_cast; linarith only [step8, e₁, k₁]) (by push_cast; linarith only [hExpBoundEq_3])
    fun v => by push_cast; linarith only [order v, pairwiseEqInjOn v])
  have s₀ := symbolMemSubmod_2 (p := p) (k := symbolAux r) (by omega) FrameTopSideSideData.factorizationRelation f
    (qMemDep_5 (by rw [pp]; linarith only [step8, e₁, k₁]) (mulDep dBImpl
      (add_mem (mulDep (powDep hSymbol_72 p) dl₁) (mulDep (powDep hSymbol_73 p) hSymbol_63))))
  have s₁ := symbolMemSubmod (p := p) (k := symbolAux r) (by omega) FrameTopSideSideData.factorizationRelation f
    (qMemDep_5 (by rw [mul_add, pp]; linarith only [step8, e₁, k₁]) (mulDep dBImpl (powDep (mulDep hSymbol_72 hSymbol_73) p)))
  rw [← powerSeriesEq_3 hs hp] at s₀
  rw [← coeffEq_46] at s₁
  have key := coeffEq_2 hs hp (symbol p 2 (f.szZMod 2) ^ (e + 1))
    (symbol p 2 (f.szZMod 0) ^ f.k * symbol p 2 (f.szZMod 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.mvPE * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : PFC p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (PFC p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, natDegreeLtDerivative, sumEqRange _ _ _ _ key hW]
  exact sum
end Arithmetic.Flat.SlopeTwoReduction.HomFalseNeTrueTheory
end
end

section -- P.M89340
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime] {ι : Type}
/-- 证明左端元素属于 smDep p _ (PFC p) ω (δ * c)。 -/ theorem aevalMemDep {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (PFC p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : ExpSr p 2 ι} (hx : x ∈ smDep p _ (PFC p) ω c) (hy : y ∈ smDep p _ (PFC p) ω c) : aeval ![x, y] F ∈ smDep p _ (PFC p) ω (δ * c) :=
  submodDepBound_5 ω c δ (aevalMemPow hF hx hy)
/-- 用归纳法证明左端元素属于 smDep p _ (PFC p) ω (F.totalDegree * c)。 -/ theorem aevalMemSubmodDep_8 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → ExpSr p 2 ι)
    (hx : ∀ i, x i ∈ smDep p _ (PFC p) ω c) (F : MvPolynomial σ (PFC p)) : aeval x F ∈ smDep p _ (PFC p) ω (F.totalDegree * c) := by
  have h1 : (1 : ExpSr p 2 ι) ∈ smDep p _ (PFC p) ω 0 := by
    rw [depIffSupp]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [idlEqP]
  have hprodA : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ smDep p _ (PFC p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s hasAux ih =>
      rw [Finset.prod_insert hasAux, Finset.sum_insert hasAux]
      exact mulDep (powDep (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep_5 ?_ (hprodA d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)
/-- 清除分母后证明左端元素属于 smDep p _ (PFC p) 1 g.totalDegree。 -/
theorem submodDepMembership_32 (g : MvPolynomial ι ℤ) : mvPolySubfield p 2 g ∈ smDep p _ (PFC p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aevalMemSubmodDep_8 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (aevalId p (fun _ : ι => 2) (PFC p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [aevalId, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact mvPolyMembership_6 _ p (le_of_eq (by simp only [natBd, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (PFC p)) g)
  refine qMemDep_5 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)
variable {r : ℕ} (f : FrameTopSideSideData r)
/-- 记录与系数有关的约束。 -/ def MatDer (x : WittVector p (ExpSr p 2 (IhCases r))) : Prop :=
  x.coeff 0 ∈ smDep p _ (PFC p) 1 (1 / p) ⊓ smDep p _ (PFC p) (fun l => (expBd r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ smDep p _ (PFC p) 1 1 ⊓ smDep p _ (PFC p) (fun l => (expBd r l : ℝ)) 1
/-- 改写后证明 MatDer (p := p) (symbol p 2 (X l))。 -/ theorem mvPolyAux_78 (l : IhCases r) (hl : expBd r l = 1) : MatDer (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : IhCases r → ℝ} {γ : ℝ} (v : inrE fun _ : IhCases r => 2), ω v.1.1 * natBd p v ≤ γ →
      (X v : ExpSr p 2 (IhCases r)) ∈ smDep p _ (PFC p) ω γ := fun v h => by
    simpa using mvPolyMembership_6 (p := p) v 1 (by simpa using h)
  rw [MatDer, symbolEqElimInr_2, symbolEqElimInr]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (valueEqZero_133 _ rfl) | exact le_of_eq (idealLeOne_2 _ rfl)
/-- 改写后证明 MatDer (x + y)。 -/ theorem coeffVal (hs : PrimeDepCond_10) (hp : p ≠ 2) {x y : WittVector p (ExpSr p 2 (IhCases r))} (hx : MatDer x)
    (hy : MatDer y) : MatDer (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : IhCases r → ℝ, x.coeff 0 ∈ smDep p _ (PFC p) ω (1 / p) → y.coeff 0 ∈ smDep p _ (PFC p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (dep6 p) ∈ smDep p _ (PFC p) ω 1 := fun ω h₁ h₂ => by
    have := aevalMemDep (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [coeffEq_13 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩
/-- 改写后证明 MatDer (symbol p 2 g)。 -/ theorem symbolAux_3 (hs : PrimeDepCond_10) (hp : p ≠ 2) (g : MvPolynomial (IhCases r) ℤ)
    (hg : g = f.computableGt ∨ g = f.snd) : MatDer (symbol p 2 g) := by
  have ha := mvPolyAux_78 (p := p) (Sum.inl 0 : IhCases r) rfl
  have hb := mvPolyAux_78 (p := p) (Sum.inl 1 : IhCases r) rfl
  have hab : MatDer (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ) = symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact coeffVal hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [FrameTopSideSideData.computableGt]
    generalize f.fldE = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [FrameTopSideSideData.snd]
    generalize f.fldE = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha
/-- 清除分母后证明左端元素属于 smDep p _ (PFC p) 1 3。 -/
theorem symbolMemSubmodDep_2 (hs : PrimeDepCond_10) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PFC p)} (hh : EtaleCoordinatesCond_8 B A) :
    natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ smDep p _ (PFC p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := symbolAux_3 f hs hp _ (Or.inl rfl)
  have hy := symbolAux_3 f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : addZeroUnfold (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ smDep p _ (PFC p) 1 2 :=
    sub_mem (qMemDep_5 (by rw [hpp]; norm_num) (mulDep (powDep hx.1.1 p) hy.2.1))
      (qMemDep_5 (by rw [hpp]; norm_num) (mulDep (powDep hy.1.1 p) hx.2.1))
  rw [natDegreeLtDerivative]
  refine add_mem (qMemDep_5 ?_ (mulDep (aevalMemDep hB hx.1.1 hy.1.1) hW))
    (qMemDep_5 ?_ (mulDep (mulDep (powDep hx.1.1 p) (powDep hy.1.1 p)) (aevalMemDep hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith
/-- 分情况证明左端元素属于 smDep p _ (PFC p) 1 (symbolAux r)。 -/
theorem leadMemSubmodDep (hs : PrimeDepCond_10) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PFC p)} (hh : EtaleCoordinatesCond_8 B A) :
    mvPolySubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ smDep p _ (PFC p) 1 (symbolAux r) := by
  have hX : ∀ l : IhCases r, (X l : MvPolynomial (IhCases r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.computableGt.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.computableGt]; generalize f.fldE = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.snd]; generalize f.fldE = i
    fin_cases i <;> exact hX _
  have hunit : f.mvPE.totalDegree ≤ 1 := by
    simp only [FrameTopSideSideData.mvPE]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [FrameTopSideSideData.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [FrameTopSideSideData.szZMod]; omega
      · have := hX (Sum.inr (f, 4)); simp only [FrameTopSideSideData.szZMod]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.szZMod 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [FrameTopSideSideData.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [FrameTopSideSideData.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [FrameTopSideSideData.e]
  have hstepA : 3 * f.e + 3 ≤ symbolAux r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [symbolAux]; omega
  refine qMemDep_5 ?_ (mulDep (submodDepMembership_32 f.lead) (symbolMemSubmodDep_2 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ symbolAux r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ symbolAux r)
  exact this
end Arithmetic.Flat.SlopeTwoReduction.NumFieldFinrankCond_27
namespace Arithmetic.Flat.SlopeTwoReduction
/-- 由 hs 推出 ArithFixedDegreeCond_4。 -/ theorem hnextHdown : ArithFixedDegreeCond_4 := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨NumFieldFinrankCond_27.symbolMemSubmodDep_2 f hs hp hh, NumFieldFinrankCond_27.leadMemSubmodDep f hs hp hh,
    HomFalseNeTrueTheory.leadMemExpBound f hs hp he hh hg⟩
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M42928
open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial
namespace ModelAlgIccCond
section isWeightedHomog_55
variable {σ : Type}
/-- 以 ∑ a ∈ f.support, |f.coeff a| 定义此量。 -/ def l1Aux (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|
/-- 证明 l1Aux f 非负。 -/ theorem valueNonneg_74 (f : MvPolynomial σ ℤ) : 0 ≤ l1Aux f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 改写后证明 l1Aux f = ∑ a ∈ s, |f.coeff a|。 -/ theorem coeffEq_7 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    l1Aux f = ∑ a ∈ s, |f.coeff a| := Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]
/-- 分情况证明 |f.coeff a| ≤ l1Aux f。 -/ theorem coeffLeB (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ l1Aux f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact valueNonneg_74 f
/-- 化简后得到 l1Aux (0 : MvPolynomial σ ℤ) = 0。 -/ theorem mvPolyEqZero_34 : l1Aux (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1Aux]
/-- 改写后证明 l1Aux (f + g) ≤ l1Aux f + l1Aux g。 -/ theorem supportBound (f g : MvPolynomial σ ℤ) : l1Aux (f + g) ≤ l1Aux f + l1Aux g := by
  classical
  rw [coeffEq_7 (f + g) support_add, coeffEq_7 f Finset.subset_union_left, coeffEq_7 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _
/-- 化简后得到 l1Aux (-f) = l1Aux f。 -/ theorem supportEq_4 (f : MvPolynomial σ ℤ) : l1Aux (-f) = l1Aux f := by
  simp [l1Aux, support_neg]
/-- 改写后证明 l1Aux (f - g) ≤ l1Aux f + l1Aux g。 -/ theorem supportBound_8 (f g : MvPolynomial σ ℤ) : l1Aux (f - g) ≤ l1Aux f + l1Aux g := by
  rw [sub_eq_add_neg, ← supportEq_4 g]
  exact supportBound f (-g)
/-- 改写后证明 l1Aux (monomial s c) ≤ |c|。 -/ theorem mvPolyBound_25 (s : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial s c) ≤ |c| := by
  classical
  rw [coeffEq_7 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]
/-- 改写后证明 l1Aux (1 : MvPolynomial σ ℤ) ≤ 1。 -/ theorem mvPolyLeOne_12 : l1Aux (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := mvPolyBound_25 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h
/-- 给出 l1Aux (∑ i ∈ s, g i) 的上界。 -/ theorem supportBound_2 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    l1Aux (∑ i ∈ s, g i) ≤ ∑ i ∈ s, l1Aux (g i) := Finset.le_sum_of_subadditive l1Aux mvPolyEqZero_34.le supportBound s g
/-- 逐步推得 l1Aux (f * g) ≤ l1Aux f * l1Aux g。 -/ theorem mulBoundAux_41 (f g : MvPolynomial σ ℤ) : l1Aux (f * g) ≤ l1Aux f * l1Aux g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, l1Aux, l1Aux, Finset.sum_mul]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show l1Aux g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (mvPolyBound_25 _ _).trans (abs_mul _ _).le
/-- 逐步推得 l1Aux (f * g) ≤ a * b。 -/ theorem mulBoundAux_149 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : l1Aux f ≤ a) (hg : l1Aux g ≤ b) :
    l1Aux (f * g) ≤ a * b := (mulBoundAux_41 f g).trans (mul_le_mul hf hg (valueNonneg_74 g) ((valueNonneg_74 f).trans hf))
/-- 用归纳法证明 l1Aux (f ^ n) ≤ l1Aux f ^ n。 -/ theorem powBoundAux_294 (f : MvPolynomial σ ℤ) (n : ℕ) : l1Aux (f ^ n) ≤ l1Aux f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mvPolyLeOne_12
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_41 _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_74 f))
/-- 逐步推得 l1Aux (f ^ n) ≤ a ^ n。 -/ theorem powBoundAux_630 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : l1Aux f ≤ a) (n : ℕ) :
    l1Aux (f ^ n) ≤ a ^ n := (powBoundAux_294 f n).trans (pow_le_pow_left₀ (valueNonneg_74 f) hf n)
/-- 给出 l1Aux (∏ i ∈ s, g i) 的上界。 -/ theorem prodBound_4 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    l1Aux (∏ i ∈ s, g i) ≤ ∏ i ∈ s, l1Aux (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact mvPolyLeOne_12
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mulBoundAux_149 le_rfl ih
/-- 逐步推得 (f * g).totalDegree ≤ a + b。 -/ theorem totalDegreeLeAdd_11 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b := (totalDegree_mul f g).trans (add_le_add hf hg)
/-- 逐步推得 (f ^ n).totalDegree ≤ n * a。 -/ theorem totalDegreeLeMul_3 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a := (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)
/-- 用线性估计证明 (3 : ℤ) ^ n ≤ 2 ^ k。 -/ theorem powBoundAux_84 {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith
/-- 用线性估计证明 (3 : ℤ) ^ n + 1 ≤ 2 ^ k。 -/ theorem powBoundAux_785 {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := powBoundAux_84 (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith
end isWeightedHomog_55
section RedData
variable {r : ℕ}
/-- 改写后证明多元多项式的比较关系。 -/ theorem mvPolyBound_28 (l : IhCases r) : (X l : MvPolynomial (IhCases r) ℤ).totalDegree ≤ 1 ∧
    l1Aux (X l : MvPolynomial (IhCases r) ℤ) ≤ 1 ∧ (X l : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBd r) (expBd r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (expBd r) l⟩
  have h := mvPolyBound_25 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h
/-- 证明 Q (![a, b, c] j)。 -/ private theorem finCasesExacts_4 {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]
/-- 逐步推得 f.computableGt.totalDegree ≤ 1 等条件。 -/
theorem computableGtBound_11 (f : FrameTopSideSideData r) : f.computableGt.totalDegree ≤ 1 ∧ l1Aux f.computableGt ≤ 2 ∧
    f.computableGt.IsWeightedHomogeneous (expBd r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvPolyBound_28 (r := r) (.inl 0)
  obtain ⟨b1A, b2A, b3A⟩ := mvPolyBound_28 (r := r) (.inl 1)
  have hInlEqA3 : (X (.inl 0) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBd r) 1 := a3
  have hInlEq_14 : (X (.inl 1) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBd r) 1 := b3A
  exact finCasesExacts_4 (fun g => g.totalDegree ≤ 1 ∧ l1Aux g ≤ 2 ∧ g.IsWeightedHomogeneous (expBd r) 1)
    ⟨a1, by linarith, hInlEqA3⟩ ⟨b1A, by linarith, hInlEq_14⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 b1A), (supportBound _ _).trans (by linarith), hInlEqA3.add hInlEq_14⟩ f.fldE
/-- 证明 f.snd.totalDegree ≤ 1 等条件。 -/ theorem totalDegreeLeIsWeightedHomog_3 (f : FrameTopSideSideData r) : f.snd.totalDegree ≤ 1 ∧ l1Aux f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (expBd r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvPolyBound_28 (r := r) (.inl 0)
  obtain ⟨b1A, b2A, b3A⟩ := mvPolyBound_28 (r := r) (.inl 1)
  have hInlEqA3 : (X (.inl 0) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBd r) 1 := a3
  have hInlEq_14 : (X (.inl 1) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBd r) 1 := b3A
  exact finCasesExacts_4 (fun g => g.totalDegree ≤ 1 ∧ l1Aux g ≤ 1 ∧ g.IsWeightedHomogeneous (expBd r) 1)
    ⟨b1A, b2A, hInlEq_14⟩ ⟨a1, a2, hInlEqA3⟩ ⟨a1, a2, hInlEqA3⟩ f.fldE
/-- 证明 (f.szZMod i).totalDegree ≤ 1 等条件。 -/
theorem sizeZModBound (f : FrameTopSideSideData r) (i : Fin 5) : (f.szZMod i).totalDegree ≤ 1 ∧ l1Aux (f.szZMod i) ≤ 1 ∧
    (f.szZMod i).IsWeightedHomogeneous (expBd r) (f.expBd i) := mvPolyBound_28 (.inr (f, i))
/-- 证明 f.expBd 3 = 7。 -/ theorem expBoundEq_6 (f : FrameTopSideSideData r) : f.expBd 3 = 7 := by
  cases f <;> rfl
/-- 证明 f.expBd 4 = 7。 -/ theorem expBoundEq_7 (f : FrameTopSideSideData r) : f.expBd 4 = 7 := by
  cases f <;> rfl
/-- 分情况证明 f.mvPE.totalDegree ≤ 1 等条件。 -/ theorem totalDegreeLeIsWeightedHomog (f : FrameTopSideSideData r) : f.mvPE.totalDegree ≤ 1 ∧ l1Aux f.mvPE ≤ 1 ∧
    f.mvPE.IsWeightedHomogeneous (expBd r) (if f.shift then 7 else 0) := by
  unfold FrameTopSideSideData.mvPE
  split_ifs
  · have h := sizeZModBound f 3
    rw [expBoundEq_6] at h
    exact h
  · exact ⟨by simp, mvPolyLeOne_12, isWeightedHomogeneous_one ℤ _⟩
/-- 分情况证明 f.top.totalDegree ≤ 2 等条件。 -/ theorem topBound_12 (f : FrameTopSideSideData r) : f.top.totalDegree ≤ 2 ∧ l1Aux f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (expBd r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := computableGtBound_11 f
  obtain ⟨b1A, b2A, b3A⟩ := totalDegreeLeIsWeightedHomog_3 f
  unfold FrameTopSideSideData.top
  split_ifs
  · obtain ⟨c1, c2, c3A⟩ := sizeZModBound f 3
    obtain ⟨d1, d2, d3⟩ := sizeZModBound f 4
    rw [expBoundEq_6] at c3A
    rw [expBoundEq_7] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (c3A.mul a3).sub (d3.mul b3A)⟩
    · exact totalDegreeLeAdd_11 c1 a1
    · exact totalDegreeLeAdd_11 d1 b1A
    · have h1 := mulBoundAux_149 c2 a2
      have h2 := mulBoundAux_149 d2 b2A
      exact (supportBound_8 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩
/-- 逐步推得 (f.natDeg s).totalDegree ≤ 2 等条件。 -/
theorem totalDegreeLeIsWeightedHomog_2 (f : FrameTopSideSideData r) (s : Fin 6) : (f.natDeg s).totalDegree ≤ 2 ∧ l1Aux (f.natDeg s) ≤ 3 ∧
    (f.natDeg s).IsWeightedHomogeneous (expBd r) (f.inlAux_13 s) := by
  have valuationSubringAux_3 : ∀ {g : MvPolynomial (IhCases r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ l1Aux g ≤ b ∧ g.IsWeightedHomogeneous (expBd r) m → g.totalDegree ≤ 2 ∧ l1Aux g ≤ 3 ∧ g.IsWeightedHomogeneous (expBd r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [valuationSubringAux_3 (by norm_num) (by norm_num) (computableGtBound_11 f), valuationSubringAux_3 (by norm_num) (by norm_num) (totalDegreeLeIsWeightedHomog_3 f),
    valuationSubringAux_3 (by norm_num) (by norm_num) (topBound_12 f), valuationSubringAux_3 (by norm_num) (by norm_num) (sizeZModBound f 0),
    valuationSubringAux_3 (by norm_num) (by norm_num) (sizeZModBound f 1), valuationSubringAux_3 (by norm_num) (by norm_num) (sizeZModBound f 2)]
/-- 借助整数运算证明 1 ≤ f.e 等条件。 -/ theorem oneLePow_19 (f : FrameTopSideSideData r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
/-- 借助整数运算证明 f.k ≤ (r + 1) ^ 3。 -/ theorem powBoundAux_543 (f : FrameTopSideSideData r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega
/-- 借助整数运算证明 0 < f.expBd i 等条件。 -/ theorem expBoundPos_2 (f : FrameTopSideSideData r) (i : Fin 5) : 0 < f.expBd i ∧ f.expBd i ≤ 41 * (r + 1) ^ 3 := by
  have he := oneLePow_19 f
  have hk := powBoundAux_543 f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [FrameTopSideSideData.expBd] at he hk ⊢ <;> omega
/-- 分情况证明 f.inlAux_13 s ≤ 41 * (r + 1) ^ 3。 -/ theorem inlLePow (f : FrameTopSideSideData r) (s : Fin 6) : f.inlAux_13 s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := expBoundPos_2 f 0
  have h1 := expBoundPos_2 f 1
  have h2 := expBoundPos_2 f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [FrameTopSideSideData.inlAux_13] <;> (try split_ifs) <;> omega
/-- 化简后得到左端表达式等于 f.e * (f.expBd 2 + if f.shift then 8 else 1)。 -/ theorem expBoundEq_3 (f : FrameTopSideSideData r) :
    f.k * f.expBd 0 + f.e * (f.expBd 1 + ((if f.shift then 7 else 0) + 1)) = f.e * (f.expBd 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [FrameTopSideSideData.expBd, FrameTopSideSideData.e, FrameTopSideSideData.k, FrameTopSideSideData.shift] <;> ring
  · simp [FrameTopSideSideData.expBd, FrameTopSideSideData.e, FrameTopSideSideData.k, FrameTopSideSideData.shift]
/-- 分情况证明关于IsWeightedHomogeneous的断言。 -/ theorem leadIsWeightedHomog (f : FrameTopSideSideData r) : f.lead.IsWeightedHomogeneous (expBd r) f.shiftExpBound := by
  obtain ⟨_, _, wittVec⟩ := totalDegreeLeIsWeightedHomog f
  obtain ⟨_, _, toNNRealSubm⟩ := sizeZModBound f 2
  obtain ⟨_, _, t3A⟩ := topBound_12 f
  have h := ((wittVec.pow 2).mul (toNNRealSubm.pow f.e)).mul (t3A.pow (f.e - 1))
  have hfw : f.inlAux_13 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.expBd 2 + (f.e - 1) • (if f.shift then 8 else 1) = f.shiftExpBound := by
    unfold FrameTopSideSideData.shiftExpBound
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h
end RedData
end ModelAlgIccCond
end Arithmetic.Flat.SlopeTwoReduction
end

section -- P.M40048
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
namespace SymbolCond
open Polynomial Finset
variable {K : Type*} [Field K]
/-- 以 ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j 定义此量。 -/ def ioo_2 (p : ℕ) : K[X] := ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j
/-- 改写后证明 (ioo_2 p : K[X]).coeff m = if 0 < m 等条件。 -/ lemma iooEq (p m : ℕ) :
    (ioo_2 p : K[X]).coeff m = if 0 < m ∧ m < p then (m : K)⁻¹ else 0 := by
  simp only [ioo_2, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_Ioo]
/-- 借助整数运算证明 (ioo_2 p : K[X]).natDegree ≤ p。 -/ lemma iooLeP (p : ℕ) : (ioo_2 p : K[X]).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [iooEq]
  have : ¬ (0 < m ∧ m < p) := by
    have : p < m := by exact_mod_cast hm
    omega
  simp [this]
/-- 用系数定义 low。 -/ def low (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff m) * X ^ m
/-- 用系数定义 high。 -/ def high (p : ℕ) (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff (m + p)) * X ^ m
/-- 逐步推得 (low f δ).natDegree ≤ δ。 -/ lemma lowBound_10 (f : K[X]) (δ : ℕ) : (low f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)
/-- 逐步推得 (high p f δ).natDegree ≤ δ。 -/ lemma natDegreeBound_35 (p : ℕ) (f : K[X]) (δ : ℕ) : (high p f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)
/-- 分情况证明 f = low f δ + X ^ p * high p f δ。 -/ lemma fEqLow {p δ : ℕ} (f : K[X]) (hδ : δ < p) (hf : f.natDegree ≤ p + δ)
    (hmid : ∀ m, δ < m → m < p → f.coeff m = 0) : f = low f δ + X ^ p * high p f δ := by
  ext m
  simp only [coeff_add, low, high, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow_mul']
  rw [Finset.sum_ite_eq]
  by_cases h1 : m ≤ δ
  · have : ¬ p ≤ m := by omega
    simp [this, mem_range, Nat.lt_succ_iff.mpr h1]
  · by_cases h2 : m < p
    · have : ¬ p ≤ m := by omega
      simp [this, mem_range, hmid m (by omega) h2, h1]
    · have h3 : p ≤ m := by omega
      simp only [h3, if_true]
      rw [Finset.sum_ite_eq]
      by_cases h4 : m - p ≤ δ
      · simp [mem_range, Nat.lt_succ_iff.mpr h4, Nat.sub_add_cancel h3]
        omega
      · have h5 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mem_range, h5]
        omega
variable (K) in
/-- 以 ∏ j ∈ Icc 1 n, (X + C (j : K)) 定义此量。 -/ def elimSplit (n : ℕ) : K[X] := ∏ j ∈ Icc 1 n, (X + C (j : K))
/-- 逐步推得 (elimSplit K n).natDegree ≤ n。 -/ lemma elimSplitLeN (n : ℕ) : (elimSplit K n).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega
/-- 求出 (elimSplit K n).eval x 的等价表达式。 -/ lemma elimSplitEqIcc (n : ℕ) (x : K) : (elimSplit K n).eval x = ∏ j ∈ Icc 1 n, (x + j) := by
  simp [elimSplit, eval_prod]
/-- 给出 lagrangeNodalWeight 的逐点定义。 -/ def lagrangeNodalWeight (n : ℕ) (s : Finset ℕ) (k : ℕ) : K :=
  Lagrange.nodalWeight s (fun k : ℕ => (k : K)) k * (elimSplit K n).eval (k : K)
variable (K) in
/-- 用和式定义 homogenizeMul。 -/ def homogenizeMul (n : ℕ) (s : Finset ℕ) : K[X] := ∑ k ∈ s, C (lagrangeNodalWeight n s k) * X ^ k
/-- 求出 (homogenizeMul K n s * g).coeff m 的等价表达式。 -/ lemma coeffEq_288 (n : ℕ) (s : Finset ℕ) (g : K[X]) (m : ℕ) (hs : ∀ k ∈ s, k ≤ m) :
    (homogenizeMul K n s * g).coeff m = ∑ k ∈ s, lagrangeNodalWeight n s k * g.coeff (m - k) := by
  simp only [homogenizeMul, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  exact sum_congr rfl fun k hk => by simp [hs k hk]
section CharP
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]
/-- 证明 Set.InjOn (fun k : ℕ => (k : K)) s。 -/ lemma injOnGtZMod (s : Finset ℕ) (hs : ∀ k ∈ s, k < p) :
    Set.InjOn (fun k : ℕ => (k : K)) s := by
  intro a ha b hb hab
  have := (CharP.natCast_eq_natCast K p).mp hab
  exact Nat.ModEq.eq_of_lt_of_lt this (hs a ha) (hs b hb)
/-- 借助整数运算证明 (b : K) ≠ (a : K)。 -/ lemma charPNatCastEqNatCastNe {a b : ℕ} (h1 : a < b) (h2 : b < a + p) : (b : K) ≠ (a : K) := by
  intro h
  have := (CharP.natCast_eq_natCast K p).mp h
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp this.symm
  have := Nat.le_of_dvd (by omega) h3
  omega
/-- 逐步推得左端表达式等于 (elimSplit K n).eval (m : K)。 -/ lemma lagrangeEqElimSplit (n : ℕ) (s : Finset ℕ) (m : ℕ) (hspImpl : ∀ k ∈ s, k < p) (hcard : n < s.card)
    (hs : ∀ k ∈ s, k < m ∧ m < k + p) : (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) * (homogenizeMul K n s * ioo_2 p).coeff m =
      (elimSplit K n).eval (m : K) := by
  have hinj := injOnGtZMod (K := K) p s hspImpl
  have elimNode : ∀ k ∈ s, (m : K) ≠ (fun k : ℕ => (k : K)) k := fun k hk => charPNatCastEqNatCastNe (K := K) p (hs k hk).1 (hs k hk).2
  have hdegAux : (elimSplit K n).degree < s.card := by
    have := elimSplitLeN (K := K) n
    calc (elimSplit K n).degree ≤ (elimSplit K n).natDegree := degree_le_natDegree
      _ < s.card := by exact_mod_cast (lt_of_le_of_lt this hcard)
  conv_rhs => rw [Lagrange.eq_interpolate hinj hdegAux]
  rw [Lagrange.eval_interpolate_not_at_node _ elimNode, coeffEq_288 n s _ m fun k hk => (hs k hk).1.le]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 := hs k hk
  rw [iooEq, if_pos (by omega), Nat.cast_sub h1.1.le, lagrangeNodalWeight]
  ring
/-- 借助整数运算证明 (elimSplit K n).eval (m : K) = 0。 -/ lemma elimSplitEqZero {n m : ℕ} (hpn : p = 2 * n + 1) (h1 : n < m) (h2 : m < p) :
    (elimSplit K n).eval (m : K) = 0 := by
  rw [elimSplitEqIcc]
  refine prod_eq_zero (i := p - m) (by rw [mem_Icc]; omega) ?_
  rw [← Nat.cast_add, Nat.add_sub_cancel' h2.le, CharP.cast_eq_zero]
/-- 借助整数运算证明 (elimSplit K n).eval 0 非零。 -/ lemma elimSplitNeZero {n : ℕ} (hpn : p = 2 * n + 1) : (elimSplit K n).eval 0 ≠ 0 := by
  rw [elimSplitEqIcc, prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  rw [zero_add, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega
/-- 逐步推得 (homogenizeMul K n s).natDegree ≤ N。 -/ lemma natDegreeLeN_15 (n N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) : (homogenizeMul K n s).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (hs k hk)
/-- 改写后证明系数的归属条件。 -/ lemma coeffEq_226 (n : ℕ) (s : Finset ℕ) : (homogenizeMul K n s).coeff 0 = if 0 ∈ s then lagrangeNodalWeight n s 0 else 0 := by
  simp only [homogenizeMul, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
/-- 证明Lagrange.nodal的不等关系。 -/ lemma lagrangeNeZero (s : Finset ℕ) (m : ℕ) (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun k hk => charPNatCastEqNatCastNe (K := K) p (hs k hk).1 (hs k hk).2
/-- 构造满足多项式次数条件的 b、a、r。 -/ theorem natDegreeDistinct_2 {n : ℕ} (hpn : p = 2 * n + 1) : ∃ (b a r : Fin 2 → K[X]) (κ : K), κ ≠ 0 ∧
    (∀ i : Fin 2, (b i).natDegree ≤ n + i ∧ (a i).natDegree ≤ n + i ∧ (r i).natDegree ≤ n + i ∧ b i * ioo_2 p = a i + X ^ p * r i) ∧
    b 1 * a 0 - b 0 * a 1 = C κ * X ^ p := by
  have hn : 1 ≤ n := by have := hp.out.two_le; omega
  set s0 : Finset ℕ := range (n + 1)
  set s1 : Finset ℕ := Icc 1 (n + 1)
  set b0A := homogenizeMul K n s0
  set b1A := homogenizeMul K n s1
  have hb0Aux : b0A.natDegree ≤ n := natDegreeLeN_15 n n s0 fun k hk => by
    simp only [s0, mem_range] at hk; omega
  have hb1 : b1A.natDegree ≤ n + 1 := natDegreeLeN_15 n (n + 1) s1 fun k hk => by
    simp only [s1, mem_Icc] at hk; omega
  have hl := iooLeP (K := K) p
  have hMemRangeEq_2 : ∀ k ∈ s0, k < p := fun k hk => by simp only [s0, mem_range] at hk; omega
  have hMemIccEq_6 : ∀ k ∈ s1, k < p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
  have hc0 : n < s0.card := by simp [s0]
  have hc1 : n < s1.card := by simp [s1]
  have mulEqNorm_3 : ∀ m, n < m → m < p → (b0A * ioo_2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s0, k < m ∧ m < k + p := fun k hk => by simp only [s0, mem_range] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s0 m hMemRangeEq_2 hc0 hs
    rw [elimSplitEqZero p hpn h1 h2] at key
    exact (mul_eq_zero.mp key).resolve_left (lagrangeNeZero p s0 m hs)
  have hIooEq_5 : ∀ m, n + 1 < m → m < p → (b1A * ioo_2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s1, k < m ∧ m < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s1 m hMemIccEq_6 hc1 hs
    rw [elimSplitEqZero p hpn (by omega) h2] at key
    exact (mul_eq_zero.mp key).resolve_left (lagrangeNeZero p s1 m hs)
  have hIooDistinct : (b1A * ioo_2 p).coeff p ≠ 0 := by
    have hs : ∀ k ∈ s1, k < p ∧ p < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s1 p hMemIccEq_6 hc1 hs
    rw [CharP.cast_eq_zero] at key
    intro h0
    rw [h0, mul_zero] at key
    exact elimSplitNeZero p hpn key.symm
  have e0 := fEqLow (b0A * ioo_2 p) (show n < p by omega)
    ((natDegree_mul_le).trans (by omega)) mulEqNorm_3
  have e1 := fEqLow (b1A * ioo_2 p) (show n + 1 < p by omega)
    ((natDegree_mul_le).trans (by omega)) hIooEq_5
  set a0 := low (b0A * ioo_2 p) n
  set tendstoGtAtTop := high p (b0A * ioo_2 p) n
  set a1 := low (b1A * ioo_2 p) (n + 1)
  set r1 := high p (b1A * ioo_2 p) (n + 1)
  set g := b0A * r1 - b1A * tendstoGtAtTop
  have hdetAux : b1A * a0 - b0A * a1 = X ^ p * g := by
    simp only [g]; linear_combination (-b1A) * e0 + b0A * e1
  have hdegAux : (b1A * a0 - b0A * a1).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have : a0.natDegree ≤ n := lowBound_10 _ _; omega)
    · exact natDegree_mul_le.trans (by have : a1.natDegree ≤ n + 1 := lowBound_10 _ _; omega)
  have hg : g = C (g.coeff 0) := by
    by_cases hg0 : g = 0
    · rw [hg0]; simp
    · apply eq_C_of_natDegree_eq_zero
      rw [hdetAux, natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at hdegAux
      omega
  have hκ : g.coeff 0 ≠ 0 := by
    have hCoeffEqCoeffEq : b1A.coeff 0 = 0 := by rw [coeffEq_226]; simp [s1]
    have hCoeffDistinct_5 : b0A.coeff 0 ≠ 0 := by
      rw [coeffEq_226, if_pos (by simp [s0]), lagrangeNodalWeight]
      refine mul_ne_zero (Lagrange.nodalWeight_ne_zero (injOnGtZMod p s0 hMemRangeEq_2) (by simp [s0])) ?_
      simpa using elimSplitNeZero (K := K) p hpn
    have hCoeffEq_12 : r1.coeff 0 = (b1A * ioo_2 p).coeff p := by
      simp only [r1, high, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]; simp
    simp only [g, coeff_sub, mul_coeff_zero, hCoeffEqCoeffEq, zero_mul, sub_zero, hCoeffEq_12]
    exact mul_ne_zero hCoeffDistinct_5 hIooDistinct
  refine ⟨![b0A, b1A], ![a0, a1], ![tendstoGtAtTop, r1], g.coeff 0, hκ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hb0Aux, lowBound_10 _ _, natDegreeBound_35 _ _ _, e0⟩
    · exact ⟨hb1, lowBound_10 _ _, natDegreeBound_35 _ _ _, e1⟩
  · show b1A * a0 - b0A * a1 = C (g.coeff 0) * X ^ p
    rw [hdetAux, mul_comm]
    exact congrArg (· * X ^ p) hg
end CharP
/-- 逐步推得 (f.comp (X + 1)).natDegree ≤ f.natDegree。 -/ lemma natDegreeBound_31 (f : K[X]) : (f.comp (X + 1)).natDegree ≤ f.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
/-- 求出 ((X + 1 : K[X]) ^ p).homogenize p 的等价表达式。 -/ lemma homogenizeEqMvPoly (p : ℕ) :
    ((X + 1 : K[X]) ^ p).homogenize p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  apply homogenize_eq_of_isHomogeneous
  · simpa using ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).pow p
  · simp
/-- 用归纳法证明 (((p - 1).choose j : ℕ) : K) = (-1) ^ j。 -/ lemma subEqPow_9 (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : K) = (-1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : ((p.choose (j + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact hp.out.dvd_choose_self (by omega) hj
    have h2 : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rwa [Nat.sub_add_cancel hp.out.one_lt.le] at this
    rw [h2, Nat.cast_add] at h1
    rw [pow_succ, ← ih (by omega)]
    linear_combination h1
/-- 改写后证明左端表达式等于 ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k。 -/ lemma wittVectorEqCoeff_38 (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ) * ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k = ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k := by
  set z := WittVector.teichmuller p (X - 1 : ℤ[X]) + 1
  have hg : WittVector.ghostComponent 1 z = (X - 1) ^ p + 1 := by
    simp [z, WittVector.ghostComponent_teichmuller]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at hg
  have h0 : z.coeff 0 = X := by
    simp [z, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, h0] at hg
  have h3 : (p : ℤ[X]) * z.coeff 1 = (X - 1) ^ p + 1 - X ^ p := by
    rw [← hg]; simp
  rw [← h3, show (p : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]
/-- 分情况证明左端表达式等于 ioo_2 p。 -/ lemma mvPolyEqIoo (hSC : PrimeDepCond_10) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    MvPolynomial.aeval ![(X - 1 : (APF.ResGeo.PFC p)[X]), 1] (dep6 p) = ioo_2 p := by
  have haddAux := ((hSC p hp2).2 (APF.ResGeo.PFC p)[X] (WittVector.teichmuller p (X - 1)) 1).1
  have t1 : (WittVector.teichmuller p (X - 1 : (APF.ResGeo.PFC p)[X])).coeff 1 = 0 := by
    apply WittVector.teichmuller_coeff_pos; norm_num
  have t2 : (1 : WittVector p (APF.ResGeo.PFC p)[X]).coeff 1 = 0 := by
    apply WittVector.one_coeff_eq_of_pos; norm_num
  rw [t1, t2, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero, zero_add, zero_add] at haddAux
  rw [← haddAux]
  have hmapAux : WittVector.map (Polynomial.mapRingHom (Int.castRingHom (APF.ResGeo.PFC p)))
      (WittVector.teichmuller p (X - 1 : ℤ[X]) + 1) = WittVector.teichmuller p (X - 1) + 1 := by
    simp [WittVector.map_teichmuller]
  rw [← hmapAux, WittVector.map_coeff]
  ext k
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  set aevalEq_14 := ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k
  have hk := wittVectorEqCoeff_38 p k
  have hc : ((X - 1 : ℤ[X]) ^ p).coeff k = (-1) ^ (p - k) * (p.choose k : ℤ) := by
    rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  rw [coeff_sub, coeff_add, hc, coeff_one, coeff_X_pow] at hk
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [iooEq]
  split_ifs with h
  · obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (show k ≠ 0 by omega) h.2
    have hz : aevalEq_14 = (-1) ^ (p - k) * q := by
      rw [if_neg (by omega), if_neg (by omega), hq] at hk
      apply mul_left_cancel₀ hpz
      push_cast at hk ⊢
      linear_combination hk
    have hq2Aux : (p - 1).choose (k - 1) = q * k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel (by omega : 1 ≤ k), hq] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [this]; ring)
    have h1 := subEqPow_9 (K := APF.ResGeo.PFC p) p (k - 1) (by omega)
    rw [hq2Aux] at h1
    push_cast at h1
    apply eq_inv_of_mul_eq_one_left
    rw [hz]
    push_cast
    have h4 : ((-1 : APF.ResGeo.PFC p) ^ (p - k)) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show p - k + (k - 1) = p - 1 by omega]
      exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    linear_combination ((-1 : APF.ResGeo.PFC p) ^ (p - k)) * h1 + h4
  · have hz : aevalEq_14 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hpz
      rw [hk]
      by_cases h0 : k = 0
      · subst h0
        simp [hodd.neg_one_pow, hp.out.ne_zero.symm]
      · by_cases hkp : k = p
        · subst hkp; simp [h0]
        · have : p < k := by omega
          simp [h0, hkp, Nat.choose_eq_zero_of_lt this]
    simp [hz]
/-- 用归纳法证明左端表达式等于 MvPolynomial.aeval ![X, 1] q。 -/ lemma mvPolyEq_583 (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(X - 1 : K[X]), 1] q).comp (X + 1) = MvPolynomial.aeval ![X, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [add_comp, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mul_comp, hf, MvPolynomial.aeval_X]
    fin_cases i <;> simp
/-- 求出 dep6 p 的等价表达式。 -/ lemma depEqIoo (hSC : PrimeDepCond_10) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    dep6 p = ((ioo_2 p : (APF.ResGeo.PFC p)[X]).comp (X + 1)).homogenize p := by
  symm
  apply homogenize_eq_of_isHomogeneous ((hSC p hp2).1)
  rw [← mvPolyEqIoo hSC p hp2, mvPolyEq_583]
end SymbolCond
open SymbolCond Polynomial in
/-- 逐步推得条件 SymbolCond。 -/ theorem outPrime_18 : SymbolCond := by
  intro hSC p _ hp2
  obtain ⟨n, hpn⟩ : ∃ n, p = 2 * n + 1 :=
    ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega⟩
  obtain ⟨b, a, r, κ, hκ, h, hdetAux⟩ := natDegreeDistinct_2 (K := APF.ResGeo.PFC p) p hpn
  have hl : ((ioo_2 p : (APF.ResGeo.PFC p)[X]).comp (X + 1)).natDegree ≤ p := (natDegreeBound_31 _).trans (iooLeP p)
  have hX : ((X + 1 : (APF.ResGeo.PFC p)[X]) ^ p).natDegree ≤ p := natDegree_pow_le.trans (by rw [show (X + 1 : (APF.ResGeo.PFC p)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one])
  refine ⟨fun i => ((b i).comp (X + 1)).homogenize (n + i), fun i => ((a i).comp (X + 1)).homogenize (n + i), κ, hκ, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := i.isLt
    exact ⟨n + i, isHomogeneous_homogenize _, isHomogeneous_homogenize _, by omega, by omega⟩
  · obtain ⟨hb, ha, hr, e⟩ := h i
    have e' : (b i).comp (X + 1) * (ioo_2 p).comp (X + 1) = (a i).comp (X + 1) + (X + 1) ^ p * (r i).comp (X + 1) := by
      have h2 : (b i * ioo_2 p).comp (X + 1) = (a i + X ^ p * r i).comp (X + 1) := by rw [e]
      rwa [mul_comp, add_comp, mul_comp, X_pow_comp] at h2
    rw [depEqIoo hSC p hp2]
    refine ⟨-((r i).comp (X + 1)).homogenize (n + i), ?_⟩
    rw [← homogenize_one, ← homogenize_mul _ _ (by simp) ((natDegreeBound_31 _).trans ha),
      ← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb) hl, add_comm (n + (i : ℕ)) p, ← homogenize_sub, ← homogenizeEqMvPoly, mul_neg, ← homogenize_mul _ _ hX
        ((natDegreeBound_31 _).trans hr), ← homogenize_neg]
    congr 1
    linear_combination (-1 : (APF.ResGeo.PFC p)[X]) * e'
  · obtain ⟨hb0Aux, ha0, -, -⟩ := h 0
    obtain ⟨hb1, ha1Aux, -, -⟩ := h 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at hb0Aux ha0 hb1 ha1Aux ⊢
    rw [← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb1)
        ((natDegreeBound_31 _).trans ha0), ← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb0Aux)
        ((natDegreeBound_31 _).trans ha1Aux), show n + 1 + n = p by omega, show n + (n + 1) = p by omega, ← homogenize_sub,
      ← homogenizeEqMvPoly, ← homogenize_C_mul]
    congr 1
    have h2 : (b 1 * a 0 - b 0 * a 1).comp (X + 1) = (C κ * X ^ p).comp (X + 1) := by rw [hdetAux]
    rwa [sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_pow_comp] at h2
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M41738
open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial ModelAlgIccCond
/-- 分情况证明条件 ModelAlgIccCond。 -/ theorem oneLePowSuccPos : ModelAlgIccCond := by
  intro r T k f hT hk
  obtain ⟨M, hMatrixDistinct⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := hMatrixDistinct ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have hsdImpl : symbolAux r = 8 * M := by rw [← hMatrixDistinct]; rfl
  have hN : 50 * (T * symbolAux r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [hsdImpl] at hk
  have hMulEq_453 : 400 * (T * M) ≤ k := by linarith
  have symplecticGroupAux_18 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have hKLtM : 400 * M ≤ k := by linarith
  have wall : ∀ (g : FrameTopSideSideData r) (i : Fin 5), 0 < g.expBd i ∧ g.expBd i ≤ 41 * M := fun g i => by
    rw [← hMatrixDistinct]; exact expBoundPos_2 g i
  have canonicalHeights_41 : ∀ s, f.inlAux_13 s ≤ 41 * M := fun s => by rw [← hMatrixDistinct]; exact inlLePow f s
  have mulBoundAux_3 : f.e ≤ M := by rw [← hMatrixDistinct]; exact (oneLePow_19 f).2
  have realAux_132 : f.k ≤ M := by rw [← hMatrixDistinct]; exact powBoundAux_543 f
  have w2A := wall f 2
  obtain ⟨u1, primrecGtUnpair, wittVec⟩ := totalDegreeLeIsWeightedHomog f
  obtain ⟨s1, s2, s3A⟩ := totalDegreeLeIsWeightedHomog_3 f
  obtain ⟨t1, t2, t3A⟩ := topBound_12 f
  obtain ⟨y1A, y2, hRLeY⟩ := sizeZModBound f 0
  obtain ⟨E1Impl, E2, SpecialClosureComplexity⟩ := sizeZModBound f 1
  obtain ⟨n1, n2A, toNNRealSubm⟩ := sizeZModBound f 2
  have hShiftEq_4 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have hkkImpl : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul hMulEq_453 hMulEq_453
  have hMulEqMulLeMulLeft_4 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) symplecticGroupAux_18
  refine ⟨?_, ?_, ?_, fun s => ⟨(totalDegreeLeIsWeightedHomog_2 f s).1, (totalDegreeLeIsWeightedHomog_2 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.expBd 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold FrameTopSideSideData.factorizationRelation
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegreeLeMul_3 (totalDegreeLeAdd_11 n1 t1) f.e).trans (by omega)
      · exact (totalDegreeLeAdd_11 (totalDegreeLeMul_3 y1A f.k)
          (totalDegreeLeMul_3 (totalDegreeLeAdd_11 E1Impl (totalDegreeLeAdd_11 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (coeffLeB _ a).trans ?_
      unfold FrameTopSideSideData.factorizationRelation
      refine (supportBound_8 _ _).trans ?_
      have h1 := powBoundAux_630 (mulBoundAux_149 n2A t2) f.e
      have h2 := mulBoundAux_149 (powBoundAux_630 y2 f.k)
        (powBoundAux_630 (mulBoundAux_149 E2 (mulBoundAux_149 primrecGtUnpair s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := powBoundAux_785 (n := f.e) (k := k) (by omega)
      linarith
    · unfold FrameTopSideSideData.factorizationRelation
      have hL := (toNNRealSubm.mul t3A).pow f.e
      have hR := (hRLeY.pow f.k).mul ((SpecialClosureComplexity.mul (wittVec.mul s3A)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [expBoundEq_3] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.expBd 2 + if f.shift then 8 else 1) ≤ M * (49 * M) := Nat.mul_le_mul mulBoundAux_3 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul hKLtM hKLtM
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.mvPE ^ 2 * f.szZMod 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (leadIsWeightedHomog f).pow T
    rw [hlead] at hw ⊢
    have hd := totalDegreeLeAdd_11 (totalDegreeLeAdd_11 (totalDegreeLeMul_3 u1 2)
      (totalDegreeLeMul_3 n1 f.e)) (totalDegreeLeMul_3 t1 (f.e - 1))
    have hc := mulBoundAux_149 (mulBoundAux_149 (powBoundAux_630 primrecGtUnpair 2) (powBoundAux_630 n2A f.e))
      (powBoundAux_630 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.inlAux_13 2 ≤ 8 := hShiftEq_4
    have valuationAux_86 : f.shiftExpBound ≤ 63 * (M * M) := by
      have h1 : f.e * f.expBd 2 ≤ M * (41 * M) := Nat.mul_le_mul mulBoundAux_3 w2A.2
      have h2 : (f.e - 1) * f.inlAux_13 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have hdefAux : f.shiftExpBound = (if f.shift then 14 else 0) + f.e * f.expBd 2 + (f.e - 1) * f.inlAux_13 2 := rfl
      rw [hdefAux]
      linarith
    refine ⟨(totalDegreeLeMul_3 hd T).trans ?_, fun a => (coeffLeB _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (powBoundAux_630 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T mulBoundAux_3
      exact powBoundAux_84 (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T valuationAux_86
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * symbolAux r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * symbolAux r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * symbolAux r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * symbolAux r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (coeffLeB _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.natDeg s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => totalDegreeLeMul_3 (totalDegreeLeIsWeightedHomog_2 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (prodBound_4 _ _).trans ?_
      calc ∏ s, l1Aux (f.natDeg s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => valueNonneg_74 _) fun s _ => powBoundAux_630 (totalDegreeLeIsWeightedHomog_2 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := powBoundAux_84 (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.natDeg s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.inlAux_13 s) fun s _ => (totalDegreeLeIsWeightedHomog_2 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.inlAux_13 s ≤ ∑ s, (ψ s : ℕ) * (41 * M) := Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (canonicalHeights_41 s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN hKLtM
            have h0 : 0 ≤ T * symbolAux r * M := Nat.zero_le _
            rw [sq]
            linarith
end Arithmetic.Flat.SlopeTwoReduction
end

section -- P.M71846
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeMvPolyCond_32
variable {p : ℕ} [Fact p.Prime] {ι : Type}
/-- 以 ⟨(l, 0), by norm_num⟩ 定义此量。 -/ def bottomA (l : ι) : inrE (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩
/-- 化简后得到 (bottomA : ι → inrE (fun _ : ι => 2)) 的单射性。 -/ theorem elimInrGt_5 : Function.Injective (bottomA : ι → inrE (fun _ : ι => 2)) := fun l l' h => by
  simpa [bottomA] using congrArg (fun v : inrE (fun _ : ι => 2) => v.1.1) h
/-- 证明 f = g。 -/ theorem fEq_12 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g := MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h
/-- 给出 smDep p (fun _ : ι => 2) (PFC p) ω γ 的上界。 -/ theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => 2) (PFC p) ω γ ≤ smDep p (fun _ : ι => 2) (PFC p) ω γ' := fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 用反证法证明左端元素属于 smDep p _ (PFC p) ω γ。 -/ theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : ExpSr p 2 ι) ∈ smDep p _ (PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [idlEqP] using h
/-- 用归纳法证明左端元素属于 smDep p _ (PFC p) ω (∑ s ∈ S, c s)。 -/ theorem prodMemDep {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → ExpSr p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ smDep p _ (PFC p) ω (c s)) : ∏ s ∈ S, f s ∈ smDep p _ (PFC p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mulDep (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))
/-- 求出 (symbol p 2 g).coeff 0 的等价表达式。 -/ theorem symbolEqRename (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename bottomA (map (Int.castRingHom (PFC p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := ExpSr p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (aevalId p (fun _ : ι => 2) (PFC p))) =
      (rename bottomA : MvPolynomial ι (PFC p) →ₐ[PFC p] ExpSr p 2 ι).toRingHom.comp (map (Int.castRingHom (PFC p))) :=
    fEq_12 fun l => by simp [aevalId, bottomA, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, WittVector.constantCoeff_apply] at this
  exact this
/-- 求出 (symbol p 2 g).coeff 0 ^ p 的等价表达式。 -/ theorem symbolEq_4 (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = mvPolySubfield p 2 g := by
  have : CharP (ExpSr p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PFC p)) p
  have h : (frobenius (ExpSr p 2 ι) p).comp
      ((rename bottomA : MvPolynomial ι (PFC p) →ₐ[PFC p] ExpSr p 2 ι).toRingHom.comp (map (Int.castRingHom (PFC p)))) =
      (grpOver p (fun _ : ι => 2) (PFC p)).toRingHom.comp (map (Int.castRingHom (PFC p))) := fEq_12 fun l => by simp [grpOver, aevalId, bottomA, frobenius_def]
  rw [symbolEqRename]
  simpa [frobenius_def, mvPolySubfield] using RingHom.congr_fun h g
/-- 求出 idlEqP p ω (Finsupp.mapDomain bottomA d) 的等价表达式。 -/ theorem finsuppEqSum_27 (ω : ι → ℝ) (d : ι →₀ ℕ) :
    idlEqP p ω (Finsupp.mapDomain bottomA d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [natBd, bottomA, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring
/-- 改写后证明左端元素属于 smDep p _ (PFC p) ω (c / p)。 -/ theorem symbolMemSubmodDep_5 (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) : (symbol p 2 g).coeff 0 ∈ smDep p _ (PFC p) ω (c / p) := by
  classical
  rw [symbolEqRename]
  refine depIffSupp.2 fun a ha => ?_
  rw [support_rename_of_injective elimInrGt_5] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppEqSum_27]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)
/-- 逐步推得左端元素属于 smDep p _ (PFC p) 1 (2 / p)。 -/ theorem symbolMemSubmodDep_6 (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ smDep p _ (PFC p) 1 (2 / p) := by
  refine symbolMemSubmodDep_5 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this
/-- 改写后证明系数的归属条件。 -/ theorem symbolMemSubmodDep_3 (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) : (symbol p 2 g).coeff 0 ∈ smDep p _ (PFC p) (fun l => (w l : ℝ)) (m / p) := by
  refine symbolMemSubmodDep_5 _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]
section IdxMat
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
/-- 给出 submodSubfield_53 的逐点定义。 -/ def submodSubfield_53 (t : ℕ) : Submodule (PFC p) (ExpSr p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s), Submodule.span (PFC p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (smDep p _ _ 1 (t * D) ⊓ smDep p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))
/-- 给出 mvPolyAux_297 的逐点定义。 -/ def mvPolyAux_297 (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (PFC p) (ExpSr p 2 ι) :=
  sm15 p (PFC p) 2 D (fun i => symbol p 2 (ρ i)) * smDep p _ _ 1 c
end IdxMat
variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ} {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}
/-- 给出 submodSubfield_25 p w g m o D E V 的上界。 -/ theorem submodSubfieldBound_11 : submodSubfield_25 p w g m o D E V ≤ submodSubfield_53 p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp
/-- 化简后得到左端元素属于 submodSubfield_53 p w g m o D E V 0。 -/ theorem submodSubfieldMembership : (1 : ExpSr p 2 ι) ∈ submodSubfield_53 p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨depMembership_2 (by simp), depMembership_2 (by simp)⟩, by simp⟩
/-- 以 submodSubfield_53 p w g m o D E V (i + j) 为上界。 -/ theorem submodSubfieldBound_10 (i j : ℕ) :
    submodSubfield_53 p w g m o D E V i * submodSubfield_53 p w g m o D E V j ≤ submodSubfield_53 p w g m o D E V (i + j) := by
  simp only [submodSubfield_53, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨realAux_85, hGrpOverEq_8⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact depBound (le_of_eq (by push_cast; ring)) (mulDep hq₁ realAux_85)
    · refine depBound (le_of_eq ?_) (mulDep hq₂ hGrpOverEq_8)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring
/-- 给出 submodSubfield_53 p w g m o D E V t 的上界。 -/ theorem submodSubfieldLeSubmodDep (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    submodSubfield_53 p w g m o D E V t ≤ smDep p _ (PFC p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := prodMemDep (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => powDep (symbolMemSubmodDep_6 (g s) (hg s)) (a s)
  refine depBound ?_ (mulDep hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith
/-- 改写后证明 r * q ∈ mvPolyAux_297 p D ρ (c + d)。 -/ theorem mulMemMvPoly_4 {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : ExpSr p 2 ι} (hr : r ∈ mvPolyAux_297 p D ρ c)
    (hq : q ∈ smDep p _ (PFC p) 1 d) : r * q ∈ mvPolyAux_297 p D ρ (c + d) := by
  have : mvPolyAux_297 p D ρ c * smDep p _ (PFC p) 1 d ≤ mvPolyAux_297 p D ρ (c + d) := by
    rw [mvPolyAux_297, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => mulDep hx hy)
  exact this (Submodule.mul_mem_mul hr hq)
/-- 给出 mvPolyAux_297 p D ρ c 的上界。 -/ theorem mvPolyBound_48 {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : mvPolyAux_297 p D ρ c ≤ mvPolyAux_297 p D ρ c' :=
  mul_le_mul' le_rfl (depBound h)
/-- 给出 mvPolyAux_297 p D ρ c 的上界。 -/ theorem mvPolyLeSubmod_2 {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    mvPolyAux_297 p D ρ c ≤ submodAux_57 p 2 k ρ := mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (depBound (by exact_mod_cast hk)))) (depBound hc)
/-- 用归纳法证明子域的归属条件。 -/ theorem comapLinMap (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : ExpSr p 2 ι}
    (hx : x ∈ smDep p _ (PFC p) 1 D) (hx' : x ∈ submodSubfield_25 p w g m o D E V ⊔ submodAux_57 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ submodSubfield_53 p w g m o D E V t ⊔ mvPolyAux_297 p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using submodSubfieldMembership)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ mvPolyAux_297 p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ submodSubfield_53 p w g m o D E V (t + 1) := submodSubfieldBound_10 t 1 (Submodule.mul_mem_mul hn (submodSubfieldBound_11 hy))
    have h₂ : z * n ∈ mvPolyAux_297 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      mvPolyBound_48 (by push_cast; nlinarith) (mulMemMvPoly_4 hz' (submodSubfieldLeSubmodDep hg t hn))
    have h₃ : r * x ∈ mvPolyAux_297 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) := mvPolyBound_48 (by push_cast; nlinarith) (mulMemMvPoly_4 hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))
/-- 给出 submodSubfield_53 p w g m o D E V T 的上界。 -/ theorem submodSubfieldLeUse {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (hUseEqUniv : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    submodSubfield_53 p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (PFC p) {mvPolySubfield p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (smDep p _ _ 1 k ⊓ smDep p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have hdivAux : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := hUseEqUniv ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast hdivAux s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine depBound ?_ (mulDep (prodMemDep Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => powDep (symbolMemSubmodDep_6 (g s) (hg s).1) _) hq₁)
    have hr2Aux : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => hr2Aux s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have conjAux_3 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine depBound ?_ (mulDep (prodMemDep Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => powDep (symbolMemSubmodDep_3 w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) = p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [hdivAux s]
        ring
      rw [this]
      push_cast
      ring
    have hSumEq_40 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hSumEq_40]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have hpowA : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s = mvPolySubfield p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← symbolEq_4, ← pow_mul, ← pow_add, ← hdivAux s]
    have hb : mvPolySubfield p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, mvPolySubfield p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [mvPolySubfield, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => hpowA s, Finset.prod_mul_distrib]
    ring
end PrimeMvPolyCond_32
open PrimeMvPolyCond_32 in
/-- 用多项式估计证明条件 PrimeMvPolyCond_32。 -/ theorem useMulPow : PrimeMvPolyCond_32 := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk hUseEqUniv
  have hx := comapLinMap (fun s => (hg s).1) hΛ hmem T
  have hpowA : mvPolySubfield p 2 (Λ ^ T) * P ^ T = (mvPolySubfield p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [mvPolySubfield, map_pow]
  unfold InfinitePlaceFinitePlaceCond
  rw [hpowA]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (submodSubfieldLeUse ho hg hE hk hUseEqUniv submodSubfieldMembership)
  · have hValueEqZero_19 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (submodSubfieldLeUse   ho hg hE hk hUseEqUniv) (mvPolyLeSubmod_2 hValueEqZero_19 hc) hx
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M63147
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial
open APF.ResGeo (PFC)
namespace PrimeDepCond_10
variable (p : ℕ) [hp : Fact p.Prime]
/-- 根据条件分段定义 mvPolyAux_818。 -/ def mvPolyAux_818 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)
omit hp in
/-- 求出 bind₁ f (wittPolynomial p ℤ 1) 的等价表达式。 -/ theorem bindEqPow_2 {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]
/-- 化简后得到 (C (p : ℤ) : MvPolynomial σ ℤ) 非零。 -/ theorem mvPolyNeZero_58 {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero
/-- 求出 C (p : ℤ) * WittVector.wittAdd p 1 的等价表达式。 -/ theorem wittVectorEqPow_2 : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) := WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h
/-- 求出 C (p : ℤ) * mvPolyAux_818 p 的等价表达式。 -/ theorem mvPolyEqPow_10 : C (p : ℤ) * mvPolyAux_818 p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (wittVectorEqPow_2 p)
  simpa [mvPolyAux_818] using h
/-- 求出 WittVector.wittAdd p 1 的等价表达式。 -/
theorem wittVectorEqRename : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (mvPolyAux_818 p) := by
  apply mul_left_cancel₀ (mvPolyNeZero_58 p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (mvPolyEqPow_10 p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination wittVectorEqPow_2 p - h
/-- 求出 WittVector.wittMul p 1 的等价表达式。 -/ theorem wittVectorEqMvPoly_3 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (mvPolyNeZero_58 p)
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) := WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h
/-- 改写后证明 WittVector.wittNeg p 1 = -X (0, 1)。 -/ theorem wittVectorEq_149 (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (mvPolyNeZero_58 p)
  have h := wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) := WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h
variable {p}
/-- 求出 (x + y).coeff 1 的等价表达式。 -/ theorem coeffEq_56 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (mvPolyAux_818 p) := by
  rw [WittVector.add_coeff, wittVectorEqRename]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have hvAux : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hvAux]
  rfl
/-- 求出 (x * y).coeff 1 的等价表达式。 -/ theorem coeffEq_80 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, wittVectorEqMvPoly_3]
  simp [WittVector.peval]
/-- 改写后证明 (-x).coeff 1 = -x.coeff 1。 -/ theorem coeffEq_388 (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, wittVectorEq_149 p hp2]
  simp [WittVector.peval]
/-- 求出 aeval ![a, b] (dep6 p) 的等价表达式。 -/ theorem aevalEq_508 {S : Type} [CommRing S] [Algebra (PFC p) S] (a b : S) :
    aeval ![a, b] (dep6 p) = aeval ![a, b] (mvPolyAux_818 p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (PFC p) →ₐ[PFC p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, coeffEq_56] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, dep6] at h ⊢
  exact h.symm
/-- 求出 dep6 p 的等价表达式。 -/ theorem depEqAlgebraMap_4 : dep6 p = map (algebraMap ℤ (PFC p)) (mvPolyAux_818 p) := by
  have h := aevalEq_508 (p := p) (S := MvPolynomial (Fin 2) (PFC p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (PFC p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := PFC p), aeval_X_left_apply] at h
  exact h
variable (p) in
/-- 改写后证明 (mvPolyAux_818 p).IsHomogeneous p。 -/ theorem mvPolyIsHomog_84 : (mvPolyAux_818 p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := ((hx 0).add (hx 1)).sub h2
  rw [← mvPolyEqPow_10] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd
end PrimeDepCond_10
/-- 改写后证明条件 PrimeDepCond_10。 -/ theorem coeffEqAevalEq : PrimeDepCond_10 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, PrimeDepCond_10.coeffEq_388 hp2 x⟩⟩
  · rw [PrimeDepCond_10.depEqAlgebraMap_4]
    exact (PrimeDepCond_10.mvPolyIsHomog_84 p).map _
  · rw [PrimeDepCond_10.coeffEq_56, PrimeDepCond_10.aevalEq_508]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (PFC p) S), ← map_natCast (algebraMap (ZMod p) (PFC p)), ZMod.natCast_self, map_zero, map_zero]
    rw [PrimeDepCond_10.coeffEq_80, hS]
    ring
end Arithmetic.Flat.SlopeTwoReduction
end
end
