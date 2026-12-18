import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 给多项式的次数和系数设置共同上界，考察加法、乘法和代换造成的增长。 -/

/- P.M83604 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 要求Monotone等条件同时成立。 -/
def ValH (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b
/-- 取jump为G^[G^[99] b] b。 -/
def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b
/-- 要求ValH等条件同时成立。 -/
def Lift (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, G^[99] b ≤ G' b
/-- 要求ValH等条件同时成立。 -/
def ClosedCondDimCond (i : ℕ) (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, jump^[i] G b ≤ G' b
/-- 要求G'。 -/
def ChainValid (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'
/-- 要求P.totalDegree的上界。 -/
def BddDegA (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
/-- 要求q.natDegree的上界。 -/
def NatDegreeBddDegreeCond (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, BddDegA g (q.coeff k)
/-- 要求所需的H存在。 -/
def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ BddDegA e H ∧ aeval t H = 0
/-- 要求Exceptional。 -/
def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y
/-- 要求所需的a存在。 -/
def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, BddDegA g a ∧ BddDegA g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a
/-- 要求aeval等条件同时成立。 -/
def AevalPderivCond {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0
/-- 要求求值为零。 -/
def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0
/-- 要求g'等条件同时成立。 -/
def MvPolyBddDegreeCond : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → BddDegA g P → BddDegA g' P) ∧ BddDegA g (0 : MvPolynomial σ ℤ) ∧
      (∀ i : σ, BddDegA 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → BddDegA g (C m : MvPolynomial σ ℤ)) ∧
      (BddDegA g P → BddDegA g (-P)) ∧
  (BddDegA g P → BddDegA g Q → BddDegA (g + 1) (P + Q)) ∧
      (BddDegA g P → BddDegA g' Q → BddDegA (g + g') (P * Q)) ∧
  (BddDegA g P → ∀ k, BddDegA (k * g) (P ^ k)) ∧ (BddDegA g P → ∀ i, BddDegA (2 * g) (pderiv i P)) ∧
  (BddDegA g P → ∀ f : σ → τ, BddDegA g (rename f P)) ∧ (BddDegA g P → P.support.card ≤ 2 ^ g) ∧
  (BddDegA g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, BddDegA g' (f i)) →
      BddDegA (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, BddDegA g (f i)) →
    BddDegA (g + s.card) (∑ i ∈ s, f i) ∧ BddDegA (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, BddDegA g (M i j)) →
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, BddDegA g R → ∀ a, BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, BddDegA g R → NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) → BddDegA (2 * g + 1) R
end Arithmetic.V.EffectiveForm
end
end

/- P.M18533 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
namespace Arithmetic.V.SubIffFam
/-- 取arithmeticAux为(a + b + 2) ^ (a + 10) ^ 2。 -/
def arithmeticAux (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2
/-- 要求Monotone等条件同时成立。 -/
def MonotoneCond (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, arithmeticAux a b ≤ G b
/-- 要求MonotoneCond等条件同时成立。 -/
def MatIsSymmCases (a : ℕ) (G G' : ℕ → ℕ) : Prop := MonotoneCond a G ∧ ∀ b, G^[9] b ≤ G' b
/-- 要求MonotoneCond等条件同时成立。 -/
def MonotoneCondCond : Prop := ∀ a : ℕ, MonotoneCond a (arithmeticAux a) ∧
    (∀ i b, (arithmeticAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, MonotoneCond a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → MatIsSymmCases a G^[9 ^ i] G'
end Arithmetic.V.SubIffFam
end
end

/- P.M87822 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
namespace Arithmetic.V.SubIffFam
/-- 由整数约束推出和式的上界。 -/
private lemma addBound_68 (a b : ℕ) : a + b + 2 ≤ arithmeticAux a b := by
  unfold arithmeticAux
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
/-- 由整数约束推出Monotone。 -/
private lemma monotoneAux_19 (a : ℕ) : Monotone (arithmeticAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_373 (a b : ℕ) :
    ∀ i, a + 2 + (arithmeticAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := powBoundAux_373 a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (arithmeticAux a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have hexpAux : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (arithmeticAux a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) hexpAux
namespace MonotoneCond
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出id的上界。 -/
private lemma idLeG (hG : MonotoneCond a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((addBound_68 a b).trans (hG.2 b))
/-- 由hG.1.iterate推出幂的上界。 -/
private lemma powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.idLeG hij b')
/-- 由整数约束推出幂的上界。 -/
private lemma derivle (hG : MonotoneCond a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _
/-- 由多项式不等式推出乘积的上界。 -/
private lemma mulLeMax (hG : MonotoneCond a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.derivle (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 由整数约束推出MatIsSymmCases。 -/
private lemma iterateMonotoneIterateOfIdLe (hG : MonotoneCond a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : MatIsSymmCases a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.idLeG (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b
end MonotoneCond
/-- 由整数约束推出MonotoneCondCond。 -/
theorem monotoneLeRfl : MonotoneCondCond := fun a =>
  ⟨⟨monotoneAux_19 a, fun _ => le_rfl⟩,
    fun i b => (by omega : (arithmeticAux a)^[i] b ≤ a + 2 + (arithmeticAux a)^[i] b).trans
      (powBoundAux_373 a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.powBoundAux_6 hij hb,
      fun _ _ _ _ hx he => hG.derivle hx he,
      fun _ _ _ _ hx hy => ⟨hG.mulLeMax hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.iterateMonotoneIterateOfIdLe h⟩⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M82205 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 汇集K、τ等数据。 -/
structure FieldCharZeroCharZeroQuotData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y
/-- 取projectionType82205为T。 -/
private abbrev projectionType82205 {T : Sort*} (_ : T) := T
/-- 给出projectionType82205的实例。 -/
instance : projectionType82205 @FieldCharZeroCharZeroQuotData.field := @FieldCharZeroCharZeroQuotData.field
/-- 给出projectionType82205的实例。 -/
instance : projectionType82205 @FieldCharZeroCharZeroQuotData.charZero := @FieldCharZeroCharZeroQuotData.charZero
/-- 给出projectionType82205的实例。 -/
instance : projectionType82205 @FieldCharZeroCharZeroQuotData.fintype := @FieldCharZeroCharZeroQuotData.fintype
/-- 要求基数的上界。 -/
def FieldCharZeroCharZeroQuotData.FamA (E : FieldCharZeroCharZeroQuotData) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)
/-- 由adjoin构造gen。 -/
abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)
namespace CardAbs
variable (G : ℕ → ℕ)
/-- 要求AlgOfSize等条件同时成立。 -/
def AlgOfSizeNatAbsCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧
      AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)
/-- 要求E.K等条件同时成立。 -/
def DegreeOneTransfer : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x →
      AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det
/-- 要求Exceptional。 -/
def InrInlCarrier : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamA g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z
/-- 要求所需的P存在。 -/
def FamAlgIndependentCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.FamA g c → E.FamA g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      BddDegA (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0
/-- 要求所需的c存在。 -/
def MatrixMvPolyCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m
/-- 要求QuotOfSize。 -/
def Quot : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.FamA g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x
/-- 要求所需的a存在。 -/
def Span : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.FamA g c → E.FamA g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j
/-- 要求所需的P存在。 -/
def SmCol : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  BddDegA (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0
/-- 要求AlgOfSize。 -/
def DerivationFamCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.FamA g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)
/-- 要求所需的H存在。 -/
def MvPolyAlgOfSizeCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → BddDegA g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      BddDegA (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0
/-- 要求AlgOfSize。 -/
def CharZeroMvPolyCond_2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, BddDegA g (ρ i)) →
      AevalPderivCond T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)
/-- 要求所需的W存在。 -/
def Integral : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.FamA g c → E.FamA g z → AlgOfSize g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0
/-- 要求所需的ϑ存在。 -/
def FamIsAlgCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.FamA g c → E.FamA g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}
/-- 要求AlgOfSizeNatAbsCond等条件同时成立。 -/
def ColumnAxioms : Prop := AlgOfSizeNatAbsCond G ∧ DegreeOneTransfer G ∧ InrInlCarrier G ∧ FamAlgIndependentCond_2 G ∧ Quot G ∧ Span G ∧
    SmCol G ∧ DerivationFamCond G ∧
  MvPolyAlgOfSizeCond G ∧ CharZeroMvPolyCond_2 G ∧ Integral G ∧ FamIsAlgCond G
end CardAbs
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M96079 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace MatrixMvPolyCond_2
/-- 逐点验证所需的r存在。 -/
theorem linearIndependentEqSubmod {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanA]
/-- 改写后证明所需的r存在。 -/
theorem matrixNeSubmod {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanA⟩ := linearIndependentEqSubmod (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, linearIndependentAux_54, hspan'⟩ := linearIndependentEqSubmod (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card linearIndependentAux_54
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := linearIndependentAux_54
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanA]
    exact Submodule.subset_span ⟨m, rfl⟩
end MatrixMvPolyCond_2
end Arithmetic.V.EffectiveForm.CardAbs
end
end
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
variable {ι : Type} [DecidableEq ι]
end Arithmetic.Variants.TupleHeightInequality.CardAbs
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
/-- 要求系数为零。 -/
def CharZeroDerivationCond_6 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0
end Arithmetic.Variants.TupleHeightInequality.CardAbs
end
end
end

/- P.M40024 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial
namespace CharZeroDerivationCond_6
variable {S N : Type} [CommRing S] [DecidableEq N]
/-- 由ofCoeff构造mvPolyAux_192。 -/
def mvPolyAux_192 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)
omit [DecidableEq N] in
/-- 由定义得系数恒等式。 -/
theorem mvPolyEqCoeff_6 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mvPolyAux_192 f P).coeff m = f (P.coeff m) := rfl
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqDerivative_3 (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mvPolyAux_192 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p + q) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p + mvPolyAux_192 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [mvPolyEqCoeff_6]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p * X j) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true,
          map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj,
          ite_false,
        map_zero]
      ring
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqCoeff_9 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]
/-- 用反证法证明系数恒等式。 -/
theorem coeffEqZero_20 {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← evalEqCoeff_9 φ z hz P, hP, map_zero]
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
    set Q := mvPolyAux_192 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← evalEqDerivative_3 (D k) z d k (hD k), hP, map_zero]
    have hCoeffEq : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := hlowAux α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        hlowAux _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := coeffEqZero_20 φ z d D hz hd hD n Q (β - Finsupp.single k 1) hdegAux hQz hCoeffEq
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := hlowAux _ (by omega)
    rw [hQ] at key
    simp [mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)
end CharZeroDerivationCond_6
/-- 用反证法证明该结论。 -/
theorem absurdMemSupportIff : CharZeroDerivationCond_6 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP hminAux
  refine CharZeroDerivationCond_6.coeffEqZero_20 φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (hminAux α (mem_support_iff.2 h)) (not_le.2 hα)
end Arithmetic.Variants.TupleHeightInequality.CardAbs
end
end
end

/- P.M80674 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}
namespace ValH
/-- 由整数约束推出和式的上界。 -/
theorem addBound_4 (h : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)
/-- 由整数约束推出大小关系。 -/
theorem valStrictBd2 (h : ValH G) (b : ℕ) : b < G b := by have := h.addBound_4 b; omega
/-- 用归纳法证明和式的上界。 -/
theorem addLeMax (h : ValH G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.valStrictBd2 (G^[i] b); omega
/-- 由le_add_right推出幂的上界。 -/
theorem bLePow (h : ValH G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.addLeMax i b)
/-- 改写后证明幂的上界。 -/
theorem powLeSize (h : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))
/-- 由hx.trans推出幂的上界。 -/
theorem up (h : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.powLeSize hij le_rfl)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_33 (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)
/-- 由整数约束推出幂的上界。 -/
theorem derivle (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.powBoundAux_33 (by omega) (by omega)
/-- 由多项式不等式推出和式的上界。 -/
theorem addmem (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundAux_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
/-- 由trans推出x.factorial的上界。 -/
theorem factorialLeExp (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivle hx hx)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_7 (h : ValH G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.powBoundAux_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundAux_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))
/-- 由h.1.iterate推出ValH。 -/
theorem iterate (h : ValH G) {i : ℕ} (hi : 0 < i) : ValH G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩
/-- 由h.powLeSize推出幂的上界。 -/
theorem powLeJump_2 (h : ValH G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b :=
  h.powLeSize hn le_rfl
/-- 由整数约束推出幂的上界。 -/
theorem powLeJump (h : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.powLeJump_2 (h.up (h.derivle (le_trans (by norm_num) (h.powBoundAux_7 b))
    (le_trans (by omega) (h.powBoundAux_7 b))) (by norm_num))
/-- 由h.powLeJump推出jump的上界。 -/
theorem xLeJump (h : ValH G) (b : ℕ) : G b ≤ jump G b := h.powLeJump (i := 0) (by norm_num) b
/-- 由hb推出ValH。 -/
theorem jump (h : ValH G) : ValH (jump G) :=
  ⟨fun _ _ hb => h.powLeSize (h.powLeSize le_rfl hb) hb, fun b => (h.2 b).trans (h.xLeJump b)⟩
/-- 用归纳法证明ValH。 -/
theorem valuationCondEffectiveForm (h : ValH G) (i : ℕ) : ValH (EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump
/-- 用归纳法证明幂的上界。 -/
theorem jumpLeRoot (h : ValH G) (i j b : ℕ) : EffectiveForm.jump^[i] G b ≤ EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationCondEffectiveForm _).xLeJump b)
/-- 由h.powLeSize推出幂的上界。 -/
theorem facBd2 (h : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValH
/-- 由h.1.up推出G'的上界。 -/
theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)
/-- 改写后证明Lift。 -/
theorem ClosedCondDimCond.lift {i : ℕ} (h : ClosedCondDimCond (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩
end Arithmetic.V.EffectiveForm
end
end

/- P.M23272 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}
namespace ValH
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLeMax (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.powBoundAux_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
end ValH
end Arithmetic.V.EffectiveForm
end
end

/- P.M10481 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial Finset
variable {σ τ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 由定义得BddDegA的等价刻画。 -/
private theorem boundedDegreeIffTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} :
    BddDegA g P ↔ P.totalDegree ≤ g ∧ supportCoeff_2 P ≤ 2 ^ g := Iff.rfl
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 化简后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg, Int.natAbs_neg]
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 改写后证明supportCoeff_2为一。 -/
private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2]; rfl
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐步推得乘积的上界。 -/
private theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _))
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        unfold supportCoeff_2
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 用归纳法证明幂的上界。 -/
private theorem supportCoeffBound_10 (P : MvPolynomial σ ℤ) (k : ℕ) :
    supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 改写后证明乘积的上界。 -/
private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne_3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 逐步推得supportCoeff_2的上界。 -/
private theorem supportCoeffBound_18 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    supportCoeff_2 P ≤ supportCoeff_2 R := by
  classical
  calc supportCoeff_2 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ supportCoeff_2 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd
/-- 改写后证明f.sum的上界。 -/
private theorem sumBound_45 {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _
/-- 由定义得m.sum的上界。 -/
private theorem degreeBoundAux (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := sumBound_45 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h
/-- 分情形证明monomial的上界。 -/
private theorem monomialLeSum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
/-- 改写后证明和式的上界。 -/
private theorem totalDegreeLeSupportCoeff {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, BddDegA g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ supportCoeff_2 (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (supportCoeffBound_4 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
/-- 逐步推得求值的上界。 -/
private theorem aevalLeSum_2 {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff_2 (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_8 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs_2]
    refine Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff_2 (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_10 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
/-- 改写后证明sumAlgEquiv恒等式。 -/
private theorem sumAlgEquivEqMonom (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl
/-- 用归纳法证明系数恒等式。 -/
private theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquivEqMonom, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 用归纳法证明optionEquivLeft恒等式。 -/
private theorem mvPolyEqPoly_2 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]
/-- 化简后证明和式恒等式。 -/
private theorem rEqRange_2 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, mvPolyEqPoly_2, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn
/-- 由le推出幂的上界。 -/
private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree_8 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩
/-- 由mpr推出BddDegA。 -/
private theorem boundedDegreeDegree (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : BddDegA g (monomial m c) :=
  boundedDegreeIffTotalDegree.mpr ⟨(monomialLeSum m c).trans hm, by rwa [supportCoeffLeNatAbs_2]⟩
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_3 : BddDegA g (0 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeDegree (σ := σ) (g := g) 0 0 (by simp) (by simp)
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) (by simp)
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_4 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) hm
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_5 (hP : BddDegA g P) : BddDegA g (-P) := by
  rw [boundedDegreeIffTotalDegree] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [supportCoeffEq_2]; exact hP.2⟩
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegree_6 (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (supportCoeffBound_6 P Q).trans ?_⟩
  rw [pow_succ]
  omega
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_3 (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (supportCoeffBound_8 _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_4 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (supportCoeffBound_10 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeMvPoly_5 (hP : BddDegA g P) (i : σ) : BddDegA (2 * g) (pderiv i P) := by
  rw [boundedDegreeIffTotalDegree] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (monomialLeSum _ _).trans ((sumBound_45 tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((degreeBoundAux m i).trans ((le_totalDegree hm).trans hP.1))
      _ = supportCoeff_2 P * g := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (sLePow g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeRename (f : σ → τ) (hP : BddDegA g P) : BddDegA g (rename f P) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, supportCoeffLeNatAbs_2]
/-- 改写后证明基数的上界。 -/
private theorem supportLeSupportCoeff (P : MvPolynomial σ ℤ) :
    P.support.card ≤ supportCoeff_2 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
/-- 逐步推得BddDegA。 -/
private theorem aevalLeSupportCoeff (hP : BddDegA g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, BddDegA g' (f i)) : BddDegA (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [boundedDegreeIffTotalDegree] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aevalLeSum_2 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aevalLeSum_2 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = supportCoeff_2 P * 2 ^ (g * g') := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeMembership_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff s f hf
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (sLePow _)
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine boundedDegreeIffTotalDegree.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffLeCard _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, supportCoeff_2 (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeCard [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have htermA : ∀ p : Equiv.Perm τ,
      BddDegA (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have hprodA := boundedDegreeMembership_3 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at hprodA
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using hprodA
    · rw [Units.neg_smul, one_smul]
      exact boundedDegree_5 hprodA
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff Finset.univ _ fun p _ => htermA p
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (sLePow n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]
/-- 用外延性验证BddDegA。 -/
private theorem boundedDegreeSumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : BddDegA g R)
    (a : σ →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (supportCoeffBound_18 (e := a.sumElim) ?_ (sumAlgEquivEqCoeff R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← sumAlgEquivEqCoeff]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
/-- 用外延性验证optionEquivLeft。 -/
private theorem optionEquivLeftAux (R : MvPolynomial (Option σ) ℤ) (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) := by
  rw [boundedDegreeIffTotalDegree] at hR
  refine ⟨?_, fun k => boundedDegreeIffTotalDegree.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (supportCoeffBound_18 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegree_16 (R : MvPolynomial (Option σ) ℤ)
    (hq : NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  rw [rEqRange_2 R (n := g + 1) (Nat.lt_succ_of_le hq.1), boundedDegreeIffTotalDegree]
  have hX : ∀ k, supportCoeff_2 (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, supportCoeffLeNatAbs_2]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          supportCoeff_2 (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (supportCoeffBound_8 _ _).trans ?_
          rw [hX, mul_one]
          exact (boundedDegreeIffTotalDegree.mp (boundedDegreeRename some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (sLePow _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
/-- 由g'推出MvPolyBddDegreeCond。 -/
theorem boundedDegree_2 : MvPolyBddDegreeCond := by
  intro σ τ g g' P Q
  refine ⟨boundedDegree_8, boundedDegreeMvPoly_3, boundedDegreeMvPoly, boundedDegreeMvPoly_4, boundedDegree_5, boundedDegree_6, boundedDegree_3,
    boundedDegree_4, boundedDegreeMvPoly_5, fun hP f => boundedDegreeRename f hP,
    fun hP => (supportLeSupportCoeff P).trans (boundedDegreeIffTotalDegree.mp hP).2, aevalLeSupportCoeff,
    fun s f hf => ⟨boundedDegreeMembership_2 s f hf, boundedDegreeMembership_3 s f hf⟩, fun M hM => boundedDegreeCard M hM,
    boundedDegreeSumAlgEquiv, optionEquivLeftAux, boundedDegree_16⟩
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M51896 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
namespace MvPolyBddDegreeCond
variable {σ τ : Type}
/-- 以求和定义supportCoeff。 -/
def supportCoeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]
/-- 化简后证明supportCoeff为零。 -/
theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff]
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, Int.natAbs_neg]
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
theorem supportCoeffBound {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明supportCoeff恒等式。 -/
theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeffEqZero]
  · simp [supportCoeff, support_monomial, hc]
/-- 改写后证明乘积的上界。 -/
theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]
/-- 改写后证明supportCoeff为一。 -/
theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffLeNatAbs]
  rfl
/-- 用归纳法证明乘积的上界。 -/
theorem supportCoeffBound_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 化简后证明幂的上界。 -/
theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P
/-- 改写后证明supportCoeff的上界。 -/
theorem supportCoeffBound_9 (f : σ → τ) (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) ≤ supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, supportCoeffLeNatAbs]
/-- 分情形证明P.totalDegree的上界。 -/
theorem totalDegreeBound (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]
/-- 逐步推得pderiv的上界。 -/
theorem pderivEqZero (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub
/-- 改写后证明supportCoeff的上界。 -/
theorem supportCoeffLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) :
    supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegreeBound P ha i)
/-- 逐步推得和式的上界。 -/
theorem infLeHt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ supportCoeff (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ supportCoeff (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := supportCoeffBound _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change supportCoeff (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, supportCoeffLeNatAbs]
  norm_num
/-- 由totalDegree_C推出BddDegA。 -/
theorem boundedDegreeMvPoly_4 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change supportCoeff (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, supportCoeffLeNatAbs]
/-- 由totalDegree_neg推出BddDegA。 -/
theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (supportCoeffEq P).le.trans hP.2⟩
/-- 整理多项式得BddDegA。 -/
theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := supportCoeffBound_3 _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring
/-- 由totalDegree_mul推出BddDegA。 -/
theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩
/-- 逐步推得BddDegA。 -/
theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) :
    BddDegA (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc supportCoeff (P ^ k) ≤ supportCoeff P ^ k := supportCoeffBound_7 _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMvPoly_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(pderivEqZero P i).trans (hP.1.trans (by omega)), ?_⟩
  calc supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := supportCoeffLeTotalDegree P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_9 f P).trans hP.2⟩
/-- 整理多项式得BddDegA。 -/
theorem boundedDegreeMembership_2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := infLeHt s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeMembership_3 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 逐步推得乘积的上界。 -/
theorem idealEqCard {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, BddDegA b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree :=
            totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ supportCoeff (C (P.coeff d)) * supportCoeff (∏ i ∈ d.support, Q i ^ d i) := supportCoeffBound_2 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, supportCoeffLeNatAbs]
        refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans
            (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left _ hsum))
/-- 逐步推得BddDegA。 -/
theorem aevalLeSupportCoeff {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA g' (Q i)) : BddDegA (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (idealEqCard P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc supportCoeff (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun d hd => (idealEqCard P hP.1 Q hQ hd).2)
      _ = supportCoeff P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm
/-- 化简后证明BddDegA。 -/
theorem boundedDegree_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (u : ℤˣ) :
    BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using boundedDegree_5 hP
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeCard {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have htermA : ∀ p : Equiv.Perm τ, BddDegA (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    boundedDegree_30 (boundedDegreeMembership_3 Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := infLeHt Finset.univ _ fun p (_ : p ∈ Finset.univ) => htermA p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have hfactImpl : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ hfactImpl
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf
/-- 逐步推得BddDegA。 -/
theorem boundedDegree_24 {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : BddDegA g P) : BddDegA g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs :=
        (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)
/-- 化简后证明sumAlgEquiv恒等式。 -/
theorem sumAlgEquivEqMonom (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]
/-- 用归纳法证明系数恒等式。 -/
theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquivEqMonom, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 用外延性验证BddDegA。 -/
theorem boundedDegreeSumAlgEquiv {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : BddDegA g R)
    (a : σ →₀ ℕ) :
    BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine boundedDegree_24 (Finsupp.sumElim a) (fun b b' h => ?_) (sumAlgEquivEqCoeff R a)
      (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 改写后证明optionEquivLeft。 -/
theorem optionEquivLeftAux {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1),
      fun k => ?_⟩
  refine boundedDegree_24 (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 改写后证明和式恒等式。 -/
theorem rEqRange (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegree_16 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [rEqRange R]
  have htermA : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        supportCoeff (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := boundedDegreeRename (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_2 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := infLeHt _ _ htermA
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
end MvPolyBddDegreeCond
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M65388 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
namespace IsWeightedHomogLogHeightTheory
open NumberField Height MvPolynomial Module
/-- 要求Pi.single等条件同时成立。 -/
def MatDer {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n
/-- 逐点定义logHeightAux。 -/
noncomputable def logHeightAux {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F)
    (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l
end IsWeightedHomogLogHeightTheory
end
end

/- P.M77818 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.MvPDen
open NumberField Height MvPolynomial Module
section
variable {F : Type} [Field F]
open Classical in
/-- 按条件分段定义finitePlaceLog。 -/
def finitePlaceLog [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
/-- 逐点定义coeffHeight。 -/
def coeffHeight [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2
/-- 要求和式为零。 -/
def EqnH {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0
open Classical in
/-- 汇集m、W等数据。 -/
structure MvPolyPosHomogTrueData (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)
open Classical in
/-- 按条件分段定义valueAux。 -/
def MvPolyPosHomogTrueData.valueAux {τ L : Type} {Λ : Set τ} (s : MvPolyPosHomogTrueData F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))
/-- 汇集glue、radial等数据。 -/
structure MvPolyPosHomogTrueData.MvPolyGlueEqnCondTrueData {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : MvPolyPosHomogTrueData F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, EqnH ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.valueAux a b z y =
      z b ^ (s.W + s.k) * s.valueAux a c z y
  radial : ∀ y, EqnH ρ z y → ∀ a b (t : F), s.valueAux a b z (y + t • z) = s.valueAux a b z y
  free : ∀ y : τ → AlgebraicClosure F, EqnH ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.valueAux a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)
/-- 要求所需的c存在。 -/
def AlgClosureAevalCond (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end
/-- 要求rangeNonunits等条件至少一项成立。 -/
def NumFieldMvPolyCond_20 (rangeNonunits : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : MvPolyPosHomogTrueData F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → rangeNonunits ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvPolyGlueEqnCondTrueData ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ finitePlaceLog (fun _ => ()) Λ z +
        A n * (coeffHeight ρ + coeffHeight s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
/-- 要求rangeNonunits等条件至少一项成立。 -/
def NumFieldMvPolyCond_18 (rangeNonunits : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → rangeNonunits ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → AlgClosureAevalCond Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          finitePlaceLog (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
end Arithmetic.MvPDen
end
namespace Arithmetic.MvPDen
/-- 取matEqPlace为n + (e n + 1) ^ (e n + 1)。 -/
def matEqPlace (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
/-- 取mvPolyAux_105为(matEqPlace e)^[j] n。 -/
def mvPolyAux_105 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (matEqPlace e)^[j] n
/-- 逐点定义rangeSup_4。 -/
def rangeSup_4 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (mvPolyAux_105 e n j) d
/-- 取factorialMvPoly为(n + 2) ^ (2 * (n + 2) ^ 2)。 -/
def factorialMvPoly (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
/-- 用幂运算定义factorialMvPoly_2。 -/
def factorialMvPoly_2 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
/-- 取factorialAux_4为q * m ^ 2 ^ q + 1。 -/
def factorialAux_4 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
/-- 用幂运算定义factorialMvPoly_4。 -/
def factorialMvPoly_4 (q m : ℕ) : ℕ := (factorialAux_4 q m + 1) ^ (2 * q)
/-- 用幂运算定义val5。 -/
def val5 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * factorialMvPoly (mvPolyAux_105 e (factorialMvPoly_2 n) (factorialMvPoly_2 n)) + factorialMvPoly_2 n + 1 + 8 *
      (n + 1) ^ 3 +
    factorialMvPoly_4 3 (n + 2) * (n + 1)
/-- 由rangeSup_4构造lift。 -/
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := rangeSup_4 e B (factorialMvPoly_2 n) d
end Arithmetic.MvPDen
noncomputable section
namespace Arithmetic.MvPDen
open NumberField Height MvPolynomial Module IsWeightedHomogLogHeightTheory
open Classical in
/-- 按条件分段定义matrixAux_80。 -/
def matrixAux_80 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1
/-- 要求rangeNonunits等条件至少一项成立。 -/
def MvPolyCardCond_21 (rangeNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), rangeNonunits ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, MatDer β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatDer (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          matrixAux_80 Λ x v p.1.1 p.1.2) ≤
          ∑ s, logHeightAux β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              logHeightAux β x b + finitePlaceLog β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]
end State
end Arithmetic.MvPDen
end
end

/- P.M28929 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.RelativeForm.NumFieldLogHeightCond_6
open Polynomial
/-- 改写后证明minpoly。 -/
theorem minpolyAlgebraMap {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with hAEqAdd
  have hA : aeval A (minpoly k x) = 0 := by
    rw [hAEqAdd, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set SubmodCompletionIterateCond := A.map (algebraMap k L) with algebraMapAux_195
  have hCoeffMemL : aeval SubmodCompletionIterateCond ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have hmapAux : SubmodCompletionIterateCond = (Algebra.ofId k L).mapMatrix A := rfl
    rw [hmapAux, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [hAEqAdd, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L SubmodCompletionIterateCond := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval SubmodCompletionIterateCond ((minpoly k x).map (algebraMap k L))
      ⟨r, hspec, rfl⟩
  rw [hCoeffMemL, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem
end Arithmetic.RelativeForm.NumFieldLogHeightCond_6
namespace Arithmetic.RelativeForm.NumFieldLogHeightCond_6
open Height Height.AdmissibleAbsValues
/-- 化简后证明HasFiniteMulSupport。 -/
private theorem nonarchAbsValMax {K : Type} [Field K] [AdmissibleAbsValues K] (z : K) :
    Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  · fun_prop
/-- 整理多项式得mulHeight₁的上界。 -/
theorem mulHeightLeTotalWeight {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (s : Finset ι) (y : ι → K)
    (x : K) (C : ℝ) (e : ℕ) (hC : 0 ≤ C)
    (hExpBound_8 : ∀ v ∈ archAbsVal (K := K), max (v x) 1 ≤ C * ∏ i ∈ s, max (v (y i)) 1 ^ e)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), max (v x) 1 ≤ ∏ i ∈ s, max (v (y i)) 1 ^ e) :
    mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
  classical
  have hfin := nonarchAbsValMax (K := K)
  have hpowA : ∀ z : K, Function.HasFiniteMulSupport fun v :
      nonarchAbsVal (K := K) ↦ max (v.val z) 1 ^ e :=
    fun z ↦ by have := hfin z; fun_prop
  have hprodA : Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ ∏ i ∈ s,
      max (v.val (y i)) 1 ^ e := by
    have := hpowA; fun_prop
  have hArchAbsValEq : (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod =
      C ^ totalWeight K * ∏ i ∈ s, (archAbsVal.map fun v ↦ max (v (y i)) 1).prod ^ e := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [totalWeight, Multiset.prod_map_pow]
  have hNonarchAbsValEq_2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e =
      ∏ i ∈ s, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (y i)) 1) ^ e := by
    rw [finprod_prod_comm _ _ fun i _ ↦ hpowA (y i)]
    exact Finset.prod_congr rfl fun i _ ↦ (finprod_pow (hfin (y i)) e).symm
  calc mulHeight₁ x
      = (archAbsVal.map fun v ↦ max (v x) 1).prod * ∏ᶠ v : nonarchAbsVal (K := K),
          max (v.val x) 1 :=
        mulHeight₁_eq x
    _ ≤ (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e := by
        refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity) ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) hExpBound_8
        · exact finprod_le_finprod₀ (hfin x) (fun _ ↦ by positivity) hprodA fun v ↦ hnon v.val v.prop
        · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
    _ = C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
        rw [hArchAbsValEq, hNonarchAbsValEq_2]
        simp only [mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring
/-- 逐步推得乘积的上界。 -/
private theorem prodLeMax {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type}
    [Fintype ι]
    (r : ι → K) (t : Finset ι) : v (∏ i ∈ t, r i) ≤ ∏ i, max (v (r i)) 1 := by
  rw [map_prod]
  calc ∏ i ∈ t, v (r i) ≤ ∏ i ∈ t, max (v (r i)) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ le_max_left _ _
    _ ≤ ∏ i, max (v (r i)) 1 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ t) (fun _ _ ↦ by positivity)
          fun _ _ _ ↦ le_max_right _ _
/-- 逐步推得max的上界。 -/
theorem maxLeCard {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type} [Fintype ι]
    (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le h2 hA)
  rw [Finset.esymm_map_val]
  calc v (∑ t ∈ Finset.powersetCard j Finset.univ, t.prod r)
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, v (t.prod r) := v.sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max (v (r i)) 1 :=
        Finset.sum_le_sum fun t _ ↦ prodLeMax v r t
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max (v (r i)) 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hA)
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact_mod_cast Nat.choose_le_two_pow _ _
/-- 改写后证明max的上界。 -/
theorem maxBound_16 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {ι : Type} [Fintype ι] (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  refine max_le ?_ hA
  rw [Finset.esymm_map_val]
  rcases (Finset.powersetCard j (Finset.univ : Finset ι)).eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero]
    exact zero_le_one.trans hA
  · exact (hvAux.apply_sum_le_sup hs).trans
      (Finset.sup'_le hs _ fun t _ ↦ prodLeMax v r t)
end Arithmetic.RelativeForm.NumFieldLogHeightCond_6
namespace Arithmetic.RelativeForm.NumFieldLogHeightCond_6
open MvPolynomial
/-- 由多项式不等式推出乘积的上界。 -/
private lemma prodBound_10 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) (j : ι) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.one_le_prod₀ (fun i _ => hf i)
  nlinarith [hf j]
/-- 逐步推得乘积的上界。 -/
private lemma supportLeProd {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) (m : Fin d →₀ ℕ) (hm : ∑ i, m i ≤ e) :
    v (∏ i, y i ^ m i) ≤ B ^ e := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i, v (y i) ^ m i ≤ ∏ i, B ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (v.nonneg _) ((le_max_left _ _).trans (hB i)) _)
    _ = B ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ e := pow_le_pow_right₀ hB1 hm
/-- 改写后证明和式的上界。 -/
private lemma sumLeN {d e : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ e)
    {m : Fin d →₀ ℕ} (hm : m ∈ P.support) : ∑ i, m i ≤ e := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hP
/-- 改写后证明z.natAbs的上界。 -/
private lemma natAbsIsNonarchimedean_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _
/-- 改写后证明求值的上界。 -/
theorem maxBound_9 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ max (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) 1 * B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  have h : v (aeval y P) ≤ (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * B ^ e := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [map_mul, eq_intCast]
    exact mul_le_mul (natAbsIsNonarchimedean_2 v _)
        (supportLeProd v y B hB1 hB m (sumLeN hP hm))
      (v.nonneg _) (Nat.cast_nonneg _)
  refine max_le (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
  exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hBe
/-- 由线性关系推出求值的上界。 -/
theorem maxBound_10 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {d e : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B)
    (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  refine max_le ?_ hBe
  rw [aeval_def, eval₂_eq']
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  obtain ⟨m, hm, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hvAux)
    (g := fun m => algebraMap ℤ K (P.coeff m) * ∏ i, y i ^ m i) h
  refine hle.trans ?_
  rw [map_mul, eq_intCast]
  have hc : v ((P.coeff m : ℤ) : K) ≤ 1 := hvAux.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (fun a => map_neg_eq_map v a)
  have hmonAux := supportLeProd v y B hB1 hB m (sumLeN hP hm)
  calc v ((P.coeff m : ℤ) : K) * v (∏ i, y i ^ m i) ≤ 1 * B ^ e :=
        mul_le_mul hc hmonAux (v.nonneg _) zero_le_one
    _ = B ^ e := one_mul _
/-- 由线性关系推出max的上界。 -/
theorem maxLeRange_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d : ℕ} (hd : 0 < d)
    (a : Fin d → K) (x : K)
    (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ d * ∏ l, max (v (a l)) 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact one_le_mul_of_one_le_of_one_le hn hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  have hS : v x * v x ^ n ≤ (∑ l, v (a l)) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map, Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxS : v x ≤ ∑ l, v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  calc v x ≤ ∑ l, v (a l) := hxS
    _ ≤ ∑ _l : Fin (n + 1), ∏ l, max (v (a l)) 1 := Finset.sum_le_sum fun l _ =>
        (le_max_left _ _).trans (prodBound_10 (fun l => max (v (a l)) 1)
            (fun _ => le_max_right _ _) l)
    _ = ((n + 1 : ℕ) : ℝ) * ∏ l, max (v (a l)) 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- 由线性关系推出max的上界。 -/
theorem maxLeRange_3 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {d : ℕ} (a : Fin d → K) (x : K) (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ ∏ l, max (v (a l)) 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hx
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  obtain ⟨l, -, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hvAux)
    (g := fun l : Fin (n + 1) => a l * x ^ (l : ℕ)) Finset.univ_nonempty
  have hS : v x * v x ^ n ≤ v (a l) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxa : v x ≤ v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  exact hxa.trans ((le_max_left _ _).trans
    (prodBound_10 (fun l => max (v (a l)) 1) (fun _ => le_max_right _ _) l))
end Arithmetic.RelativeForm.NumFieldLogHeightCond_6
end

/- P.M15747 -/
/- 通过整系数模型和范数界控制分母。 -/
section
namespace Arithmetic.FixedDegree
/-- 取该量为T * (g + 1) + g + 4。 -/
def arithmeticFixedDegree_7 (T g : ℕ) : ℕ := T * (g + 1) + g + 4
/-- 定义该量的取值规则。 -/
def arithmeticFixedDegree_6 (T g n : ℕ) : ℕ := g * (g + arithmeticFixedDegree_7 T g * (n * g + g + 1) + 1)
/-- 用幂运算定义lenAux_4。 -/
def lenAux_4 (T g n len : ℕ) : ℕ :=
  ((g + n + g + arithmeticFixedDegree_7 T g + 2) * (arithmeticFixedDegree_6 T g n + 2) ^ len) ^ 10
/-- 用幂运算定义lenAux_3。 -/
def lenAux_3 (T g n len : ℕ) : ℕ := lenAux_4 T g n len ^ 3 + arithmeticFixedDegree_7 T g + 2 * g + 4
/-- 由整数约束推出幂的上界。 -/
theorem powLeLen (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    arithmeticFixedDegree_6 T g n * (arithmeticFixedDegree_6 T g n + 2) ^ a ≤ lenAux_3 T g n len := by
  unfold lenAux_3 lenAux_4
  set H := arithmeticFixedDegree_6 T g n
  set K := g + n + g + arithmeticFixedDegree_7 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega
/-- 由整数约束推出和式的上界。 -/
theorem lenBound_2 (T g n len : ℕ) :
    lenAux_4 T g n len + 1 ≤ lenAux_3 T g n len := by
  unfold lenAux_3
  have h : lenAux_4 T g n len ≤ lenAux_4 T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega
end Arithmetic.FixedDegree
end

/- P.M58084 -/
/- 通过整系数模型和范数界控制分母。 -/
section
namespace Arithmetic.FixedDegree
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_71 {y : ℕ} (hy : 1 ≤ y) : 3 * y + 3 + 2 ≤ (y + 2) ^ 2 := by
  nlinarith
/-- 整理多项式得幂的上界。 -/
private theorem powBoundAux_924 {y : ℕ} (hy : 1 ≤ y) (E : ℕ) :
    (3 * y + 3 + 2) ^ (6 * E) ≤ (y + 2) ^ (12 * E) := by
  calc (3 * y + 3 + 2) ^ (6 * E) ≤ ((y + 2) ^ 2) ^ (6 * E) :=
        Nat.pow_le_pow_left (addLePow_71 hy) _
    _ = (y + 2) ^ (12 * E) := by rw [← pow_mul]; congr 1; ring
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_288 {y : ℕ} (hy : 1 ≤ y) :
    (3 * y + 3 + 2) ^ (6 * 10 ^ 18) ≤ (y + 2) ^ (2 * 10 ^ 19) := by
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 10 ^ 18 = E
  exact (powBoundAux_924 hy E).trans (Nat.pow_le_pow_right (by omega) (by omega))
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_669 {T g A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) :
    arithmeticFixedDegree_7 T g ≤ (g + 2) ^ (A + 2) := by
  unfold arithmeticFixedDegree_7
  have h1 : T * (g + 1) ≤ (g + 2) ^ (A + 1) := by
    rw [pow_succ]; exact Nat.mul_le_mul hT (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ (g + 2) (A + 1)]
  generalize (g + 2) ^ (A + 1) = P at h1 h2 ⊢
  nlinarith
/-- 由多项式不等式推出和式的上界。 -/
private theorem addLePow_118 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) :
    arithmeticFixedDegree_6 T g n + 2 ≤ (g + 2) ^ (A + 7) := by
  unfold arithmeticFixedDegree_6
  have hm : n * g + g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h1 : arithmeticFixedDegree_7 T g * (n * g + g + 1) ≤ (g + 2) ^ (A + 4) := by
    rw [show A + 4 = (A + 2) + 2 by omega, pow_add]
    exact Nat.mul_le_mul (powBoundAux_669 hT hA) hm
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show A + 7 = (A + 4) + 3 by omega, pow_add]
  generalize arithmeticFixedDegree_7 T g * (n * g + g + 1) = s at h1
  generalize (g + 2) ^ (A + 4) = P at h1 h2 ⊢
  nlinarith [Nat.mul_le_mul_left g h1, Nat.zero_le (P * g ^ 3), Nat.zero_le (P * g ^ 2),
    Nat.zero_le (P * g)]
/-- 由多项式不等式推出和式的上界。 -/
private theorem addLePow_110 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) (hn : n ≤ g) :
    g + n + g + arithmeticFixedDegree_7 T g + 2 ≤ (g + 2) ^ (A + 7) := by
  have ht := powBoundAux_669 hT hA
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (g + 2) ^ (A + 2) * 2 ≤ (g + 2) ^ (A + 7) := by
    rw [show A + 7 = (A + 2) + 5 by omega, pow_add (g + 2) (A + 2) 5]
    exact Nat.mul_le_mul_left _
      ((show 2 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 5))
  nlinarith
/-- 由整数约束推出lenAux_4的上界。 -/
private theorem lenLePow_4 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) (hlen : len ≤ L) :
    lenAux_4 T g n len ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := by
  unfold lenAux_4
  have hD : 1 ≤ (g + 2) ^ (A + 7) := Nat.one_le_pow _ _ (by omega)
  calc ((g + n + g + arithmeticFixedDegree_7 T g + 2) * (arithmeticFixedDegree_6 T g n + 2) ^ len) ^ 10
        ≤ ((g + 2) ^ (A + 7) * ((g + 2) ^ (A + 7)) ^ len) ^ 10 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (addLePow_110 hT hA hn)
          (Nat.pow_le_pow_left (addLePow_118 hT hA hn) _)) _
    _ = ((g + 2) ^ (A + 7)) ^ (10 * (len + 1)) := by
        rw [← pow_succ', ← pow_mul, mul_comm]
    _ ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := Nat.pow_le_pow_right hD (by omega)
/-- 由多项式不等式推出和式的上界。 -/
private theorem lenLePow_3 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hg : 1 ≤ g) (hn : n ≤ g) (hlen : len ≤ L) :
    lenAux_3 T g n len + 2 ≤ (g + 2) ^ ((A + 7) * (30 * (L + 1) + 1)) := by
  unfold lenAux_3
  have hc := lenLePow_4 hT hA hn hlen
  have ht := powBoundAux_669 hT hA
  have h7 : (g + 2) ^ (A + 2) ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ≤ (g + 2) ^ (A + 7) := le_trans (by nlinarith) hsq
  rw [pow_mul]
  generalize (g + 2) ^ (A + 7) = D at hc h7 hsq h3 ⊢
  have hc3 : lenAux_4 T g n len ^ 3 ≤ D ^ (30 * (L + 1)) := by
    rw [show 30 * (L + 1) = 10 * (L + 1) * 3 by ring, pow_mul]
    exact Nat.pow_le_pow_left hc 3
  have hU : D ≤ D ^ (30 * (L + 1)) := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ (30 * (L + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ D (30 * (L + 1))]
  generalize D ^ (30 * (L + 1)) = U at hc3 hU ⊢
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem logBound_6 {A E X y : ℕ} (hA : A ≤ 12 * E) (hE : 2 ≤ E)
    (hX : X ≤ (y + 2) ^ (12 * E)) :
    A + (A + 7) * (30 * (y + 1) + 1) * X ≤ (y + 2) ^ (20 * E) := by
  have hS : 1 ≤ (y + 2) ^ (12 * E) := Nat.one_le_pow _ _ (by omega)
  have hpowA : 1024 * E ≤ (y + 2) ^ (E + 10) := by
    calc 1024 * E ≤ 1024 * 2 ^ E := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (E + 10) := by rw [pow_add]; ring
      _ ≤ (y + 2) ^ (E + 10) := Nat.pow_le_pow_left (by omega) _
  have hbig : (y + 2) ^ (E + 10) * (y + 2) ≤ (y + 2) ^ (8 * E) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (y + 2) ^ (20 * E) = (y + 2) ^ (8 * E) * (y + 2) ^ (12 * E) := by
    rw [← pow_add]; congr 1; ring
  have hQ : (A + 7) * (30 * (y + 1) + 1) ≤ 19 * E * (31 * (y + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hsplit]
  generalize (y + 2) ^ (12 * E) = S at hX hS ⊢
  generalize (y + 2) ^ (E + 10) = R at hpowA hbig
  generalize (y + 2) ^ (8 * E) = V at hbig ⊢
  have h1 : (A + 7) * (30 * (y + 1) + 1) * X ≤ 19 * E * (31 * (y + 2)) * S := Nat.mul_le_mul hQ hX
  have h2 : 1024 * E * (y + 2) ≤ V := le_trans (Nat.mul_le_mul_right _ hpowA) hbig
  have h3 : 1024 * E * (y + 2) * S ≤ V * S := Nat.mul_le_mul_right _ h2
  nlinarith [Nat.zero_le (E * y * S), Nat.zero_le (E * S)]
/-- 由多项式不等式推出幂的上界。 -/
private theorem lenLePow_2 {T g n len y K E : ℕ} (hT : T ≤ (2 * g + 6) ^ K)
    (hK1 : 1 ≤ K) (hK : K ≤ 6 * E) (hE : 2 ≤ E) (hn : n ≤ y) (hlen : len ≤ y) (hy : y ≤ g)
    (hy1 : 1 ≤ y) :
    T * (lenAux_3 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E)) ≤
      (g + 2) ^ ((y + 2) ^ (20 * E)) := by
  have hg : 1 ≤ g := hy1.trans hy
  have hT' : T ≤ (g + 2) ^ (2 * K) := by
    refine hT.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hk := lenLePow_3 hT' (by omega) hg (hn.trans hy) hlen
  have hX := powBoundAux_924 hy1 E
  have hexpAux := logBound_6 (A := 2 * K) (by omega) hE hX
  calc T * (lenAux_3 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E))
        ≤ (g + 2) ^ (2 * K) *
            ((g + 2) ^ ((2 * K + 7) * (30 * (y + 1) + 1))) ^ ((3 * y + 3 + 2) ^ (6 * E)) :=
        Nat.mul_le_mul hT' (Nat.pow_le_pow_left hk _)
    _ = (g + 2) ^ (2 * K + (2 * K + 7) * (30 * (y + 1) + 1) * (3 * y + 3 + 2) ^ (6 * E)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ (g + 2) ^ ((y + 2) ^ (20 * E)) := Nat.pow_le_pow_right (by omega) hexpAux
/-- 改写后证明幂的上界。 -/
theorem lenLePow {T g n len y : ℕ} (hT : T ≤ (2 * g + 6) ^ 11 ^ 18) (hn : n ≤ y)
    (hlen : len ≤ y) (hy : y ≤ g) (hy1 : 1 ≤ y) :
    T * (lenAux_3 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * 10 ^ 18)) ≤
      (g + 2) ^ ((y + 2) ^ (2 * 10 ^ 19)) := by
  have hK1 : 1 ≤ (11 : ℕ) ^ 18 := by norm_num
  have hK : (11 : ℕ) ^ 18 ≤ 6 * 10 ^ 18 := by norm_num
  have hE : 2 ≤ (10 : ℕ) ^ 18 := by norm_num
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 11 ^ 18 = K at hT hK1 hK
  generalize 10 ^ 18 = E at hK hE ⊢
  exact lenLePow_2 hT hK1 hK hE hn hlen hy hy1
end Arithmetic.FixedDegree
end

/- P.M14284 -/
/- 通过整系数模型和范数界控制分母。 -/
section
namespace Arithmetic.FixedDegree
/-- 分情形证明幂的上界。 -/
theorem powBoundAux_447 {H c k' len t₀ g : ℕ} {J : ℝ} (hJA : 0 < J) (hg : 1 ≤ g)
    (hH : H = g * (g + t₀ + 1)) (hk' : 1 ≤ k') (hw : ∀ a < len, H * (H + 2) ^ a ≤ k')
    (hc : c + 1 ≤ k') (γ' v : ℕ → ℝ)
    (hu : ∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ v (3 * a + 1) ∧ v (3 * a + 1) ≤ g * J)
    (hU : ∀ j < 3 * len, j % 3 ≠ 1 → J ≤ v j) :
    ∀ j < 3 * len, (if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) ≤ k' ∧
      0 ≤ (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) ∧
      (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) + 1 / k' ≤
        ((if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1 : ℕ) : ℝ) * (v j / J) := by
  intro j hj
  have hValueEqZero_15 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hk1Aux : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hValueEqZero_15
  have hk0Aux : 0 ≤ 1 / (k' : ℝ) := by positivity
  by_cases h1 : j % 3 = 1
  · simp only [h1, ite_true]
    have ha : j / 3 < len := by omega
    obtain ⟨hγ, hlo, hhi⟩ := hu (j / 3) ha
    have hj3Impl : 3 * (j / 3) + 1 = j := by omega
    rw [hj3Impl] at hlo hhi
    refine ⟨hw _ ha, by positivity, ?_⟩
    have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have computableAux_142 : (H : ℝ) = g * (g + t₀ + 1) := by rw [hH]; push_cast; ring
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hP : (1 : ℝ) ≤ ((H : ℝ) + 2) ^ (j / 3) := one_le_pow₀ (by linarith)
    set P : ℝ := ((H : ℝ) + 2) ^ (j / 3) with hPdef
    have hSmId5 : γ' (j / 3) + 1 / g ≤ v j / J := by rw [le_div_iff₀ hJA]; exact hlo
    have hCardLeG_3 : γ' (j / 3) + 1 / g ≤ g := le_of_mul_le_mul_right (hlo.trans hhi) hJA
    have hPlaceEq_4 : 0 ≤ 1 / (g : ℝ) := by positivity
    have carrierAux_20 : (H : ℝ) * (1 / g) = g + t₀ + 1 := by
      rw [computableAux_142]; field_simp
    have algebraMapAux_158 : 0 ≤ (H : ℝ) * P := by positivity
    have step1A : (H : ℝ) * P * (γ' (j / 3) + 1 / g) ≤ (H : ℝ) * P * (v j / J) :=
      mul_le_mul_of_nonneg_left hSmId5 algebraMapAux_158
    have step2Impl : (H : ℝ) * P * (γ' (j / 3) + 1 / g) = H * P * γ' (j / 3) + P * (g + t₀ + 1) := by
      rw [← carrierAux_20]; ring
    have hd : 0 ≤ (g : ℝ) + t₀ + 1 - γ' (j / 3) := by linarith
    have step3 : 0 ≤ (P - 1) * ((g : ℝ) + t₀ + 1 - γ' (j / 3)) := mul_nonneg (by linarith) hd
    push_cast
    rw [← hPdef]
    nlinarith
  · simp only [h1, ite_false]
    refine ⟨hc, by positivity, ?_⟩
    have hvAux : J ≤ v j := hU j hj h1
    have hSmId5 : 1 ≤ v j / J := by rw [le_div_iff₀ hJA]; linarith
    have hc0 : (0 : ℝ) ≤ c := by positivity
    push_cast
    nlinarith
end Arithmetic.FixedDegree
end

/- P.M50646 -/
/- 在正特征下逐步消去多项式变量。 -/
section
namespace Arithmetic.FixedDegree
open MvPolynomial
/-- 用归纳法证明a.totalDegree。 -/
theorem aDvdTotalDegree {σ F : Type} [Field F]
    {a b : MvPolynomial σ F} {m : ℕ}
    (hb : b ≠ 0) (h : a ∣ b ^ m) : a ∣ b ^ a.totalDegree := by
  classical
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    exact absurd (zero_dvd_iff.mp h) (pow_ne_zero _ hb)
  | h₂ x hx =>
    exact hx.dvd
  | h₃ a p ha hp ih =>
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p a) h)
    have hab : a ∣ b ^ a.totalDegree := ih (dvd_trans (dvd_mul_left a p) h)
    have hdegAux : 1 ≤ p.totalDegree := by
      by_contra hlt
      have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have hc : p.coeff 0 ≠ 0 := fun hc => hp0 (by rw [hC, hc, C_0])
      exact hp.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)
    rw [totalDegree_mul_of_isDomain hp0 ha]
    calc p * a ∣ b * b ^ a.totalDegree := mul_dvd_mul hpb hab
      _ = b ^ (a.totalDegree + 1) := (pow_succ' b _).symm
      _ ∣ b ^ (p.totalDegree + a.totalDegree) := pow_dvd_pow b (by omega)
end Arithmetic.FixedDegree
end

/- P.M11896 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 定义towerA的取值规则。 -/
def towerA : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ towerA m n
end Arithmetic.E.PosMatSubD
end

/- P.M08933 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 要求Primrec₂。 -/
def PrimrecCond : Prop := Primrec₂ fun a b : ℕ => a ^ b
/-- 要求Computable等条件同时成立。 -/
def PrimcodableComputableCond : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)
end Arithmetic.E.PosMatSubD
end

/- P.M66628 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取infiniteNorm为⨆ i : Fin n, w (x i)。 -/
def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)
/-- 取finiteNorm为⨆ i : Fin n, v (x i)。 -/
def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)
/-- 以乘积定义relativeLogHeight。 -/
def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
/-- 取对数定义affHt。 -/
def affHt (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)
/-- 由affHt构造formHeight。 -/
def formHeight (l : Fin n → K) : ℝ := affHt (Fin.cons 1 l : Fin (n + 1) → K)
/-- 用上确界定义listHeight。 -/
def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)
/-- 以乘积定义idealAbsNorm。 -/
def idealAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 取对数定义prodMemF。 -/
def prodMemF {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)
end Arithmetic.Roth.Subspace
end
end
end

/- P.M05209 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
/-- 要求affHt恒等式。 -/
def NumFieldAffineHeightCond_4 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affHt (fun i => ι (x i)) = affHt x
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height
/-- 改写后证明InfinitePlace.mk。 -/
theorem infinitePlaceEq_4 {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]
/-- 改写后证明relativeLogHeight为零。 -/
theorem valueEqZero_355 {K : Type} [Field K] [NumberField K] (n : ℕ) : relativeLogHeight (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNorm]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeight, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]
/-- 改写后证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEqHeight_2 {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
section Extension
variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
open scoped Classical in
/-- 用外延性验证基数恒等式。 -/
theorem univEqFinrank_2 (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : M →+* ℂ => φ.comp (algebraMap F M) = ψ).card =
      Module.finrank F M := by
  classical
  let _ : Algebra F ℂ := ψ.toAlgebra
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  rw [← AlgHom.natCard_of_splits F M ℂ (fun _ => IsAlgClosed.splits _), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun φ =>
        { toRingHom := φ.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp φ.2).2 r }
      invFun := fun f => ⟨(f : M →+* ℂ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }
/-- 改写后证明乘积恒等式。 -/
theorem infinitePlaceEq_7 {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNorm v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [infinitePlaceEq_4, infinitePlaceEq_4, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNorm (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNorm, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNorm (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert univEqFinrank_2 (M := M) ψ
/-- 逐点验证乘积恒等式。 -/
theorem finitePlaceEq {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace M, ⨆ i, w (algebraMap F M (y i : F)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F)) ^ Module.finrank F M := by
  have hz : (fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.algebraMap.injective F M (by simpa using congr_fun h i)
  have hF := absNorm_mul_finprod_finitePlace_eq_one hy
  have hM := absNorm_mul_finprod_finitePlace_eq_one hz
  have hspanA : Ideal.span (Set.range fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hspanA, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M] at hM
  push_cast at hM
  have overAux_24 := eq_inv_of_mul_eq_one_right hF
  have hPowBound_76 := eq_inv_of_mul_eq_one_right hM
  rw [← inv_pow, ← overAux_24] at hPowBound_76
  exact hPowBound_76
/-- 分情形证明mulHeight恒等式。 -/
theorem heightEq {n : ℕ} (x : Fin n → F) :
    mulHeight (fun i => algebraMap F M (x i)) = mulHeight x ^ Module.finrank F M := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, mulHeight_zero, mulHeight_zero, one_pow]
  have halg : ∀ a : F, IsAlgebraic ℤ a := fun a =>
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ a)
  set N : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (halg (x i)).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ (N • x i) := fun i =>
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let y : Fin n → 𝓞 F := fun i => ⟨N • x i, hint i⟩
  have hy : ∀ i, (y i : F) = (N : F) * x i := fun i => by
    simp [y, nsmul_eq_mul]
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNM : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hyx : (fun i => (y i : F)) = (N : F) • x := funext fun i => by simp [hy i]
  have hMulVecEqZero : (fun i => algebraMap F M (y i : F)) = (N : M) • fun i => algebraMap F M (x i) :=
    funext fun i => by simp [hy i]
  have hy0 : (fun i => (y i : F)) ≠ 0 := by
    rw [hyx]
    exact smul_ne_zero hNF hx
  have toExt19 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [hMulVecEqZero]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have hyO : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← hMulVecEqZero,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq toExt19, mul_pow,
    ← finitePlaceEq y hyO]
  congr 1
  exact infinitePlaceEq_7 (fun i => (y i : F))
/-- 分情形证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEq {n : ℕ} (x : Fin n → F) :
    relativeLogHeight (fun i => algebraMap F M (x i)) = relativeLogHeight x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, valueEqZero_355, valueEqZero_355, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relativeLogHeightEqHeight_2 hx, relativeLogHeightEqHeight_2 hx', heightEq]
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEq_7 {n : ℕ} (x : Fin n → F) :
    affHt (fun i => algebraMap F M (x i)) = affHt x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affHt, affHt, relativeLogHeightEq, Real.log_pow, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'
end Extension
/-- 由Algebra推出该结论。 -/
theorem toAlgebraAux : NumFieldAffineHeightCond_4 := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affineHeightEq_7 (M := M) x
end Arithmetic.Roth.Subspace
end
end
end
