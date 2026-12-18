import Conjectures.Goldbach.AlreadFourTerm.Abc.SignedDecomposition
import Conjectures.Goldbach.AlreadFourTerm.Abc.RankSums
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M08194 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
def ArithCond_266 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), T.ArBd → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → ArithPrimeCond T s m (F m) J
def ArithCondArith : Prop := ∀ F : ℕ → ℕ, ArithCond_266 F → Arithmetic.E.ConstantMCond F
def ArithOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x
def ArithRulesCond_3 : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1 + (r.pl.map fun f => saMvP2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k
def ArithOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) ∧
  (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a)
def ArithOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ x : sm6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) → (up T s false x).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a)
def ArithOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SrLam T.k →
  (up T s true (.atom (.t z U θ))).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a)
def ArithLatticeCond_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (b : Bool)
  (x : sm6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val
def ArithLatticeCond : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (β : G.InrD T.dep),
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩
def ArithLatticeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (r : Arithmetic.SmRules T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val
def ArithRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε) (v : Option T.V) (x : sm6 (RelativeAt T)), x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x ≤ w →
  -((3 * (saMvP2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def ArithRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : sm6 (RelativeAt T)),
  x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → x'.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x + saMvP2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def ArithCond_169 : Prop := ArithRelativeInequalityAt → ArithRelativeInequalityAt_2
def ArithOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def ArithOrderReductionHypotheses_8 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_5 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_11
def ArithOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def ArithOrderReductionHypotheses_9 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_11 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses_10
def ArithOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def ArithCond_189 : Prop := ArithOrderReductionHypotheses_10 → ArithRelativeInequalityAt → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithLatticeCond_3 → ArithLatticeCond → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses
def ArithPrimeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (ζ : Ultralimits.BotCases W T.n) (σ : ℝ) (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  G.sub4 s ζ E σ y' x =
    ((up T s b x).map (G.DepTight.map fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.prodGt2 ζ E σ)
def ArithZModCond : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.ArBd → Arithmetic.E.AdmRules T Q J q y e →
  (∀ v, Arithmetic.E.ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def ArithOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35 * m ^ 3) ∧ ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ unifEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ unifEqRoot T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ unifEqRoot T s
def ArithCond_146 : Prop := ArithOrderReductionHypotheses_7 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_2
def LatticeRelCond : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RLat L₁] [Lattice L₂] [RLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RLat.val a - RLat.val a'| ≤ α → |RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')| ≤ β →
  |RLat.rel a b - RLat.rel a' b'| ≤ α + β
def ArithOrderReductionHypotheses_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : Ultralimits.BotCases W T.n) (σ : ℝ)
    (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.DepAll2 T (unifEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |RLat.rel (L.ev T true r.S) (L.ev T false f.P) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def SumCond_4 : Prop := ArithPrimeCond_2 → ArithOrderReductionHypotheses_2 → LatticeRelCond → ArithOrderReductionHypotheses_3
def SumCond_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def ArithCond_174 : Prop := ∀ (k m : ℕ) (C γ spanList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)
end Arithmetic.E.AtomRulesTh
end
end
/- P.M88900 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open scoped NNReal
namespace ForallMemMapMemToListTheory
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
theorem singleDep (β β' : G.InrD T.dep) : (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA
  · simp
  · simp [hNeA]
theorem rangeE (h : T.ArBd) (l : T.ι) : ∃ β : G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩
theorem cardBound_46 (h : T.ArBd) : Fintype.card (G.InrD T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.InrD T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)
theorem depLePow (h : T.ArBd) (U : Finset T.ι) : G.sgEval T.dep U ≤ T.k ^ 2 := by
  unfold G.sgEval
  exact (Finset.card_le_univ _).trans (cardBound_46 h)
theorem logBd2 (h : OrderHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this
theorem cardLePow6 (h : OrderHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]
theorem powBoundAux_1506 (h : OrderHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith
theorem addLePow_205 (h : OrderHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valPos7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valPos7
  rw [abs_le]; constructor <;> linarith
theorem mulLePow_121 (h : OrderHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
theorem depLogBound (h : OrderHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hnb : (G.sgEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.sgEval T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.sgEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Aux.le (sq_nonneg _)
  have toIntegerAux : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.sgEval T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Aux.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
theorem relativeInequalityAtIntegral (h : OrderHypotheses T s m) (β : G.InrD T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.intE (V := Pt T) T.dep β α) ∧ RelativeAt.DistH T (G.UFRep.intE (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132
theorem relativeInequalityAtSingle (h : OrderHypotheses T s m) (β : G.InrD T.dep) :
    RelativeAt.SrLam T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) ∧ RelativeAt.DistH T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow6 h
    have := logBd2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity
theorem relativeInequalityAt_28 (h : OrderHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hSc4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.evRange (V := Pt T) T.dep s ω γ) ∧ RelativeAt.DistH T (G.UFRep.evRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hSc4
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.InrD.submatId β)
  rw [hβ]
  exact hl
theorem relativeInequalityAt_27 (h : OrderHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    RelativeAt.SrLam T m (G.UFRep.opTgt (V := Pt T) T.dep s y U θ) := by
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.InrD.submatId β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.InrD.submatId β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132
theorem depAux_64 (h : OrderHypotheses T s m) :
    (G.UFRep.M (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  have hDepEq_5 : ∀ β, (G.UFRep.dep7 (V := Pt T) T.dep s β).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundAux_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeE h.wf l
  have hNeA : (Finset.univ : Finset (G.InrD T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UFRep.M
  split
  · rename_i he
    exact absurd he hNeA
  · exact (sm6.smIffAll ..).2 ⟨hDepEq_5 _, List.forall_mem_map.2 fun β _ => hDepEq_5 β⟩
theorem depAux_57 (h : OrderHypotheses T s m) :
    (G.UFRep.psIdl (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depAux_64 h, (sm6.forAllD ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBd2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩
end ForallMemMapMemToListTheory
open ForallMemMapMemToListTheory
theorem depAux_43 : ArithOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depAux_64 h, depAux_57 h⟩
theorem relativeInequalityAtDistCond : ArithOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecEq : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hDecEq.1.1 hDecEq.1.2.1 hDecEq.1.2.2 (fun _ => hDecEq.2), rfl⟩⟩,
      sm6.ForAllA.mono hfix (depAux_57 h)⟩
  | c ω γ =>
    have hDecEq : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), hfix _ (relativeInequalityAt_28 h hDecEq.1 hDecEq.2.1
      (mulLePow_121 h hDecEq.2.2.1 (hDecEq.2.2.2.trans hk)))⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
theorem hokRelativeInequalityAt : ArithOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h),
    ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
end Arithmetic.E.AtomRulesTh
end
end
/- P.M42227 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
theorem accCardLeMul {α β : Type} (g : α → sm6 β) (c : ℕ) (hg : ∀ a, saMvP2 (g a) ≤ c) (x : sm6 α) :
    saMvP2 (x.accCard g) ≤ c * saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
theorem submodEqSum_5 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm118]
  | a :: l => by
    have ih := submodEqSum_5 x₀ l
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
theorem submodEq_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submodEq_124 f l, saMvP2]
    omega
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UFRep) {V : Type} [Zero V]
theorem depLeMax : saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) ≤ 2 * max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submodEqSum_5, List.map_map]
    have hfunAux : (saMvP2 ∘ G.UFRep.dep7 dep s (V := V) : G.InrD dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunAux, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : saMvP2 (G.UFRep.dep7 dep s β : sm6 (G.DepTight dep V)) = 2 := rfl
    rw [h2]
    omega
theorem depEq_56 : saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + Fintype.card (G.InrD dep) := by
  have h := sumEq_49 (sm6.atom (G.UFRep.evRange dep s 1 1 : G.DepTight dep V))
    ((Finset.univ : Finset (G.InrD dep)).toList.map fun β => sm6.atom (G.UFRep.intE dep β (s.A + s.ε * s.N)))
  rw [submodEq_124, Finset.length_toList, Finset.card_univ] at h
  show saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega
theorem depEq_70 (a : Arithmetic.IhCases ι V) : saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) := by
  cases a <;> rfl
theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5 * max (Fintype.card (G.InrD dep)) 1 + 2 := by
  rw [depEq_70, depEq_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.InrD dep) ≤ max (Fintype.card (G.InrD dep)) 1 := le_max_left _ _
  omega
theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.InrD dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.InrD dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc
end UFRep
theorem cardDep : ArithOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.InrD T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Aux : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V,
      saMvP2 (G.UFRep.S (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.InrD T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Aux
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x
theorem ruleUnfold : ArithRulesCond_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK
  rw [sm6.forAllD] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SmRules.K
    rw [sumEq_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩
end Arithmetic.E.AtomRulesTh
end
end
/- P.M08147 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith
private theorem sumEq_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
theorem leRflValuePos : ArithCond_189 := by
  intro hPl hTSubsetIcc hVal2 hZAux hWs hUp hML ruleAux_3 hW1Impl ruleAux_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Impl T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataEq_4 : (up T s true r.S).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    hZAux T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataEq : (up T s false (r.K T.o)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    hVal2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : saMvP2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SmRules.S, saMvP2] using hWs T s m hH true r.S
  have hPowEqBy_9 : saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : saMvP2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * saMvP2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have htLeRk : saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (ruleAux_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataEq_4.mono fun _ h => h.1) (hForAllDataEq.mono fun _ h => h.1) (hForAllDataEq_4.mono fun _ h => h.2)
      (hForAllDataEq.mono fun _ h => h.2) htLeRk
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (saMvP2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataEq_4 (by omega)
  have hTK : -((3 * (saMvP2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTSubsetIcc T s m dp w ε L none _ hForAllDataEq (by omega)
  have hAddEq_67 : (saMvP2 (up T s true r.S) : ℝ) + saMvP2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddEq_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumEq_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumEq_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith
end Arithmetic.E.AtomRulesTh
end
end
/- P.M12165 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
theorem orderReductionHypothesesLeTrans (hR : ArithOrderReductionHypotheses) (hCardLeR : ArithOrderReductionHypotheses_3) (hZImpl : ArithZModCond) (hW1Impl : ArithRulesCond) (hD : ArithRulesCond_2)
    (hJpImpl : PrimeCond_15) (h5 : SumCond) (sumCond_5 : SumCond_3) (hE : ArithCond_174) : ArithCondArith := by
  intro F hF T s m hT hτ injRingHom hA hε hN hmN J hJA M hM hMJ
  have hH : OrderHypotheses T s m := ⟨hT, hτ, injRingHom, hA, hε, hN, hmN⟩
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJA
  obtain ⟨q, hq, hMBd, hq2Aux, hqyImpl⟩ := hF T s m hT hτ injRingHom hA hε hN hmN J hJA M hM hMJ
  have hIdealEqBy : 0 < J := hJpImpl q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := hZImpl T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := hD T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := hW1Impl T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Aux, hC⟩ := h5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Aux hrule
  have he := hE T.k m _ r.γ s.N hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)
theorem arithmeticAux_231 (h1a : ArithOrderReductionHypotheses_7) (h1b : ArithRulesCond_3) (h2aImpl : ArithOrderReductionHypotheses_5) (h2b : ArithOrderReductionHypotheses_4) (h2Aux_4 : ArithOrderReductionHypotheses_6) (h2Aux_3 : ArithLatticeCond_3)
    (h2Aux_5 : ArithLatticeCond) (h2f : ArithLatticeCond_2) (h3a : ArithRelativeInequalityAt) (h3bImpl : ArithCond_169) (lamAux_86 : ArithOrderReductionHypotheses_8) (lamAux_87 : ArithOrderReductionHypotheses_9) (lamAux_97 : ArithCond_189) (lamAux_94 : ArithPrimeCond_2)
    (lamAux_96 : ArithZModCond) (lamAux_100 : ArithCond_146) (mvPowerSeries_50 : LatticeRelCond) (mvPowerSeries_48 : SumCond_4) (sumCond_6 : SumCond_3) (arithmeticCond_178 : ArithCond_174)
    (hW1Impl : ArithRulesCond) (hD : ArithRulesCond_2) (hJpImpl : PrimeCond_15) (h5 : SumCond) : ArithCondArith :=
  have hIntegrableOnEqBy := h3bImpl h3a
  have hOneEq_19 := lamAux_86 hIntegrableOnEqBy h2aImpl h2Aux_4 h2b h1a h1b hW1Impl
  have hPl := lamAux_87 hIntegrableOnEqBy hOneEq_19 h2b h2Aux_4 h1a h1b hW1Impl h2f
  have isOpenAux_31 := lamAux_100 h1a h2b h2Aux_4 h1b hW1Impl
  orderReductionHypothesesLeTrans (lamAux_97 hPl h3a h2b h2Aux_4 h1a h2Aux_3 h2Aux_5 h1b hW1Impl h2f) (mvPowerSeries_48 lamAux_94 isOpenAux_31 mvPowerSeries_50) lamAux_96 hW1Impl hD hJpImpl h5 sumCond_6 arithmeticCond_178
end Arithmetic.E.AtomRulesTh
end
end
/- P.M85996 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
section DyadSample
variable {α β : Type}
theorem arithmeticEq_9 (g : α → β) (x y : sm6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl
theorem arithmeticEq_6 (g : α → β) (x y : sm6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl
theorem submodEq_99 (g : α → β) (a : α) : (sm6.atom a).map g = sm6.atom (g a) := rfl
theorem submodEq_71 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih
theorem submodEq_66 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih
theorem accCardEq_4 {γ : Type} (g : α → sm6 β) (h : β → γ) (x : sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  sm6.accCardE _ _ _
end DyadSample
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UFRep) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf
theorem depEq_52 (a : G.DepTight dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]
theorem depAux_65 : (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDepEq_5 : ∀ b, (G.UFRep.dep7 dep s b : sm6 (G.DepTight dep V)).map (G.DepTight.map f) = G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depEq_52 f hf _ rfl))
      (congrArg sm6.atom (depEq_52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ : Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depEq_52 f hf _ rfl)
  | cons b l =>
    rw [submodEq_71, hDepEq_5, List.map_map, show (sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s) = G.UFRep.dep7 dep s from
      funext hDepEq_5]
theorem depAux_73 : (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arithmeticEq_9, depAux_65 s f hf, submodEq_66, List.map_map, submodEq_99, depEq_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg sm6.atom (depEq_52 f hf _ rfl)
theorem depEq_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99, depEq_52 f hf _ rfl]
    rfl
end UFRep
theorem zModUnfold : ArithPrimeCond_2 := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.sub4 up
  rw [accCardEq_4]
  refine congrArg (sm6.eval _) (congrArg (fun F => sm6.accCard F x) (funext fun a => ?_))
  exact (depEq_43 s (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : Pt T)) a).symm
theorem zModEqZero_2 : ArithZModCond := by
  intro T Q J q y e p y' hOverEqAr hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o hOverEqAr.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]
end Arithmetic.E.AtomRulesTh
end
end
/- P.M81095 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
theorem relAbsSub : LatticeRelCond := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : RLat.rel a b - RLat.rel a' b' =
      (RLat.val a - RLat.val a') - (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')) := by
    simp only [RLat.rel]; ring
  rw [e]
  have h := abs_sub (RLat.val a - RLat.val a') (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b'))
  linarith
theorem sumBound_155 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have hSum := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith
theorem sumCond_3 : SumCond_3 := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hmainA
  have hs := sumBound_155 pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ :=
          mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' =
      ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hmainA, hD]
theorem leTransPushNeg : ArithCond_174 := by
  intro k m C γ spanList hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hExpBd11 : (k : ℝ) ≤ m := by exact_mod_cast injRingHom
  have hM : (1 : ℝ) ≤ m := le_trans hK hExpBd11
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hkkImpl : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList =
      490 / (1200 * (m : ℝ) ^ 2 * spanList) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * spanList) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith
end Arithmetic.E.AtomRulesTh
end
/- P.M81235 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
private theorem RelativeAr.valueNonpos_33 (L : RelativeAr T s m dp w ε) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixA r f S S' ≤ 0 := by
  have h0 : RLat.rel S S' = 0 := by simp [RLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBd2 r hr f hf S S'
theorem eqZeroOrPosAbsurd_2 : ArithOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argument2 atomAux_2 atomAux_3 ihxAux_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneEq_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : sm6 (RelativeAt T) := G.UFRep.M T.dep s (V := Pt T)
  set O : sm6 (RelativeAt T) := G.UFRep.psIdl T.dep s (V := Pt T)
  set Y : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxAux_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    argument2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomAux_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : saMvP2 (M ⊓ Y) + saMvP2 O ≤ w := by
    have h : saMvP2 (M ⊓ Y) + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : saMvP2 M + saMvP2 Y' ≤ w := by
    have h : saMvP2 M + saMvP2 Y' + saMvP2 O ≤ 7 * m ^ 2 * 1 :=
      atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixA r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valLeAdd2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submodMemSupRightMem := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [sm6.eval20, sm6.eval23] at cardBound_14 cardBound_43 split meet
  have hLeTransEq_51 : ε ≤ w * ε := by nlinarith
  show L.ixA r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith
end Arithmetic.E.AtomRulesTh
end
end
/- P.M43995 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]
theorem unfoldAtom : ArithOrderReductionHypotheses_9 := by
  unfold ArithOrderReductionHypotheses_9 ArithOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneEq_19 ep3 _ atomAux_2 hRS hW ruleAux_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubmod_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixEq_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflEq_9 : saMvP2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := ep3 T s m hH f.P hMatrixEq_10
  have hAtomEq := ep3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk : saMvP2 (up T s false f.P) + saMvP2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomAux_2 T s m hH false f.P
    have h2 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * saMvP2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflEq_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * saMvP2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hValueEq_4 : P ⊓ O ≤ K := (ruleAux_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueEq_4, mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubmod_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubmod_2
  have e7A := hOneEq_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomEq htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P + L.ixA r f S O + L.io P O at e3A
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixA r f S K ≤ c * (RLat.rel S P + RLat.rel S aevalMemSubmod_2) + 10 * w * ε
  rw [mul_add]
  linarith
end Arithmetic.E.AtomRulesTh
end
end
/- P.M46796 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)
theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
theorem rulesForAllData : ArithCond_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxEqEq : ∀ r ∈ T.rules, (up T s true r.S).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataEq_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataEq_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux : ∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxEqEq r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupAux : ∀ (b : Bool) x, saMvP2 (up T s b x) ≤ c * saMvP2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c * (3 * saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1 : saMvP2 (up T s true r.S) ≤ c := by simpa [SmRules.S, saMvP2] using hupAux true r.S
    have hK := hupAux false (r.K T.o)
    have hplAux : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c * (saMvP2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2 : saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (up T s true r.S) + saMvP2 (up T s false f.P) +
        (saMvP2 (up T s true r.S) + saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have htLeRk := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => saMvP2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (saMvP2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * saMvP2 (r.K T.o) = c + c * (r.pl.map fun f => saMvP2 f.P + 1).sum := by rw [htLeRk]; ring
    have e0 : saMvP2 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52 : ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ saMvP2 (fun r => c * (3 * saMvP2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * saMvP2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((unifEqRoot T s).map saMvP2).sum ≤ c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ unifEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
end Arithmetic.E.AtomRulesTh.WinWt
end
/- P.M75054 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
theorem atomSup : ArithRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.inf x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (sm6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.sup x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (sm6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith
theorem hxSubmod : ArithCond_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : sm6 (RelativeAt T), y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → y.ForAllA (RelativeAt.SrLam T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (sm6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (sm6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((saMvP2 x : ℝ) + (saMvP2 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith
end Arithmetic.E.AtomRulesTh.WinWt
end
/- P.M46294 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
theorem relMulLeMulOfNonnegRight (hVolumeBound : ArithPrimeCond_2) (isOpenAux_31 : ArithOrderReductionHypotheses_2) (injectiveAlgebraMap_27 : LatticeRelCond) {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RelativeAr T s m dp w ε) (hH : OrderHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} (ζ : Ultralimits.BotCases W T.n)
    (σ : ℝ) (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hRed : L.DepAll2 T (unifEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : sm6 (Arithmetic.IhCases T.ι T.V)) (h₁ : up T s b u ∈ unifEqRoot T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ unifEqRoot T s) :
    |RLat.rel (L.ev T b u) (L.ev T b' u') - RLat.rel (G.sub4 s ζ E σ y' u) (G.sub4 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have frobFp := (isOpenAux_31 T s m hH).1
  have htLeRk : ∀ x ∈ unifEqRoot T s, (saMvP2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (frobFp x hx).2 hw) hε
  have e₁ := le_trans (hRed _ h₁) (htLeRk _ h₁)
  have e₂ := le_trans (hRed _ h₂) (htLeRk _ h₂)
  rw [hVolumeBound T s p W ζ σ E y' hy b u, hVolumeBound T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (injectiveAlgebraMap_27 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
theorem sumCond_4 : SumCond_4 := by
  intro hVolumeBound isOpenAux_31 injectiveAlgebraMap_27 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy hRed r hr
  have hmem := (isOpenAux_31 T s m hH).2.2 r hr
  have key := relMulLeMulOfNonnegRight hVolumeBound isOpenAux_31 injectiveAlgebraMap_27 L hH hε hw ζ σ E y' hy hRed
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩
end Arithmetic.E.AtomRulesTh.WinWt
end
end
/- P.M92978 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
theorem depAux_119 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) :
    (G.UFRep.psIdl T.dep s (V := Pt T)).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  rw [G.UFRep.psIdl, sm6.eval20]
  exact inf_le_left
theorem depBound_26 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20]
    exact sup_le inf_le_left (depAux_119 T s val)
theorem submodEvalEq : ArithLatticeCond_3 := by
  intro T s 𝔏 _ val b x
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
theorem depAux_97 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (β : G.InrD T.dep) :
    (G.UFRep.dep7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
  exact inf_le_right
theorem univDep : ArithLatticeCond := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.InrD T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UFRep.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (sm6.smIffEval2 val).1
      (le_refl ((sm6.sm118 (G.UFRep.dep7 T.dep s β₀ (V := Pt T)) (l.map (G.UFRep.dep7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depAux_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depAux_97 T s val _)
end Arithmetic.E.AtomRulesTh.WinWt
end
end
/- P.M63969 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
theorem evalLeSubmod (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (b : Bool) (x₀ : sm6 (Arithmetic.IhCases T.ι T.V)) (l : List (sm6 (Arithmetic.IhCases T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val := by
  simp only [up, sm6.evalId8]
  exact (sm6.smIffEval _).1 (le_refl _)
theorem atomMemMap : ArithLatticeCond_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubmod T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
end Arithmetic.E.AtomRulesTh.WinWt
end
end
/- P.M93410 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
theorem arithmeticAux_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SrLam k → a.SrLam k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))
theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)
theorem oneBound_440 {α : Type} : ∀ (x : sm6 α), 1 ≤ saMvP2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
theorem submodBound_117 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), ∀ x ∈ l, saMvP2 x ≤ saMvP2 (sm6.sm45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show saMvP2 x ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submodBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)
theorem submodBound_96 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), l.length ≤ saMvP2 (sm6.sm45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    have h1 := submodBound_96 x₀ l
    have h2 := oneBound_440 y
    omega
theorem ruleForAllData : ArithRulesCond := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataEq : (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam T.k) := sm6.ForAllA.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmodAtom : (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllA (Arithmetic.IhCases.SrLam T.k) := hForAllDataEq
  have hKs := (sm6.forAllD _ _ _).1 hSubmodAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have htLeRk : saMvP2 (r.K T.o) ≤ T.k :=
    (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : saMvP2 (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := htLeRk
  refine ⟨sm6.ForAllA.mono (arithmeticAux_350 hk) hS, sm6.ForAllA.mono (arithmeticAux_350 hk) hForAllDataEq, htLeRk, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submodBound_96 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllA (Arithmetic.IhCases.SrLam T.k) ∧
        (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], sm6.ForAllA.mono (arithmeticAux_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submodBound_117 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : saMvP2 f.P ≤ saMvP2 (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (saMvP2 f.P) (saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))
end Arithmetic.E.AtomRulesTh.WinWt
end
/- P.M35861 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
theorem arithmeticAux_243 (h1 : ArithRulesCond) (h2 : ArithRulesCond_2) (h3 : PrimeCond_15) (h4 : SumCond_2) (h5 : SumCond)
    (h6Aux : ArithCond_181) (h7 : ArithCond_141) (h8Aux : ArithCond_182) : Arithmetic.E.ConstantMCondConstantMCond := by
  intro RelAevalAllRelData FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := h7 T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJA M hM hMJ
  have hJ1 : ((FP (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJA
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicAux_38 : Arithmetic.intHt M ≤ ((2 * T.k * RelAevalAllRelData (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hMBd, hq2Aux, hy⟩ := hP T s (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) hT hτ injRingHom isCoprimeAlgebraMap_2 hPolyEq_3 hsN hmN J hJ1 M hM monicAux_38
  have hIdealEqBy : 0 < J := h3 q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hDifferentiableOnEqPullIff⟩ :=
    h8Aux T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPoly, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := h2 T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := h5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := h6Aux T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (RelAevalAllRelData (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapA p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * RelAevalAllRelData (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.E.AtomRulesTh
end
/- P.M24715 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
theorem eqZeroOrPos : ArithCond_181 := by
  intro k F m C γ l₀ hk hm depAux_134 hC0Aux hC hValueNonneg_24 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKpAux : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt hKpAux
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at depAux_134
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have subgroupAux_124 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg hKpAux.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith
theorem eqZeroOrPosLeSelfPow : ArithCond_141 := by
  intro k F m A spanList hk hm hA hs hFs
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * spanList by linarith)]
theorem eqZeroOrPos_2 : ArithCond_182 := by
  intro k F m p spanList σ hk hm hFs hs hσ hp
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hKLeF : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have hSBound_9 : spanList * (2 * k * F) ≤ spanList * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have hk1Aux : (k:ℝ) ≤ spanList * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : spanList * σ ≤ σ := by nlinarith
  refine ⟨hk1Aux, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith
end Arithmetic.E.AtomRulesTh
end
/- P.M54510 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
theorem sumBound_247 {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) →
    (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith
theorem sumCond_2 : SumCond_2 := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := sumBound_247 c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hDerivativeEq_3
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with differentiableOnBall_3
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmainA : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmainA hl
end Arithmetic.E.AtomRulesTh.WinWt
end
/- P.M85664 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
theorem arithmeticNonneg_5 (x : ℤ) : 0 ≤ Arithmetic.intHt x := by
  unfold Arithmetic.intHt
  exact Real.log_nonneg (le_max_left _ _)
theorem tauArithNonneg : ArithRulesCond_2 := by
  intro T Q J q y e hOverEqAr hJA hV r hr f hf
  have h := (hV.mvPIffVal r hr).1 f hf
  have ht := (hOverEqAr.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := arithmeticNonneg_5 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 hJA.le, ?_⟩
  rw [div_le_one hJA]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ hJA.le
    linarith
  linarith [h.2.2]
theorem primeCond : PrimeCond_15 := by
  intro q J hq hJA hle
  by_contra hNeA
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeA) hJA
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith
theorem sumCond : SumCond := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]
end Arithmetic.E.AtomRulesTh
end
/- P.M79067 -/
section
namespace Arithmetic.E.AtomRulesTh
theorem arithmeticAux_191 : Arithmetic.E.ConstantMCondConstantMCond :=
  arithmeticAux_243 WinWt.ruleForAllData tauArithNonneg primeCond WinWt.sumCond_2 sumCond eqZeroOrPos eqZeroOrPosLeSelfPow eqZeroOrPos_2
theorem cardDepRuleUnfold : ArithCondArith :=
  arithmeticAux_231 cardDep ruleUnfold depAux_43 relativeInequalityAtDistCond hokRelativeInequalityAt WinWt.submodEvalEq WinWt.univDep WinWt.atomMemMap
    WinWt.atomSup WinWt.hxSubmod eqZeroOrPosAbsurd_2 unfoldAtom leRflValuePos zModUnfold zModEqZero_2 WinWt.rulesForAllData relAbsSub
    WinWt.sumCond_4 sumCond_3 leTransPushNeg WinWt.ruleForAllData tauArithNonneg primeCond sumCond
end Arithmetic.E.AtomRulesTh
end
/- P.M93477 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
def IndepH.leAddRightGood {R : UFTopUnif} (S : IndepH R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.FilterExp2 (coeffEqSupp c)) :
    DistGtValSubringFilterDepth R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toLimitGeometry := S.valLePow3
    distGt := S.distGt hn
    good := S.algebE hn
    hMvPolyLeBound := S.ssAux
    S := S.SSImpl
    distBd116 := S.subLeDist_26
    tendstoGtMvPoly := S.tendstoGtMvPoly
    infLog := S.infLog a c
    valuationSubringEq_4 := S.valuationSubringEq_4
    valueEqZero_252 := S.valueEqZero_252
    valuationSubringEq_3 := S.valuationSubringEq_3 hac hc
    subLeValSubring := S.subLeValSubring
    UnifBd := S.mvPolyLeValSubring h hc
    κ₁ := S.κ₁
    filterLeLog := S.filterLeLog hn }
end APF.Ultralimits
end
end
/- P.M03156 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
theorem Arithmetic.AbsCast.mulLePow_17 (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [Arithmetic.AbsCast.cBd C₁ (Arithmetic.AbsCast.xLeSr2 C₁),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem Arithmetic.AbsCast.powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 5 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
theorem Arithmetic.AbsCast.addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.erA (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_5,
    Arithmetic.AbsCast.evalEqDep ((928 * √n) ^ 2) (Arithmetic.AbsCast.powLeSubring n),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.erA (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.erA (κ + 5) ≤ 2 * s.t ^ κ * s.erA (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.erA];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.erA (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (oneA s κ k r + s.erA (κ + 6)) = k * s.erA (κ + 5) + k * s.erA (κ + 6) +
        r * (k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem Arithmetic.AbsCast.rLeAdd (a : ℕ) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA a := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_5,
    Arithmetic.AbsCast.evalEqDep 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 26 0 (a + 2) (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.erA (a + 3) := by rw [Sc.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.erA 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.erA b ≤ s.t⁻¹ * s.erA (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.erA (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA (a + 3) + 5 * s.t * (s.t⁻¹ * s.erA (a + 3) +
          2 * 1 * s.t⁻¹ * s.erA (a + 3) + s.t⁻¹ * s.erA (a + 3)) + 5 * s.t * s.erA (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.erA (a + 3) := by field_simp; ring
      _ ≤ s.erA a := memComplSingletonIff_7.trans (anti (by omega))
theorem Arithmetic.AbsCast.rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] (hAddLeAr : c + c' + 6 ≤ Arithmetic.AbsCast.srA.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.lamNonneg,
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.evalE9 (n * ((n + 4) * C₀ + 22)) 1 (Arithmetic.AbsCast.addLeSr3 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalE9 6 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd (4 * n * C₁) 1 (Arithmetic.AbsCast.mulLeSubring_4 n C₁) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (c + c' + 1 + 2 + 1 + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cBd 4 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  clear hAddLeAr
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end
end
end
/- P.M75531 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.InlH.WinWt.HtTransferA
open Arithmetic.E Arithmetic.E.InlH APF APF.Ultralimits RMA
theorem transfer : HtTransferA := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, algMap8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.scalarIm P y y' with hB
  have hsum := APF.Ultralimits.BddDeg.scalarLePow d S.hA S.one_le xEqZero closeA ly hHy_3 B
  have hD0 := d.valNonneg4 (xEqZero.box closeA)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarIm P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := APF.Ultralimits.PrimesCard2.logBd26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHt8 => ?_⟩
  · unfold Frobenius.lamBinEntropy_2
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.scalarIm P y y' ≤ S.η := not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := suppMonomialIff.2 ly
    have hMsE := suppMonomialIff.2 hHy_3
    obtain ⟨h1, h2⟩ := d.distLeIm one_pos xEqZero closeA my hMsE P
    have c0 := AGG.scalarNonneg P y y'
    have hR0Aux : (0 : ℝ) ≤ S.ratFuncSubmodule := Nat.cast_nonneg _
    have hSumEqDivLeIff : 0 ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
    have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have key : 8 * (S.ratFuncSubmodule : ℝ) * A.scalarIm P y y' ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [RMA.cPair, AGG.res3] at h2'
    have d0 := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')))
          = √(dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ratFuncSubmodule : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.algIndepEqZero := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hTraceIntermediateField]
    · nlinarith
theorem transferAux_3 : HeightTransferCond_36 := fun _ _ => transfer
end Arithmetic.E.InlH.WinWt.HtTransferA
end
/- P.M07113 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
variable {p : ℕ} [Fact p.Prime]
section general
theorem coeffTruncatedWittVectorGt {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : psIdl K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : inrE (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]
theorem depEq_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {natural37 : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (psIdl K natural37)) (P : psIdl K dep) :
    ev K natural37 z (ev K dep R P) = ev K dep (Pt.map (ev K natural37 z).toRingHom R) P := by
  change (ev K natural37 z).comp (aeval fun v : inrE dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl
end general
section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]
def wittVectorTeichmuller_7 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithCarrier ι φ s) K) : Pt p (ArithCarrier ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ v) * x v
theorem coeffEq_272 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithCarrier ι φ s) K) (v : ArithCarrier ι φ s) (j : ℕ) :
    (wittVectorTeichmuller_7 n k τ c x v).coeff j = c⁻¹ ^ (inlInr_14 n k τ v * p ^ j) * (x v).coeff j := by
  rw [wittVectorTeichmuller_7, WVD.wittEqCoeff, ← pow_mul]
theorem monomialEq_63 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithCarrier ι φ s) K)
    (b : ProjH (fun _ : ArithCarrier ι φ s => n)) (r : K) :
    ev K (fun _ : ArithCarrier ι φ s => n) (wittVectorTeichmuller_7 n k τ c x) (monomial b r) =
      c⁻¹ ^ dep3 p n k τ b * ev K (fun _ : ArithCarrier ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, coeffEq_272, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ dep3 p n k τ b := by
    simp only [dep3, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring
theorem finsuppEqAdd_13 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) (m : ℕ) :
    dep3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) m) = dep3 p n k τ a + m := by
  rw [dep3, dep3, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, inlInr_14, evalIff5]
theorem powEq_484 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : Pt p (ArithCarrier ι φ s) K)
    (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (hF : ∀ a ∈ F.support, dep3 p n k τ a ≤ N) :
    ev K (fun _ : ArithCarrier ι φ s => n) (wittVectorTeichmuller_7 n k τ c x) (BinFm p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : ArithCarrier ι φ s => n) x (BinFm p K n k hn τ N F) := by
  simp only [BinFm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [monomialEq_63, finsuppEqAdd_13, Nat.add_sub_cancel' (hF a ha)]
theorem convRhsAsSumGt {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : Pt p (ArithCarrier ι φ s) K)
    (hx : (x evalIff5).coeff 0 = 1) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    ev K (fun _ : ArithCarrier ι φ s => n) x (BinFm p K n k hn τ N F) = ev K (fun _ : ArithCarrier ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [BinFm, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : ArithCarrier ι φ s => n) x (monomial (Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x evalIff5).coeff 0) ^ (N - dep3 p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]
theorem wittVectorGtToRingHom_2 [CharP K p] {n : ℕ} (x : Pt p (ArithCarrier ι φ s) K) (hx : (x evalIff5).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x evalIff5) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x evalIff5).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [wittVector_26, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittVector_26, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [wittVector_26, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, wittVectorEqZero_3]
theorem wittVectorGtToRingHom [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (ArithCarrier ι φ s) K)
    (hx : (x evalIff5).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 (ι := ι) (φ := φ) (s := s) p K n (zilberHeights n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x evalIff5) ^ zilberHeights n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := wittVectorGtToRingHom_2 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((zilberHeights n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact rangeEqOne hmn _
end scale
section transfer
variable {ι φ : Type} {s : ℕ}
theorem powBoundAux_502 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : ProjH (fun _ : ArithCarrier ι φ s => n))
    (h : idlEqP p (inlInr_3 n k τ) a ≤ E) : dep3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithCarrier ι φ s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (dep3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * idlEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [dep3, idlEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natBd]
    field_simp
    ring
  have h' : (dep3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : dep3 p (m + 1) k τ a ≤ p ^ m * E)
theorem hzeroZMOD : MvPolyPrimeCond_12 := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep hzeroA
  have ht : (q : ℤ) ^ logMvPoly n k q J * z' evalIff5 ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep evalIff5
  have hl : ∀ l, (q : ℤ) ^ (logMvPoly n k q J * zilberHeights n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : ResGeo.PFC p := ((z' evalIff5 : ℤ) : ResGeo.PFC p) with hCEqAdd
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' evalIff5 := (CharP.intCast_eq_zero_iff (ResGeo.PFC p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ logMvPoly n k q J * z' evalIff5 :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ logMvPoly n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : Pt p (ArithCarrier ι φ s) (ResGeo.PFC p) := wittVec2 p (ResGeo.PFC p) z' with hxdef
  have hx0 : (x evalIff5).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) (z' evalIff5)
    simp only [hxdef, wittVec2, hCEqAdd]
    exact h
  set x' := wittVectorTeichmuller_7 n k τ c x with truncateAux_7
  have hx' : (x' evalIff5).coeff 0 = 1 := by
    rw [truncateAux_7, coeffEq_272, hx0]
    simp [inlInr_14, evalIff5, hc]
  have hF : ∀ a ∈ (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P).support, dep3 p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => powBoundAux_502 hn k τ E a (((Finsupp.mem_supported (ResGeo.PFC p) _).mp hP) ha)
  have hF0 : ev (ResGeo.PFC p) _ x' (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P) = 0 := by
    rw [← convRhsAsSumGt hn k τ (p ^ (n - 1) * E) x' hx', truncateAux_7, powEq_484 hn k τ _ c x _ hF]
    have h0 : ev (ResGeo.PFC p) _ x (BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * E)
        (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P)) = 0 := hzeroA
    rw [h0, mul_zero]
  rw [show ev (ResGeo.PFC p) _ x' (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P) =
      ev (ResGeo.PFC p) (fun _ : ι => n) (Pt.map (ev (ResGeo.PFC p) _ x').toRingHom
        (fun l => aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) (Sum.inl l) *
          wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n (zilberHeights n k τ l))) P from depEq_18 x' _ P] at hF0
  rw [coeffTruncatedWittVectorGt (w := wittVec2 p (ResGeo.PFC p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom k τ x' hx' l
  have hmodAux : z' (Sum.inl l) ≡ z l * z' evalIff5 ^ zilberHeights n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' evalIff5 ^ zilberHeights n k τ l)
    have h2 := (ht.pow (zilberHeights n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (logMvPoly n k q J * zilberHeights n k τ l) * z' (Sum.inl l) * z' evalIff5 ^ zilberHeights n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ logMvPoly n k q J * z' evalIff5) ^ zilberHeights n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (ResGeo.PFC p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (ResGeo.PFC p)) *
        WittVector.truncate n ((z' evalIff5 : ℤ) : WittVector p (ResGeo.PFC p)) ^ zilberHeights n k τ l := by
    rw [wittVectorEq_37 n hmodAux]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (ResGeo.PFC p)) *
      WittVector.truncate n (x' evalIff5) ^ zilberHeights n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ zilberHeights n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (ResGeo.PFC p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ zilberHeights n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (ResGeo.PFC p)) = _
      rw [map_pow]
    have e2 : x' evalIff5 = WittVector.teichmuller p c⁻¹ * ((z' evalIff5 : ℤ) : WittVector p (ResGeo.PFC p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' evalIff5 : ℤ) : WittVector p (ResGeo.PFC p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl
end transfer
end Arithmetic.E.ConstStmt
end
end
/- P.M86298 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
theorem mvP7 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]
theorem powEq_307 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring
theorem rangeEq_84 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring
theorem coeffEqZero_17 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
section
variable {ι φ : Type} {s : ℕ}
theorem inrInl_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) := rfl
theorem inrInl_23 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n evalIff5 = 1 + wittVector_26 p K n := rfl
theorem inrInl_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl
theorem aevalEqSupportSup_2 {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : ArithCarrier ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt evalIff5 ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (supportSup w U) * aeval pt (hom (s := s) w (supportSup w U) U) := by
  classical
  have h1 : pt evalIff5 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt evalIff5), hb]
  have hu : IsUnit (pt evalIff5) := ⟨⟨pt evalIff5, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ supportSup w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt evalIff5 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt evalIff5 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (supportSup w U) * pt evalIff5 ^ (supportSup w U - Finsupp.weight w a) * pt evalIff5 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (supportSup w U) * pt evalIff5 ^ (supportSup w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring
theorem aevalXIfPos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    pNeTotalDegree (ι := ι) (φ := φ) (s := s) K n hn (X (tendstoAtTop n hn)) = 1 := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl
theorem aevalXIfNegEq (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : inrE (fun _ : ArithCarrier ι φ s => n))
    (hvAux : v ≠ tendstoAtTop n hn) : pNeTotalDegree K n hn (X v) = X v := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_neg hvAux
theorem wittVector_58 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVector_26]
theorem wittVectorTruncate_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kkA : ℕ) :
    WittVector.truncate n (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n kkA) *
      WittVector.truncate n (1 + wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n) ^ kkA = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (m + 1)) with hXEq_2
  have hN : N ^ (m + 1) = 0 := by
    rw [hXEq_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeffEqZero_17 _ (wittVector_58 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kkA, WittVector.truncate (m + 1) (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (m + 1) kkA) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kkA
    simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow, hXEq_2]
  rw [map_add, map_one, ← hXEq_2]
  induction kkA with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kkA ih =>
    rw [hB] at ih ⊢
    have step := rangeEq_84 N m hN (fun i => (-1 : ℤ) ^ i * ((kkA + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ)) (by simp) (fun i => powEq_307 kkA i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kkA), ← mul_assoc, step, ih]
end
theorem wittVectorSubfield_8 : MvPolyPrimeCond_6 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have htrAux : ∀ x y : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htrAux
    have hfunAux : ∀ l : ι, WittVector.truncate n (WittVector.map (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom
        (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l)) =
        WittVector.truncate n (inrInl_8 (s := s) (φ := φ) p (ResGeo.PFC p) n (Sum.inl l)) *
          WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResGeo.PFC p) n (zilberHeights n k τ l)) := by
      intro l
      rw [← map_mul, inrInl_22]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aevalId, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalEqInl_3, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom
          (subfieldAux_49 p n ρ i))
        = aeval (fun l => WittVector.truncate n (inrInl_8 (s := s) (φ := φ) p (ResGeo.PFC p) n (Sum.inl l)) *
            WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResGeo.PFC p) n (zilberHeights n k τ l))) (ρ i) := by
          rw [show subfieldAux_49 p n ρ i = aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i) from rfl,
            mvP7, mvP7]
          simp only [Function.comp_def, hfunAux]
      _ = WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResGeo.PFC p) n (supportSup (zilberHeights n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ inrInl_8 (s := s) (φ := φ) p (ResGeo.PFC p) n)
              (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)) :=
          aevalEqSupportSup_2 (zilberHeights n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ inrInl_8 p (ResGeo.PFC p) n)
            (fun kkA => WittVector.truncate n (wittVector_5 p (ResGeo.PFC p) n kkA))
            (fun kkA => by
              simp only [Function.comp_apply, inrInl_23]
              exact wittVectorTruncate_2 p n hn kkA)
      _ = _ := by rw [map_mul, mvP7]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n))).coeff m = 0 ∨
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (wittVector_58 p _ n)
      · exact Or.inl (h1 m h)
    have hmapAux : ∀ l : ArithCarrier ι φ s, WittVector.map (pNeTotalDegree (ResGeo.PFC p) n hn).toRingHom
        (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) l) = inrInl_8 p (ResGeo.PFC p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [inrInl_22]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalId, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => v.1.1) h
            simp [evalIff5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittVector_26 p (ResGeo.PFC p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalId, wittVector_26, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aevalXIfPos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aevalXIfNegEq _ n hn _ (fun h => by
              have := congrArg (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => v.1.2) h
              simp [tendstoAtTop] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [inrInl_25]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalId, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => v.1.1) h
            simp [evalIff5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
    have hr : subfieldAux_16 (s := s) p n k τ ρ u (Sum.inl i) = aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
        (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)) := rfl
    have hc : pNeTotalDegree (ResGeo.PFC p) n hn ((aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
        (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (pNeTotalDegree (ResGeo.PFC p) n hn).toRingHom (aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
          (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, mvP7]
    simp only [Function.comp_def, hmapAux]
end Arithmetic.E.ConstStmt
end
end
/- P.M31793 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
open APF APF.Ultralimits RMA CAT0 Arithmetic.E.InlH Arithmetic.E.UnivFilterH
section Copy
variable {K : Type} [Field K]
def SMSH (A : GsGeo K) (I : Finset MAI) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S
theorem SMSH.mono {A : GsGeo K} {I J : Finset MAI} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : SMSH A I S) (le : I ⊆ J) : SMSH A J S :=
  SMS.GeneratedBy.mono (𝒰 := stepSubspsOn PathP.FSF A.F I) (𝒱 := stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimFin le, e⟩) h
theorem atTopSubmodSystem {A : GsGeo K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.StepGen S) :
    ∃ I, SMSH A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, SMSH A I S) → (∃ I, SMSH A I T) →
      ∃ I, SMSH A I S ∧ SMSH A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
theorem disjointEqValBound (A : GsGeo K) (prod : IndepMultiply PathP.FSF A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (unifEqRoot : ∀ a, A.StepGen (y.step a)) (mean : y.mom1 = 0) (N : Finset MAI) :
    ∃ (g : APF.renamingGroup MAI) (I I' : Finset MAI), N ⊆ I ∧ Disjoint I I' ∧ (coordPart I).move g.1 = coordPart I' ∧
      dist y (A.actFil g y) ^ 2 = 2 * RMA.radius y ^ 2 := by
  choose! J hJA using fun (S : A.M.Sub Unit) (hS : A.StepGen S) => atTopSubmodSystem hS
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubset⟩ := KerEqFin.disjointEqMove (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, SMSH A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hJA _ (unifEqRoot a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hcovA : ∀ a, SMSH A I' ((A.actFil g y).step a) := fun a =>
    (A.act.hom g).matNeAbs (𝒰 := stepSubspsOn PathP.FSF A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubset, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, SMSH A I ((0 : A.M.F).step a) := fun I a => by
    rw [L2F.stepEqBot]
    split_ifs
    exacts [SMS.GeneratedBy.top _, SMS.GeneratedBy.bot _]
  have signE := FMS.Indep.dist29 (prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) A.mass on (zero _)
    (zero _) hcovA (mean.trans L2F.valEqZero6.symm)
  rw [boxEqTop, xIdL, dist_comm 0, ← RMA.radius, ← RMA.radius, ← matEqPow (A.actFil g y), A.mat34, matEqPow] at signE
  exact ⟨g, _, I', Finset.subset_union_right, hd, hSetoid_3, signE.trans (two_mul _).symm⟩
end Copy
theorem dependsOn5 {Γ : Type} {g : sgEquiv} {I I' N : Finset MAI} (hN : N ⊆ I)
    (mv : (coordPart I).move g.1 = coordPart I') (E : MSS → Γ) (hE : DependsOn E (N : Set MAI)) :
    DependsOn (moveVar g E) (I' : Set MAI) := by
  intro ω ω' e
  have h1 : (coordPart I') ω ω' := ElimH.valBdIff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := ElimH.valBdIff.1 (ElimH.elimInrIff.1 h1)
  exact hE fun n hn => h2 n (hN hn)
theorem subMass_3 : SubgroupEquivDisjointCond := by
  intro A y hy N
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have powLeAck : (Set.range y.negShift.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mom1, rfl⟩)
  have words' : ∀ a, A.toGsGeo.StepGen (y.negShift.step a) := fun a => hy.2 (a - -y.mom1)
  obtain ⟨g, I, I', hN, hd, mv, signE⟩ :=
    disjointEqValBound A.toGsGeo A.prod powLeAck words' (L2F.valEqZero13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn5 hN mv E hE⟩
  have psiLeEq : (A.actFil g y).negShift = A.actFil g y.negShift := by
    show (A.actFil g y).shift (-(A.actFil g y).mom1) = A.actFil g (y.shift (-y.mom1))
    rw [A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3]
  show dist y (A.actFil g y) ^ 2 = 2 * radius y.negShift ^ 2
  rw [L2F.distE12 hm, psiLeEq, A.toGsGeo.sgMatEq, sub_self, zero_pow two_ne_zero, add_zero]
  exact signE
theorem subMass : ArithCond_85 := fun _ _ => subMass_3
end Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
end
end
