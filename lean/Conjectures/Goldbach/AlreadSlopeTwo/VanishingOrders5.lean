import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders2
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders3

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

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 -/

section -- P.M61888
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open Arithmetic.E Arithmetic.E.ConstStmt
variable [CardAbs]
/-- 规定多元多项式所需满足的全称条件。 -/ def C2Impl : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], CardAbs.normLePow d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ smDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ CardAbs.normLePow d n M) → Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_6 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ natAddZeta κ n) (supId (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
          (monomial B 1)) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_7 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond_8 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        IsSuppBelow p N y' (singleLe κ n i) (supId (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 规定商所需满足的全称条件。 -/ def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / CardAbs.sz k) ∧ (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalEq x i)
open Classical in
/-- 规定和式所需满足的全称条件。 -/ def HeightGap (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end
/-- 要求 k < CardAbs.sz k 等条件。 -/ def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  k < CardAbs.sz k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd
/-- 要求存在 x 使 MaxSubgroupCond x g τ γ。 -/
def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), MaxSubgroupCond x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N,
          (⟨_, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i)
/-- 要求以 arTuple k s i / CardAbs.sz k 为上界。 -/
def evalDistinct_5 : Prop := MvPolyAlgNumbers → PrimeDepCond_5 → C2Impl → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / CardAbs.sz k
/-- 要求满足 NullSF n s k p z ρ u g τ γ。 -/
def EvalDistinctCardCond : Prop := MvPolyAlgNumbers → PrimeDepCond_11 → PrimeDepCond_5 → C2Impl → CardMvPolyCond → evalDistinct_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    MaxSubgroupCond x g τ γ → NullSF n s k p z ρ u g τ γ
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (CardAbs.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)
/-- 要求满足 CardMvPolyCond。 -/
def ArithConstantTupleCond : Prop := PrimeDepCond_5 → CardPrimeCond_2 → MvPolyPrimeCond_2 → CardMvPolyCond_6 → CardMvPolyCond_7 → CardMvPolyCond_8 → CardMvPolyCond
/-- 要求 (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1。 -/
def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1
/-- 规定对数所需满足的全称条件。 -/ def CardMvPoCond : Prop := MvPolyCardCond_23 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k), (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intHt (w j f) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) → ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) * (intHt (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroH k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → MaxSubgroupCond x g τ γ →
    AdmRules (subgroupElim_2 ι κ φ n s k x) Q J q (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl) (elimTraceEnd_5 (s := s) (k := k) n e pl)
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M49344
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
section lists
/-- 求出 (L.map fun f => w f * c f).sum 的等价表达式。 -/ theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
/-- 求出 ((L.filter q).map a).sum 的等价表达式。 -/ theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
/-- 改写后证明和式的归属条件。 -/ theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum = ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {y : V → ι → ℤ}
/-- 证明 comapA p dep N y x x' 非负。 -/ theorem comapNonneg (h1 : MvPolyAlgNumbers) (x x' : sm6 (IhCases ι V)) : 0 ≤ comapA p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
/-- 证明 comapA p dep N y x x' = 0。 -/ theorem comapEqZero (h1 : MvPolyAlgNumbers) {x x' : sm6 (IhCases ι V)} (h : smSm3 p dep N y x' ≤ smSm3 p dep N y x) :
    comapA p dep N y x x' = 0 := (h1 p dep N y x x' x').2.2.2.2.1 h
/-- 给出 comapA p dep N y x x'' 的上界。 -/ theorem comapBound_4 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x x'' ≤ comapA p dep N y x x' + comapA p dep N y x' x'' := (h1 p dep N y x x' x'').2.2.2.2.2.1
/-- 给出 comapA p dep N y x (x' ⊓ x'') 的上界。 -/ theorem comapBound_3 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x (x' ⊓ x'') ≤ comapA p dep N y x x' + comapA p dep N y x x'' := (h1 p dep N y x x' x'').2.2.2.2.2.2.1
/-- 给出 smSm3 p dep N y (.atom (.t v T θ)) 的上界。 -/ theorem depBound_16 (h1f : PrimeDepCond_5) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) : smSm3 p dep N y (.atom (.t v T θ)) ≤ smSm3 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (wittVec2 p _ (y v)) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (wittVec2 p _ (y w)) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)
/-- 给出 smSm3 p dep N y (sm6.sm45 x₀ l) 的上界。 -/ theorem depBound_15 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    smSm3 p dep N y (sm6.sm45 x₀ l) ≤ smSm3 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ t) ≤ smSm3 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
/-- 改写后证明商的比较关系。 -/ theorem sumLeRel {r : SmRules ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤ (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, comapA p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g * (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D := sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR
end specIdentity
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 借助整数运算证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ private theorem ruleDepthLe (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11] <;> omega
/-- 化简后得到inr的归属条件。 -/ theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
/-- 逐步推得subgroupAux_10的包含关系。 -/ theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
/-- 化简后得到subgroupAux_29的包含关系。 -/ theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
/-- 用sgA定义 subgroupMvPoly。 -/ def subgroupMvPoly {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    sgA ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
/-- 用sgA定义 sg22。 -/ def sg22 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    sgA ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0
/-- 分情况证明左端表达式等于 sg22 ρ u i w l。 -/ theorem evalEqSubgroup {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : sgA ι κ φ s) : eval (fun a => w (e.symm a)) (subgroupMvPoly e ρ u i l) = sg22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [subgroupMvPoly, sg22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
/-- 分情况证明s的等式。 -/ theorem inrSubgroup (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ φ s) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = sg22 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [eisensteinSeriesUpperHalfPlane, sg22]; split_ifs <;> rfl)
/-- 分情况证明乘方的等式。 -/ theorem subgroupAux_46 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : sgA ι κ φ s) :
    sg22 ρ u i z l ≡ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [sg22, eisensteinSeriesUpperHalfPlane]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _
/-- 逐步推得s的等式。 -/ theorem inrInl_14 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [eisensteinSeriesUpperHalfPlane, hl, hl.trans h])
/-- 化简后得到s的等式。 -/ theorem inlInr_42 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ()) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [subgroupAux_29] at hl <;> rfl
/-- 逐步推得关于乘方的断言。 -/ theorem elimTraceEnd_6 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ φ s}
    (h : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (ruleDepthLe hn l))
end spec
section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 证明smSm3的比较关系。 -/ theorem depBoundSubgroupInclusion (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i : Fin s) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion_2 i) (fun l hl => elimTraceEnd_6 hn hy (inlInr_42 z ρ u i l hl))
/-- 证明smSm3的比较关系。 -/ theorem depBoundSubgroupInclusion_2 (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion h) (fun l hl => elimTraceEnd_6 hn hy (inrInl_14 z ρ u h l hl))
/-- 分情况证明smSm3的比较关系。 -/ theorem constantSizeCUnfold_2 (h1f : PrimeDepCond_5) (h2 : C2Impl) (hL : toAffPt2 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : CardAbs.sz k < p) {N : ℝ} (hN : (CardAbs.sz k : ℝ) ≤ N)
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    (i : Fin s) : smSm3 p (subgroupAux_11 ι κ φ n s) N y' (singleLe (ι := ι) (φ := φ) (k := k) κ n i) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have hdegAux : ∀ l, (subgroupMvPoly (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [subgroupMvPoly, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [subgroupMvPoly]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
    (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl i)))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (valLtOne2 (subgroupAux_10 κ i))
        (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (trEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hSc4 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have htRank : ∀ l, eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) =
        eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [inrSubgroup, hSc4]
      exact evalEqSubgroup (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold singleLe at hq
    have hmem := depBound_15 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
      (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) at hmem
    have h3 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
        rw [htRank]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (ruleDepthLe hn l))) subset_rfl hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (ResGeo.PFC p) (sgA ι κ φ s) (subgroupAux_11 ι κ φ n s)
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (ruleDepthLe hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (subgroupAux_11 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
  rw [evalEqSubgroup]
  exact ((subgroupAux_46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (ruleDepthLe hn l))
end main
section valEqZero23
/-- 以 (k : ℝ) ^ 2 / (3 * eCImpl k) 定义此量。 -/ def constantSizeCAux (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)
/-- 用商定义 eRImpl。 -/ def eRImpl (k s : ℕ) : ℝ := 1 / ((CardAbs.sz k : ℝ) * (mvPolyBound k s 1 * eCImpl k))
/-- 证明 eCImpl k 为正。 -/ private theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
/-- 用多项式估计证明 eCImpl k / (k : ℝ) ^ 2 ≤ 1。 -/ theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
/-- 改写后证明 mvPolyBound k s j 为正。 -/ private theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg hj]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
/-- 借助整数运算证明 mvPolyBound k s 1 ≤ mvPolyBound k s j。 -/ theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
/-- 用归纳法证明条件 evalDistinct_5。 -/ theorem valuePosOneNeZero : evalDistinct_5 := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN hPowBd4 hy hdpImpl
    hMatBd hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hA : 0 ≤ constantSizeCAux k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ eRImpl k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact comapNonneg h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => comapEqZero h1 (depBoundSubgroupInclusion h1f hn hy i)
  have ext4 : ∀ i j : Fin s, j ≤ i → comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (submodSubgroup_2 κ n j) = 0 :=
    fun i j h => comapEqZero h1 (depBoundSubgroupInclusion_2 h1f hn hy h)
  have hSLeSubmodCompletion : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => comapEqZero h1 (constantSizeCUnfold_2 h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3, dif_pos hjs, Finset.sum_range_succ]
      refine (comapBound_3 h1 _ _ _).trans ?_
      have h2' := comapBound_4 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
        (submodSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ constantSizeCAux k * ∑ j ∈ Finset.range i, r j + eRImpl k s := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSLeSubmodCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClBallMem := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i) (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ φ n s k x).rules := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hdpImpl]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 / (CardAbs.sz k : ℝ) := by
      have h := sumLeRel (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (R := (CardAbs.sz k : ℝ))
        (D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact comapEqZero h1 (depBound_16 h1f (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hXAux_3 := hMatBd.2.1 i
    have hXAux_2 := hMatBd.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hMatBd.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    have heAux : eCImpl k ≠ 0 := he.ne'
    have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
    have hR' : (CardAbs.sz k : ℝ) ≠ 0 := hR0Aux.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i)
    set D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (CardAbs.sz k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X := mul_le_mul_of_nonneg_right (by linarith) hClBallMem
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 := mul_le_mul hXAux_2 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (constantSizeCAux k * sr5 + eRImpl k s) = c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      unfold constantSizeCAux eRImpl
      field_simp
    have e2 : 1 / (CardAbs.sz k : ℝ) ≤ c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + eRImpl k s ≤ (constantSizeCAux k + 2) ^ j * eRImpl k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ constantSizeCAux k * ∑ j' ∈ Finset.range j, r j' + eRImpl k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
  have bAux_3 : arTuple k s i / (CardAbs.sz k : ℝ) = (constantSizeCAux k + 2) ^ ((i : ℕ) + 1) * eRImpl k s := by
    unfold arTuple constantSizeCAux eRImpl
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M19009
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
variable [CardAbs]
/-- 借助整数运算证明 100 * k ^ 3 ≤ CardAbs.sz k。 -/ theorem powBoundAux_257 (k : ℕ) : 100 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
/-- 用多项式估计证明 0 < mvPolyBound k s j 等条件。 -/ theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolyBound k s j ∧ 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldAux_2 k s ∧ intermediateFieldAux_2 k s ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolyGt k) := by
    unfold mvPolyGt; apply one_div_pos.mpr; nlinarith
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolyBound k s j = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hc1 : mvPolyBound k s 1 = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hcpos : 0 < mvPolyBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosEq_3 : 0 < mvPolyBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolyBound k s (j - 1) = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolyBound; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolyBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolyBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldAux_2; rw [← hr]; ring
  have hValEq_20 : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosEq_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValEq_20 hr0.le
    linarith
/-- 以 S 为上界。 -/ theorem addLeS_2 (K R w c e c1 polyMvP mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polyMvP) (intermediateFieldAdjoin_53 : polyMvP ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polyMvP) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polyMvP) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polyMvP ≤ S) : c * placeMaxMembership + mu + polyMvP + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupAux_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Aux : 0 < R := by linarith
  have hv0Aux : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Aux.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 := mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colEqMemValSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomial : polyMvP * (1 / K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have MumfordTateBounds : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond : 0 ≤ polyMvP * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgNumbersSubgroupCond : polyMvP * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polyMvP ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumFieldAlgNumbersCond_3 : polyMvP ≤ K * polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have FrobeniusCongruences : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupAux_124
  linarith
/-- 以 c * K ^ 2 / 3 为上界。 -/ theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) : ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermA : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Aux : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Aux
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegEq_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith
/-- 给出 a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ 的上界。 -/ theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Aux : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) : a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermA : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f : φ, K * (1 / R) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f := Finset.sum_add_sum_compl A _
  have hinAux : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) = a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f := mul_le_mul_of_nonneg_left hinAux ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith
set_option maxHeartbeats 600000 in
/-- 分情况证明条件 CardCond_14。 -/ theorem oneLePow_2 : CardCond_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealEq_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupAux_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (CardAbs.sz k : ℝ) := by exact_mod_cast powBoundAux_257 k
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCImpl k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCImpl k := by rw [heC]; positivity
  have hOneDivEq : eCImpl k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolyOptionEquivPoly : eCImpl k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivEq
  have hMulEqMulNonneg_9 : 0 ≤ eCImpl k / k := div_nonneg he0 hK0.le
  have hZModEq_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardEq_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModEq_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊ < CardAbs.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (CardAbs.sz k : ℝ) := mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3 : (⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) < CardAbs.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ ≤ k * k * CardAbs.sz k := by
    intro i
    have hIsLtEq := hCardEq_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (CardAbs.sz k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4 : (CardAbs.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (CardAbs.sz k : ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3 : (⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * CardAbs.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩, fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)), ?_, ?_, ?_⟩
  · unfold MaxSubgroupCond
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCImpl k / k) * (CardAbs.sz k : ℝ))
      have h3 : (τ l + eCImpl k / k + 3 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) = (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Aux.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalEq
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold HeightGap
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldAux_14 maxIntermediateField maxAux_7 subEvalEq
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByEq_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 := mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) := mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolyBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldAux_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) / (CardAbs.sz k : ℝ) ≤ γ ↑i + 2 * eCImpl k + 1 / (CardAbs.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCImpl k + 1 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) = (γ ↑i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS_2 (k : ℝ) (CardAbs.sz k : ℝ) (mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolyBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolyBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByEq_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardEq_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (CardAbs.sz k : ℝ) _ (intermediateFieldAux_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and, not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold maxIntermediateField maxAux_7
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, -, hValuePos_26, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have hb : mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (↑i + 1) := by linarith
      apply maxLePow_3
      · exact hK0.le
      · exact hcpos.le
      · exact hb
      · exact hValuePos_26
      · exact hRangeMembership
      · exact fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩
      · intro f
        exact_mod_cast (hi.1 f).1
  · intro i f
    simp only [decide_eq_true_eq]
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M04787
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open APF.PPM.WittGeo (saMvP2)
variable [CardAbs]
namespace LengthFilterLeOfFnEqMapTheory
/-- 由定义直接得到 saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b。 -/ theorem addEq_123 {α : Type} (a b : sm6 α) : saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b := rfl
/-- 由定义直接得到 saMvP2 (sm6.atom a) = 1。 -/ theorem atomEqOne {α : Type} (a : α) : saMvP2 (sm6.atom a) = 1 := rfl
/-- 证明 (a ⊓ b).ForAllA q ↔ a.ForAllA q 等条件。 -/
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 借助整数运算证明和的等式。 -/ theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 化简后得到l的归属条件。 -/ theorem forAllD {α : Type} {q : α → Prop} (x₀ : sm6 α) (h₀ : x₀.ForAllA q) :
    ∀ l : List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩
/-- 用归纳法证明 saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1)。 -/ theorem addBound_107 {ι V : Type} (o : V) (r : SmRules ι V) (c : ℕ) (h : ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map saMvP2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addEq_123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sumEq_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1
/-- 证明 (r.K o).ForAllA q。 -/ theorem forAllData_4 {ι V : Type} (o : V) (r : SmRules ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplAux : ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩
section valEqZero23
variable {k s : ℕ}
/-- 证明 eCImpl k 为正。 -/ private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCImpl k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl; positivity
/-- 用多项式估计证明 eCImpl k ≤ 1。 -/ theorem oneBound_79 (hk : 1 ≤ k) : eCImpl k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl
  rw [div_le_one (by positivity)]
  nlinarith
/-- 分情况证明 mvPolyBound k s j 非负。 -/ private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolyBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)
/-- 分情况证明 mvPolyBound k s j ≤ 1。 -/ theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolyBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 := mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1
/-- 证明 intermediateFieldAux_2 k s 非负。 -/ theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldAux_2 k s := by
  unfold intermediateFieldAux_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)
/-- 用多项式估计证明 intermediateFieldAux_2 k s ≤ 1。 -/ theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldAux_2 k s ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldAux_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith
/-- 证明 intermediateFieldIoc k s j 非负。 -/ theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)
/-- 逐步推得 intermediateFieldIoc k s j ≤ 1 + 2 * k。 -/ theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldAux_2 k s)]
/-- 用多项式估计证明 maxIntermediateField k s j G ≤ k。 -/ theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxAux_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Aux (by linarith : (0 : ℝ) ≤ 2 * mvPolyBound k s (j - 1) + 4 * intermediateFieldAux_2 k s), mul_le_mul_of_nonneg_left hc hG0Aux]
/-- 用线性估计证明 intermediateFieldAux_14 k s j γ' 非负。 -/
theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldAux_14 k s j γ' := by
  unfold intermediateFieldAux_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith
/-- 给出 intermediateFieldAux_14 k s j γ' 的上界。 -/ theorem powBoundAux_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldAux_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldAux_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith
/-- 用多项式估计证明 W + K + G + 3 ≤ (k + 2) * (W + G + 3)。 -/
theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith
end valEqZero23
section encodeBd
variable {ι V : Type}
/-- 证明IhCases.t的等价条件。 -/ theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
/-- 证明商的等价条件。 -/ theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
/-- 证明IhCases.t的等价条件。 -/ theorem subalgebraIff_4 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (IhCases.t z T θ : IhCases ι V).saA A ↔ z ∈ A := Iff.rfl
/-- 证明 (IhCases.c ω γ : IhCases ι V).saA A。 -/ theorem subalgebraAux_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).saA A := trivial
end encodeBd
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 以 {v | ∀ i, v ≠ .inr (.inl i)} 定义此量。 -/ def elimAux_51 (ι : Type) (s B : ℕ) : Set (elim6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}
/-- 要求 a.SrLam (CardAbs.sz k) 等条件。 -/ def FamSym (ι κ φ : Type) (s B k : ℕ) (a : IhCases (sgA ι κ φ s) (elim6 ι s B)) : Prop :=
  a.SrLam (CardAbs.sz k) ∧ a.saA (elimAux_51 ι s B)
/-- 化简后得到左端元素属于 elimAux_51 ι s B。 -/ theorem inlMemElim (B : ℕ) : (Sum.inl () : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后得到左端元素属于 elimAux_51 ι s B。 -/ theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后得到左端元素属于 subgroupAux_10 κ i。 -/ theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 化简后得到左端元素属于 subgroupAux_29 κ。 -/ theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_29 κ := by
  simp [subgroupAux_29]
/-- 借助整数运算证明商的比较关系。 -/ theorem subBound_18 (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : ι) :
    2 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (CardAbs.sz k : ℝ) := by
  have hvAux : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hm2Aux : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ CardAbs.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ CardAbs.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (CardAbs.sz k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hMaxEq_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ CardAbs.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxEq_6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2
/-- 证明与l'有关的存在性结论。 -/ theorem oneEq_65 (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (∃ l', subgroupAux_14 x l = maxSubgroup x l') ∨ subgroupAux_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]
/-- 用线性估计证明商的比较关系。 -/ theorem oneEqSubBoundLe (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) :
    2 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 1 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hR3 : (3 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast hR
  rcases oneEq_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (CardAbs.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩
/-- 证明 subgroupAux_14 x l ≤ 1。 -/
private theorem subgroupLeOne (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : subgroupAux_14 x l ≤ 1 := by
  have := (oneEqSubBoundLe hR x l).2
  exact_mod_cast this
/-- 借助整数运算证明 0 ≤ subEvalEq x i 等条件。 -/
theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCond ι φ s k) (i : Fin s) : 0 ≤ subEvalEq x i ∧ subEvalEq x i ≤ (k : ℝ) ^ 2 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hvAux : (x.2.1 i : ℕ) ≤ k * k * CardAbs.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * CardAbs.sz k := by
    rw [sq]; exact_mod_cast hvAux
  unfold subEvalEq
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩
/-- 用归纳法证明有限类型的基数的等式。 -/ theorem elimEqCard_3 (i : Fin s) :
    saMvP2 (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = 1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold singleLe
  rw [sumEq_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- 化简后得到与下确界有关的存在性结论。 -/ theorem inrEq_6 (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    {f : MatAct (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) : f.P = P ⊓ singleLe κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩
/-- 逐步推得 (subgroupElim_4 κ n x i P).pl.length ≤ k。 -/ theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)
/-- 逐步推得有限类型的基数的比较关系。 -/ theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    saMvP2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrEq_6 x i P hf).1, addEq_123, addEq_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1
/-- 由定义直接得到下确界的比较关系。 -/ theorem subgroupElimEq (x : CardZModCond ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ sgElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl
/-- 分情况证明有限类型的基数的比较关系。 -/ theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) : ∀ j : ℕ,
    saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimEq]
    split_ifs with h
    · rw [addEq_123]
      have hK : saMvP2 (sgElim κ n x ⟨j, h⟩) ≤ 1 + k * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc saMvP2 (subgroupElim_3 κ n x j) + saMvP2 (sgElim κ n x ⟨j, h⟩) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
/-- 证明和式的归属条件。 -/ theorem rangeEq_54 (x : CardZModCond ι φ s k) : ∀ j : ℕ, saMvP2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimEq]
    split_ifs with h
    · rw [addEq_123, rangeEq_54 x j]; omega
    · rw [rangeEq_54 x j]; omega
/-- 以 CardAbs.sz k 为上界。 -/ theorem cardLePow (hL : toAffPt2 ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : CardZModCond ι φ s k) : ((List.finRange s).map fun i => saMvP2 (sgElim κ n x i)).sum ≤ CardAbs.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, saMvP2 (sgElim κ n x i) = ∑ i ∈ Finset.range s, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeEq_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := hL.unifEqRoot
  omega
section valLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k) (hR3 : 3 ≤ CardAbs.sz k)
include hk hR
/-- 用多项式估计证明关于natAddZeta的断言。 -/
theorem elimTraceEnd_8 : (natAddZeta κ n : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩
/-- 用多项式估计证明关于singleLe的断言。 -/ theorem elimTraceEnd_7 (i : Fin s) :
    (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold singleLe
  refine forAllD (q := FamSym ι κ φ s (trEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
include hs hR3 in
/-- 分情况证明关于subgroupElim_4的断言。 -/ theorem inlForAllData (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (hP : P.ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)) : ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraAux_56 _ _ _⟩
    · show subgroupAux_25 κ x i l ≤ 1
      unfold subgroupAux_25
      split_ifs
      exacts [subgroupLeOne hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupAux_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupAux_25
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundAux_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrEq_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldAux_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldAux_2 k s ≤ _
        rw [hgf]
        nlinarith
include hs hR3 in
/-- 证明和的等式。 -/ theorem forAllDataTraceEnd (x : CardZModCond ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimEq]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valLtOne
end subgroupElim_2
end LengthFilterLeOfFnEqMapTheory
/-- 用多项式估计证明条件 CardSubgroupElimCond。 -/ theorem factorialBoundMulLeMul : CardSubgroupElimCond := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by nlinarith
  have hR3 : 3 ≤ CardAbs.sz k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ CardAbs.sz k by omega), (show 0 < CardAbs.sz k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (sgA ι κ φ s) ≤ CardAbs.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupAux_11 ι κ φ n s l ∧ subgroupAux_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((CardAbs.sz k : ℕ) : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 2 - 1 / ((CardAbs.sz k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory.oneEqSubBoundLe hR3 x l
    have hR0Aux : (1 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast (show 1 ≤ CardAbs.sz k by omega)
    have : 1 / ((CardAbs.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ CardAbs.sz k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory.cardLePow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMapTheory.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SrLam (CardAbs.sz k) (IhCases.t (Sum.inr (Sum.inl i) : elim6 ι s (trEnd ι n s k)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
      exact (LengthFilterLeOfFnEqMapTheory.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory.inrEq_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupAux_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M92486
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open ContainsSpecialLinearNumField
variable [CardAbs]
section depAux_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 利用外延性证明supId的等价条件。 -/ theorem supEq_3 {Q : psIdl (ResGeo.PFC p) fun _ : ι => n} {x : ℝ} :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupAux_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : sgA ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 = (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 := congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supId, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
/-- 给出 valLtOne2 (subgroupAux_10 κ j) l 的上界。 -/
theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) : valLtOne2 (subgroupAux_10 κ j) l ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  have sub : l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
/-- 用归纳法证明VecPow的比较关系。 -/ theorem submodSubfieldBound_2 {N : ℝ} {y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (x : CardZModCond ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : VecPow p (subgroupAux_11 ι κ φ n s) N y (sgElim κ n x j) ≤ VecPow p (subgroupAux_11 ι κ φ n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3, dif_pos j.2, submodSubfieldEq_2]
    exact le_sup_right
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submodSubfieldEq_2]
      exact le_sup_of_le_left ih
    · exact ih
end depAux_151
/-- 改写后证明 ψ B ∈ Z。 -/
theorem ContainsSpecialLinearNumField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
/-- 用归纳法证明条件 ArithConstantTupleCond。 -/ theorem hkOneLeCast : ArithConstantTupleCond := by
  intro h1f mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 hAddLeL z ρ u g τ γ x p _ N y' hA hρ hu _ hN _ hy
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatH hρ hu
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n),
    r = fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hρ hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hu hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (ContainsSpecialLinearNumField.valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n), (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith) (mul_pos (ContainsSpecialLinearNumField.valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha => depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n, (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submodSubfieldIffDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Impl) (by linarith)
  refine qMemSubmodSubfield_2 (submodSubfieldIffDep.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matrixAux_61 : g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (((subgroupElim_3 κ n x i ⊓ singleLe κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submodSubfieldEq_2, submodSubfieldEq_2, submodSubfieldEq_2, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ⊔
    VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) := ⟨_, rfl⟩
  have aevalEqAeval : VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : VecPow p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep p _ _ 1 k) ^ max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith)) (powDep (supEq_3.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i f) = g i f * (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submodSubfieldIffDep.2 (hπ i f (maxIntermediateField k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := submodSubfieldIffDep.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submodSubfieldIffDep.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submodSubfieldBound_2 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) := depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M96792
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
namespace DivLeDivOfNonnegLeftHQTheory
/-- 化简后得到 intHt 0 = 0。 -/ theorem valueEqZero_128 : intHt 0 = 0 := by simp [intHt]
/-- 给出 intHt (a : ℤ) 的上界。 -/ theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intHt (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diffExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intHt (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith
/-- 用多项式估计证明 (24 : ℝ) ≤ CardAbs.sz k 等条件。 -/
theorem valEqZero23 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : toAffPt2 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ CardAbs.sz k ∧ 2 / (CardAbs.sz k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * CardAbs.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ CardAbs.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ CardAbs.sz k by have := CardAbs.facBd k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
/-- 用线性估计证明 intHt 0 ≤ (t - 1 / R) * J。 -/ theorem aevalEqCoeff {t R J : ℝ} (hJA : 0 ≤ J) (ht : 1 / R ≤ t) : intHt 0 ≤ (t - 1 / R) * J := by
  rw [valueEqZero_128]; exact mul_nonneg (by linarith) hJA
/-- 用线性估计证明 a ≤ (t - 1 / R) * J。 -/ theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJA : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJA
  linarith
/-- 用多项式估计证明 a ≤ (t - 1 / R) * J。 -/ theorem arrEq {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 用多项式估计证明 2 * a ≤ (t - 1 / R) * J。 -/ theorem mulBoundAux_16 {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 用线性估计证明 a ≤ (t - 1 / R) * J。 -/ theorem mulLeAck {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith
/-- 用多项式估计证明 a ≤ (t - 1 / R) * J。 -/ theorem a4A {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJ0Aux hIdealEqPosOfNeZero hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith
/-- 改写后证明 Q * intHt 0 ≤ J。 -/ theorem submodAux_50 {Q J : ℝ} (hJA : 0 ≤ J) : Q * intHt 0 ≤ J := by rw [valueEqZero_128, mul_zero]; exact hJA
/-- 逐步推得 Q * a ≤ J。 -/ theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith
/-- 逐步推得 Q * a ≤ J。 -/ theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeEq_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeEq_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Aux
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Aux : Q * R ≤ J := by nlinarith
  nlinarith
end DivLeDivOfNonnegLeftHQTheory
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M11951
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
section arith
/-- 借助整数运算证明 2 ≤ CardAbs.sz k。 -/ theorem factorialBoundLe (k : ℕ) : 2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
/-- 借助整数运算证明 36 * k ^ 3 ≤ CardAbs.sz k。 -/ theorem powBoundAux_271 (k : ℕ) : 36 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
/-- 借助整数运算证明 (0 : ℝ) < CardAbs.sz k。 -/ private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < CardAbs.sz k by omega)
/-- 用多项式估计证明 (3 * k : ℝ) / CardAbs.sz k ≤ eCImpl k。 -/ theorem mulBoundAux_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / CardAbs.sz k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ CardAbs.sz k := by exact_mod_cast powBoundAux_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithmeticConstantTupleLt k
  have hk2Aux : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCImpl, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith
/-- 改写后证明 intermediateFieldAux_2 k s 为正。 -/ theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldAux_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have he : 0 < eCImpl k := by unfold eCImpl; positivity
  have hc : 0 < mvPolyBound k s 1 := by
    unfold mvPolyBound
    rw [if_neg one_ne_zero]
    positivity
  unfold intermediateFieldAux_2
  positivity
end arith
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 改写后证明 (maxSubgroup x l : ℝ) ≤ 1。 -/ theorem oneBound_99 (x : CardZModCond ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ CardAbs.sz k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithmeticConstantTupleLt k)]
  exact_mod_cast hle
/-- 化简后得到 (subgroupAux_14 x l : ℝ) ≤ 1。 -/ private theorem subgroupLeOne (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (subgroupAux_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
  · simp [subgroupAux_14]
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
/-- 求出 (subgroupAux_25 κ x i (.inl l) : ℝ) 的等价表达式。 -/
theorem inlEq_20 (x : CardZModCond ι φ s k) (i : Fin s) (l : ι) : (subgroupAux_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by simp [subgroupAux_10]
  simp only [subgroupAux_25, hT, ↓reduceIte]
  rfl
/-- 给出 (subgroupAux_25 κ x i l : ℝ) 的上界。 -/ theorem reduceIteLe (x : CardZModCond ι φ s k) (i : Fin s) (l : sgA ι κ φ s) :
    (subgroupAux_25 κ x i l : ℝ) ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  by_cases h : l ∈ subgroupAux_10 κ i
  · simp only [subgroupAux_25, valLtOne2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupAux_25, valLtOne2, h]
/-- 求出 idlEqP p (fun l => τ l + c) b 的等价表达式。 -/ theorem addEq_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjH dep) :
    idlEqP p (fun l => τ l + c) b = idlEqP p τ b + c * idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring
omit [Fact p.Prime] in
/-- 利用外延性证明Function.Injective的等式。 -/ theorem injectiveAux_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : inrE (subgroupAux_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
/-- 用归纳法证明idlEqP的等式。 -/ theorem finsuppMapDomain_2 (ω : sgA ι κ φ s → ℝ) (b : ProjH (fun _ : ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) = idlEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl
/-- 改写后证明supId的归属条件。 -/ theorem supEq_9 {ω : sgA ι κ φ s → ℝ} {γ : ℝ} {P : psIdl (ResGeo.PFC p) (fun _ : ι => n)}
    (h : P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) :
    supId (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveAux_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupp.1 h b hb
/-- 改写后证明子模的归属条件。 -/ theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh
end
/-- 清除分母后证明条件 CardPrimeCond_2。 -/ theorem ltOfLtOfLeUnfold : CardPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldEq_8 : 0 ≤ subEvalEq x i := by unfold subEvalEq; positivity
  have hExpEq_2 := mulBoundAux_62 hk
  have he : 0 ≤ eCImpl k := by unfold eCImpl; positivity
  have hfac : ∀ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (subEvalEq x i) := by
    intro a
    apply supEq_9
    refine depIffSupp.2 fun b hb => ?_
    have h1 : idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2 : idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc : 0 ≤ eCImpl k / k + 3 / CardAbs.sz k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / CardAbs.sz k) * idlEqP p 1 b ≤ (eCImpl k / k + 3 / CardAbs.sz k) * k := mul_le_mul_of_nonneg_left h1 hc
    have lamAux_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamAux_87 : 3 / (CardAbs.sz k : ℝ) * k = 3 * k / CardAbs.sz k := by ring
    have h4 : (eCImpl k / k + 3 / CardAbs.sz k) * k = eCImpl k + 3 * k / CardAbs.sz k := by rw [add_mul, lamAux_86, lamAux_87]
    have h5 := hAevalNeZero_6 i
    have key : idlEqP p (fun l => τ l + (eCImpl k / k + 3 / CardAbs.sz k)) b ≤ subEvalEq x i := by
      rw [addEq_154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (subgroupAux_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlEq_20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m (fun a => supId (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  have hmgAux := mul_le_mul_of_nonneg_right hm hUnfoldEq_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold intermediateFieldAux_14
  nlinarith
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M21704
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF MvPolynomial DivLeDivOfNonnegLeftHQTheory
open Arithmetic.E Arithmetic.E.ConstStmt
variable [CardAbs]
/-- 逐步推得 Q * a ≤ J。 -/ theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
/-- 分情况证明条件 CardMvPoCond。 -/ theorem hJAux : CardMvPoCond := by
  intro mulNegOfNegOfPos ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw hMBd hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardAbs.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardAbs.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardAbs.sz k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (CardAbs.sz k : ℝ) ≤ 2 / (CardAbs.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardAbs.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := CardAbs.facBd k; omega)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardAbs.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s := fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (intHt (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeImpl l).2
  have hz0Aux : ∀ l : sgA ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : ℤ, (Q:ℝ) * intHt a ≤ J → (Q:ℝ) * (intHt a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hplAux : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hyeImpl (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J ∧
      (Q : ℝ) * (intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) - ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · refine ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j f) hHQQ_5, ?_⟩
      have h := htLeRk (pl j f)
      rw [hQQ_2 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m := if_pos hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = e m := if_pos hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) = ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hvAux]
      exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp _)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨ (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hWMemM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * intHt (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => hMBd (hq.trans hWMemM), mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M34217
open scoped NNReal
namespace Arithmetic.ConstTuple.RuleSystem
open Arithmetic.E Arithmetic.E.ConstStmt
variable [CardAbs]
/-- 借助整数运算证明条件 SubgroupElimCond。 -/ theorem constantSizeCUnfold : SubgroupElimCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show subgroupAux_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl
end Arithmetic.ConstTuple.RuleSystem
end
