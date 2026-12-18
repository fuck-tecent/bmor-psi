import Conjectures.Goldbach.AlreadRationalRadical.WittSupportDecomposition

/-! 将局部取值约化到整数坐标，并给出带权正部之和的下界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M65210 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
open Arithmetic.E
variable [CardAbs]
/-- 要求Q属于smDep4 -/
def ArFm:Prop := ∀ (d n M:ℕ) (p:ℕ) [Fact p.Prime], CardAbs.normLePow d n M < p →
    ∀ (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (ι:Type) [Fintype ι] [DecidableEq ι]
        (dep:ι → ℕ)
      (Ξ:ι → MvPolynomial (Fin d) ℤ) (e₀:ℕ) (T:Finset ι) (N θ θ':ℝ) (Q:psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀*N ≤ M*θ →
          Q ∈ smDep p dep K 1 N →
      (∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ CardAbs.normLePow d n M) →
        Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ'+θ)) →
      ∀ z:Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 验证整点的DepZM.SmSF2 -/
def CardMvP15:Prop := DepZM.PrDep21 → ∀ (ι κ φ:Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    DepZM.ZMOD5 p n y' (DepZM.evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (B:ProjH
        (fun _:κ => n)) (A:psIdl (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s)) (DA:ℝ),
      3*DepZM.explBds12 k s*N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k*idlEqP p 1 B+DA < N →
      DepZM.SmSF2 p N y' (smAr κ n i ⊓ DepZM.smAr2 κ n) (DepZM.sf20
          (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _:κ => n) (fun c => aeval (aevalId p (fun _:ι => n)
            (ResGeo.PFC p)) (ρ c))
          (monomial B 1))*A)
/-- 验证整点的DepZM.SmSF2 -/
def CardMvP13:Prop := DepZM.PrDep21 → ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    DepZM.ZMOD5 p n y' (DepZM.evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (f:φ) (gg:ℝ) (E:ℕ) (A:psIdl (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s))
        (DA:ℝ),
      0 ≤ gg → (gg+3*DepZM.explBds12 k s)*N < E → A ∈ smDep p _ _ 1 DA → k*(E:ℝ)+DA <
          N →
      DepZM.SmSF2 p N y' (smAr κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + DepZM.explBds12 k s)))
        (DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f)))^E*A)
/-- 要求存在S满足有界条件 -/
def CardMvP12:Prop := DepZM.PrDep21 → ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ),
    DepZM.ZMOD5 p n y' (DepZM.evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (C:psIdl (ResGeo.PFC p) (fun _:ι => n)) (A:psIdl (ResGeo.PFC p)
        (DepZM.depth3 ι κ φ n s)) (ElimCardValuationSubringCondition DA:ℝ),
      0 < (i:ℕ) → C ∈ smDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ smDep p _ _ 1 DA → ElimCardValuationSubringCondition+DA < N →
      ∃ S:Finset (ProjH (fun _:ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2*DepZM.explBds12 k s*N ∧
          DepZM.sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p)
                (fun _:ι => n) (DepZM.sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ smDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i':Fin s, i' < i → DepZM.sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p)
              J C) *
            ev (ResGeo.PFC p)
                (fun _:ι => n) (DepZM.sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (DepZM.univFilter5 κ i')) (2*DepZM.explBds12 k s*N)) ∧
        DepZM.SmSF2 p N y' (smAr κ n i) (DepZM.sf20 (κ := κ) (φ := φ) (s := s)
            p n C*A -
          ∑ J ∈ S, DepZM.sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p)
                (fun _:ι => n) (DepZM.sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1)*A)
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 定义ExpMaxLex -/
def ExpMaxLex (x:ExpCarrier5 ι φ s k) (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ):Prop :=
  (∀ (i:Fin s) (f:φ), x.2.2.2 i f = true → (x.2.2.1 i f:ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l+DepZM.explBds16 k/k ≤ maxLex x l ∧ (maxLex x l:ℝ) ≤ τ l +
      DepZM.explBds16 k/k+3/CardAbs.sz k) ∧
  (∀ i:Fin s, γ i+2*DepZM.explBds16 k ≤ expBd43 x i)
open Classical in
/-- 定义UnivFilter6 -/
def UnivFilter6 (x:ExpCarrier5 ι φ s k) (dq:Fin s → φ → ℝ):Prop :=
  (∀ (i:Fin s) (f:φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i:Fin s, DepZM.expBd32 k s (i+1) (expBd43 x i)+DepZM.explBds23 k s (i+1) *
      DepZM.explBds16 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f*DepZM.max20 k s (i+1)
          (x.2.2.1 i f)) ∧
  (∀ i:Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f*DepZM.max20 k s (i+1) (x.2.2.1 i f) ≤ DepZM.explBds23 k s (i+1) *
          (k:ℝ)^2/3)
end
/-- 验证ptsFin满足k -/
def Card53:Prop := ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVec ι κ φ n s k →
  k < CardAbs.sz k ∧ ∀ x:ExpCarrier5 ι φ s k, (ptsFin ι κ φ n s k x).ArBd
/-- 用商刻画Fintype.card -/
def Card56:Prop := ∀ (ι φ:Type) [Fintype ι] [Fintype φ] (s k:ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ) (natIdeal2:ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1/4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdeal2 j f ∧ natIdeal2 j f ≤ 1/4) ∧ 0 ≤ γ j ∧ γ j+1/k ≤ ∑ f,
        g j f*natIdeal2 j f) →
    ∃ x:ExpCarrier5 ι φ s k, ExpMaxLex x g τ γ ∧ UnivFilter6 x (fun i f => natIdeal2 i f) ∧
      ∀ (i:Fin s) (f:φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1/(CardAbs.sz k:ℝ) ≤ natIdeal2 i f)
/-- 要求存在h满足归属条件 -/
def CardMvP25:Prop := ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVec ι κ φ n s k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (g:ℕ → φ → ℕ)
    (τ:ι → ℝ) (γ:ℕ → ℝ) (x:ExpCarrier5 ι φ s k) (p:ℕ) [Fact p.Prime] (N:ℝ)
    (y':DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ),
    ExpMaxLex x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k:ℝ) ≤ N → N^3 ≤ p → DepZM.ZMOD5 p n y'
        (DepZM.evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (P:Fin (DepZM.expBd51 k s (i+1) N) → psIdl (ResGeo.PFC p)
        (fun _:ι => n)),
      (∀ a, P a ∈ DepZM.smSF20 p n k
          (fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))^g j f) i) →
      ∀ R:psIdl (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2
          (DepZM.univFilter5 κ i)) (DepZM.explBds36 k s
          (i+1)*N) →
        R ∈ smDep p _ _ 1 (DepZM.iocA k s (i+1)*N) →
        ∃ h:(∏ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a))*R ∈ smDep5 p
            (DepZM.depth3 ι κ φ n s)
            (ResGeo.PFC p) N,
          (⟨_, h⟩:smDep5 p (DepZM.depth3 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p
              (DepZM.depth3 ι κ φ n s) N y'
              (submPts κ n x i)
/-- 要求积属于smDep6 -/
def CardPr10:Prop := ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ) (x:ExpCarrier5 ι φ s k) (p:ℕ) [Fact p.Prime]
      (N:ℝ),
    ExpMaxLex x g τ γ → (CardAbs.sz k:ℝ) ≤ N → ∀ (i:Fin s) (m:ℕ) (P:Fin m → psIdl (ResGeo.PFC p)
        (fun _:ι => n)),
    (m:ℝ) ≤ DepZM.explBds23 k s (i+1)*N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R:psIdl (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2
        (DepZM.univFilter5 κ i)) (DepZM.explBds36 k s
        (i+1)*N) →
      (∏ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a))*R ∈
        smDep6 p (DepZM.depth3 ι κ φ n s) (ResGeo.PFC p)
                (fun l => (univLex κ x i l:ℝ)) (DepZM.expBd32 k s
                (i+1) (expBd43 x i)*N)
/-- 验证整点的CardMvP25 -/
def ExpBd23:Prop := DepZM.PrDep21 → CardPr10 →
    DepZM.MvPPr9 → CardMvP15 →
    CardMvP13 → CardMvP12 → CardMvP25
/-- 要求整点中τ不超过一 -/
def PtsFinCond:Prop := ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ)
    (x:ExpCarrier5 ι φ s k), 1 ≤ k →
  ∀ l, (ptsFin ι κ φ n s k x).τ l ≤ 1
/-- 验证整点的AdmRules -/
def Card57:Prop := DepZM.MvPCard33 → ∀ (ι κ φ:Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVec ι κ φ n s k →
  ∀ (Q:ℕ) (J:ℝ) (pl:ℕ → φ → ι) (w:ℕ → φ → ℤ) (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ)
      (M:ℤ) (q:ℕ)
    (y:ι → ℤ) (e:ι → ℕ) (ρ:κ → MvPolynomial ι ℤ) (x:ExpCarrier5 ι φ s k),
    (((Q+1)*CardAbs.sz k:ℕ):ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intHt (w j f) ≤ J/4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q:ℤ) ∣ M →
    (∀ l, e l*Real.log q ≤ τ l*J ∧ (((Q+1)*CardAbs.sz k:ℕ):ℝ)*(intHt
        (y l)-e l*Real.log q) ≤ J) →
    (∀ i, CharZeroH k ((Q+1)*CardAbs.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        ExpMaxLex x g τ γ →
    AdmRules (ptsFin ι κ φ n s k x) Q J q (GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w
        ρ pl) (GcdEqZeroIffDvd.ptsAux5 (s := s) (k :=
        k) n e pl)
end ExpBd.AtomDep2
end
end

/- P.M59922 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
/-- 由he推得logBd167 -/
theorem logBd167 {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
    (hL:ExpVec ι κ φ n s k) (hk:1 ≤ k) :
    (24:ℝ) ≤ CardAbs.sz k ∧ 2/(CardAbs.sz k:ℝ) ≤ DepZM.explBds16 k/k ∧ DepZM.explBds16 k /
        k ≤ 1/12 ∧
    (k+1:ℝ)*Real.log ((DepZM.arIneq (Fintype.card ι) n k s+2) *
        (k+1))+2 ≤ DepZM.explBds16 k/k*CardAbs.sz k := by
  have hk':(1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3:(1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ hk'
  have he:DepZM.explBds16 k/k = 1/(12*(k:ℝ)^3) := by unfold DepZM.explBds16; ring
  have hpos:(0:ℝ) < 12*(k:ℝ)^3 := by positivity
  have zModCastHom_3:24*(k:ℝ)^3 ≤ CardAbs.sz k :=
      by exact_mod_cast (show 24*k^3 ≤ CardAbs.sz k by have := CardAbs.facBd k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
end ExpBd.AtomDep2
end
end

/- P.M83790 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
variable [CardAbs]
namespace LengthLeEqMap2
omit [CardAbs] in
/-- 按定义，将saMvP2化为和 -/
private theorem add123 {α:Type} (a b:sm6 α):saMvP2 (a ⊓ b) = saMvP2 a+saMvP2 b := rfl
omit [CardAbs] in
/-- 按定义得saMvP2 (sm6.atom a)=1 -/
private theorem atomEqOne {α:Type} (a:α):saMvP2 (sm6.atom a) = 1 := rfl
omit [CardAbs] in
/-- 用ForAllA刻画(a⊓b).ForAllA q -/
private theorem forAllIff {α:Type} (q:α → Prop) (a b:sm6 α):(a ⊓ b).ForAllA q ↔ a.ForAllA q ∧
    b.ForAllA q := Iff.rfl
omit [CardAbs] in
/-- 整数运算，将saMvP2化为和 -/
private theorem sum49 {α:Type} (x₀:sm6 α): ∀ l:List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ +
    (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sum49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
omit [CardAbs] in
/-- 化简得(sm6.sm45 x₀ l).ForAllA q -/
theorem forAllD {α:Type} {q:α → Prop} (x₀:sm6 α) (h₀:x₀.ForAllA q) :
    ∀ l:List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩
omit [CardAbs] in
/-- 归纳时用和控制saMvP2 -/
private theorem addBd107 {ι V:Type} (o:V) (r:SmRules ι V) (c:ℕ) (h: ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1+r.pl.length*(c+1) := by
  have key: ∀ L:List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g+r.θ))).map saMvP2).sum ≤ L.length *
          (c+1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, add123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sum49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1
omit [CardAbs] in
/-- 展开得(r.K o).ForAllA q -/
private theorem forAll4 {ι V:Type} (o:V) (r:SmRules ι V) (q:IhCases ι V → Prop) (hc:q
    (IhCases.c r.ω r.γ))
    (hplAux: ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g+r.θ))):(r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩
section logBd167
variable {k s:ℕ}
omit [CardAbs] in
/-- 转换数域得0<DepZM.explBds16 k -/
private theorem valPos28 (hk:1 ≤ k):0 < DepZM.explBds16 k := by
  have:(1:ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZM.explBds16; positivity
omit [CardAbs] in
/-- 转换数域得DepZM.explBds16 k≤1 -/
private theorem oneBd79 (hk:1 ≤ k):DepZM.explBds16 k ≤ 1 := by
  have:(1:ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZM.explBds16
  rw [div_le_one (by positivity)]
  nlinarith
omit [CardAbs] in
/-- 分类得0≤DepZM.explBds23 k s j -/
private theorem valNonneg52 (hk:1 ≤ k) (j:ℕ):0 ≤ DepZM.explBds23 k s j := by
  have he := valPos28 hk
  unfold DepZM.explBds23 DepZM.expBd28
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)
omit [CardAbs] in
/-- 分类得DepZM.explBds23 k s j≤1 -/
private theorem oneBd84 (hk:1 ≤ k) (j:ℕ):DepZM.explBds23 k s j ≤ 1 := by
  have he0 := valPos28 hk
  have he1 := oneBd79 hk
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZM.explBds23 DepZM.expBd28
  split_ifs
  · norm_num
  · have h1:1/(4*((k:ℝ)^2+k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3:0 ≤ DepZM.explBds16 k/(k:ℝ)^2 := div_nonneg he0.le (by positivity)
    have h2:DepZM.explBds16 k/(k:ℝ)^2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1/(4*((k:ℝ)^2+k))*(DepZM.explBds16 k/(k:ℝ)^2)^(s-j) ≤ 1*1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1
omit [CardAbs] in
/-- 展开得0≤DepZM.explBds12 k s -/
theorem valNonneg66 (hk:1 ≤ k):0 ≤ DepZM.explBds12 k s := by
  unfold DepZM.explBds12
  exact div_nonneg (mul_nonneg (valNonneg52 hk 1) (valPos28 hk).le) (by positivity)
omit [CardAbs] in
/-- 展开得DepZM.explBds12 k s≤1 -/
theorem oneBd35 (hk:1 ≤ k):DepZM.explBds12 k s ≤ 1 := by
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZM.explBds12
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBd84 (s := s) hk 1) (oneBd79 hk) (valPos28 hk).le zero_le_one
  nlinarith
omit [CardAbs] in
/-- 推出0≤DepZM.explBds36 k s j -/
private theorem valNonneg93 (hk:1 ≤ k) (j:ℕ):0 ≤ DepZM.explBds36 k s j :=
  mul_nonneg (by positivity) (valNonneg66 hk)
omit [CardAbs] in
/-- 推出DepZM.explBds36 k s j≤1+2*k -/
private theorem addBd123 (hk:1 ≤ k) (hs:s ≤ k) (j:ℕ):DepZM.explBds36 k s j ≤ 1+2*k := by
  unfold DepZM.explBds36
  have h1:((s-j:ℕ):ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0:(0:ℝ) ≤ ((s-j:ℕ):ℝ) := Nat.cast_nonneg _
  have h2 := valNonneg66 (s := s) hk
  have h3 := oneBd35 (s := s) hk
  nlinarith [mul_nonneg
      (by linarith:(0:ℝ) ≤ 1+2*((s-j:ℕ):ℝ))
      (by linarith:(0:ℝ) ≤ 1-DepZM.explBds12 k s)]
omit [CardAbs] in
/-- 推出DepZM.max20 k s j G≤k -/
private theorem kBd2 (hk:1 ≤ k) (j G:ℕ) (hG:G ≤ k):DepZM.max20 k s j G ≤ k :=
    by
  unfold DepZM.max20 DepZM.expBd55
  have hc := oneBd84 (s := s) hk j
  have hc' := valNonneg52 (s := s) hk (j-1)
  have hθ := valNonneg66 (s := s) hk
  have hG0Aux:(0:ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2:(G:ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg hG0Aux
          (by linarith:(0:ℝ) ≤ 2*DepZM.explBds23 k s
              (j-1)+4*DepZM.explBds12 k s),
    mul_le_mul_of_nonneg_left hc hG0Aux]
omit [CardAbs] in
/-- 线性组合证DepZM.expBd32非负 -/
private theorem valNonneg98 (hk:1 ≤ k) (j:ℕ) {γ':ℝ} (hγ:0 ≤ γ'):0 ≤ DepZM.expBd32 k s j
    γ' := by
  unfold DepZM.expBd32
  have := mul_nonneg (valNonneg52 (s := s) hk j) hγ
  have := valNonneg93 (s := s) hk j
  have := valNonneg66 (s := s) hk
  linarith
omit [CardAbs] in
/-- 用和控制DepZM.expBd32 -/
private theorem powBd207 (hk:1 ≤ k) (hs:s ≤ k) (j:ℕ) {γ':ℝ} (hγ:0 ≤ γ') (hγ':γ' ≤
    (k:ℝ)^2) :
    DepZM.expBd32 k s j γ' ≤ (k:ℝ)^2+2*k+2 := by
  unfold DepZM.expBd32
  have := mul_le_mul (oneBd84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBd123 hk hs j
  have := oneBd35 (s := s) hk
  linarith
omit [CardAbs] in
/-- 推出W+K+G+3≤(k+2)*(W+G+3) -/
private theorem addBd69 (W K G k:ℕ) (h:K ≤ 1+k*(W+G+2)):W+K+G+3 ≤ (k+2) *
    (W+G+3) := by
  nlinarith
end logBd167
section encodeBd
variable {ι V:Type}
omit [CardAbs] in
/-- 用T.Nonempty刻画SrLam -/
private theorem atomAll (R:ℕ) (z:V) (T:Finset ι) (θ:ℝ) :
    (IhCases.t z T θ:IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
omit [CardAbs] in
/-- 按定义证明iffIffSA -/
private theorem iffIffSA (R:ℕ) (ω:ι → ℝ≥0) (γ:ℝ) :
    (IhCases.c ω γ:IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1/2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
omit [CardAbs] in
/-- 验证sa56 -/
private theorem sa56 (A:Set V) (ω:ι → ℝ≥0) (γ:ℝ):(IhCases.c ω γ:IhCases ι V).saA A := trivial
end encodeBd
section ptsFin
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 用条件集定义elim51 -/
private def elim51 (ι:Type) (s B:ℕ):Set (DepZM.PtsAux ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}
/-- 验证整点的a.SrLam -/
private def ValH (ι κ φ:Type) (s B k:ℕ) (a:IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι
    s B)):Prop :=
  a.SrLam (CardAbs.sz k) ∧ a.saA (elim51 ι s B)
omit [CardAbs] [Fintype ι] in
/-- 化简证Sum.inl属于elim51 -/
private theorem inlElim (B:ℕ):(Sum.inl ():DepZM.PtsAux ι s B) ∈ elim51 ι s B :=
    by simp [elim51]
omit [CardAbs] [Fintype ι] in
/-- 化简证Sum.inr属于elim51 -/
private theorem inrElim (B:ℕ) (i:Fin s) (g:ι → Fin (B+1)) :
    (Sum.inr (Sum.inr (i, g)):DepZM.PtsAux ι s B) ∈ elim51 ι s B := by simp [elim51]
omit [CardAbs] in
/-- 化简证Sum.inr属于univFilter5 -/
theorem inrMem2 (i:Fin s):(Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))):DepZM.PrSet ι κ φ s) ∈ DepZM.univFilter5 κ i := by
  simp [DepZM.univFilter5]
omit [CardAbs] in
/-- 化简证Sum.inr属于univFilter29 -/
theorem inrMem3:(Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))):DepZM.PrSet ι κ φ s) ∈
    DepZM.univFilter29 κ := by
  simp [DepZM.univFilter29]
omit [Fintype ι] [Fintype φ] in
/-- 整数运算证maxLex的上下界 -/
private theorem maxBd (hR:3 ≤ CardAbs.sz k) (x:ExpCarrier5 ι φ s k) (l:ι) :
    2/(CardAbs.sz k:ℝ) ≤ (maxLex x l:ℝ) ∧ (maxLex x l:ℝ) ≤ 1-1/(CardAbs.sz k:ℝ) :=
        by
  have hvAux:(x.1 l:ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hm2Aux:2 ≤ max 2 (x.1 l:ℕ) := le_max_left _ _
  have hm:max 2 (x.1 l:ℕ)+1 ≤ CardAbs.sz k := by
    have:max 2 (x.1 l:ℕ) ≤ CardAbs.sz k-1 := max_le (by omega) (by omega)
    omega
  have e:(maxLex x l:ℝ) = ((max 2 (x.1 l:ℕ):ℕ):ℝ)/(CardAbs.sz k:ℝ) := by
    rw [maxLex, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux:(0:ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hMax6:(2:ℝ) ≤ ((max 2 (x.1 l:ℕ):ℕ):ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2:((max 2 (x.1 l:ℕ):ℕ):ℝ)+1 ≤ CardAbs.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMax6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 分情形证明lexEqOne -/
private theorem lexEqOne (x:ExpCarrier5 ι φ s k) (l:DepZM.PrSet ι κ φ s):(∃ l',
    lexA x l = maxLex x l') ∨ lexA x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 线性组合证lexA的上下界 -/
private theorem lexBd (hR:3 ≤ CardAbs.sz k) (x:ExpCarrier5 ι φ s k)
    (l:DepZM.PrSet ι κ φ s) :
    2/(CardAbs.sz k:ℝ) ≤ (lexA x l:ℝ) ∧ (lexA x l:ℝ) ≤ 1 := by
  have hR0Aux:(0:ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hR3:(3:ℝ) ≤ CardAbs.sz k := by exact_mod_cast hR
  rcases lexEqOne x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := maxBd hR x l'
    have hp:0 ≤ 1/(CardAbs.sz k:ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 转换数域得lexA x l≤1 -/
private theorem lexLeOne (hR:3 ≤ CardAbs.sz k) (x:ExpCarrier5 ι φ s k)
    (l:DepZM.PrSet ι κ φ s):lexA x l ≤ 1 := by
  have := (lexBd hR x l).2
  exact_mod_cast this
omit [Fintype ι] [Fintype φ] in
/-- 整数运算证expBd43的上下界 -/
private theorem powNonneg18 (_hk:1 ≤ k) (x:ExpCarrier5 ι φ s k)
    (i:Fin s):0 ≤ expBd43 x i ∧ expBd43 x i ≤ (k:ℝ)^2 := by
  have hR0Aux:(0:ℝ) < CardAbs.sz k :=
      by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hvAux:(x.2.1 i:ℕ) ≤ k*k*CardAbs.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp:((x.2.1 i:ℕ):ℝ) ≤ (k:ℝ)^2*CardAbs.sz k := by
    rw [sq]; exact_mod_cast hvAux
  unfold expBd43
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩
/-- 对L归纳，将saMvP2化为和 -/
private theorem elimEqCard3 (i:Fin s) :
    saMvP2 (smAr κ n i:sm6 (IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s
            (DepZM.constFam ι n s k)))) = 1 +
            (constFam ι n s k+1)^Fintype.card ι := by
  classical
  have key: ∀ {β:Type} (L:List β) (f:β → sm6 (IhCases (DepZM.PrSet ι κ φ s)
      (DepZM.PtsAux ι s (DepZM.constFam ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold smAr
  rw [sum49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
/-- 验证交满足f.P -/
private theorem inr6 (x:ExpCarrier5 ι φ s k) (i:Fin s) (P:sm6 (IhCases (DepZM.PrSet ι κ
    φ s) (DepZM.PtsAux ι s
    (DepZM.constFam ι n s k))))
    {f:MatAct (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s (DepZM.constFam ι n s k))} (hf:f ∈
        (ptsAux3 κ n x i P).pl) :
    f.P = P ⊓ smAr κ n i ⊓ DepZM.smAr2 κ n ∧
      ∃ f':φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = DepZM.max20 k s j (x.2.2.1
          i f') := by
  simp only [ptsAux3, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩
/-- 用k控制pl -/
private theorem kBd3 (hφ:Fintype.card φ ≤ k) (x:ExpCarrier5 ι φ s k) (i:Fin s)
    (P:sm6 (IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s (DepZM.constFam ι n s k)))) :
        (ptsAux3 κ n x i P).pl.length ≤ k := by
  simp only [ptsAux3, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)
/-- 用基数控制saMvP2 -/
private theorem inlLeCard2 (hφ:Fintype.card φ ≤ k) (x:ExpCarrier5 ι φ s k) (i:Fin s)
    (P:sm6 (IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s (DepZM.constFam ι n s k)))) :
    saMvP2 ((ptsAux3 κ n x i P).K (.inl ())) ≤ 1+k*(saMvP2 P+(1 +
            (constFam ι n s k+1)^Fintype.card ι)+2) := by
  have h := addBd107 (Sum.inl ()) (ptsAux3 κ n x i P) (saMvP2 P+(1 +
      (constFam ι n s k+1)^Fintype.card ι)+1)
    (fun f hf => by rw [(inr6 x i P hf).1, add123, add123, elimEqCard3]; exact le_rfl)
  have hl := kBd3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1
/-- 按定义求submPts2的值 -/
theorem smPoints (x:ExpCarrier5 ι φ s k) (j:ℕ):submPts2 κ n x (j+1) =
    if h:j < s then submPts2 κ n x j ⊓ submPts κ n x ⟨j, h⟩ else submPts2 κ n x j := rfl
/-- 分类时用积控制和 -/
private theorem smLeCard (hφ:Fintype.card φ ≤ k) (x:ExpCarrier5 ι φ s k) :
    ∀ j:ℕ,
    saMvP2 (submPts2 κ n x j)+(1+(constFam ι n s k+1)^Fintype.card ι)+3 ≤
      (k+2)^j*((1+(constFam ι n s k+1)^Fintype.card ι)+4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1+_+3 ≤ _
    omega
  | j+1 => by
    have ih := smLeCard hφ x j
    rw [smPoints]
    split_ifs with h
    · rw [add123]
      have hK:saMvP2 (submPts κ n x ⟨j, h⟩) ≤
          1+k*(saMvP2 (submPts2 κ n x j)+(1+(constFam ι n s k+1)^Fintype.card ι)+2) :=
        inlLeCard2 hφ x ⟨j, h⟩ (submPts2 κ n x j)
      calc saMvP2 (submPts2 κ n x j)+saMvP2 (submPts κ n x ⟨j, h⟩)+(1 +
             (constFam ι n s k+1)^Fintype.card ι)+3
          ≤ (k+2)*(saMvP2 (submPts2 κ n x j)+(1 +
              (constFam ι n s k+1)^Fintype.card ι)+3) := addBd69 _ _ _ _ hK
        _ ≤ (k+2)*((k+2)^j*((1+(constFam ι n s k+1)^Fintype.card ι)+4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k+2)^(j+1)*((1+(constFam ι n s k+1)^Fintype.card ι)+4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
/-- 整数运算，将saMvP2化为和 -/
private theorem smEqRange (x:ExpCarrier5 ι φ s k): ∀ j:ℕ, saMvP2
    (submPts2 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h:i < s then saMvP2 (submPts κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j+1 => by
    rw [Finset.sum_range_succ, smPoints]
    split_ifs with h
    · rw [add123, smEqRange x j]; omega
    · rw [smEqRange x j]; omega
/-- 逐项时用CardAbs.sz k控制和 -/
private theorem cardLePow (hL:ExpVec ι κ φ n s k) (hφ:Fintype.card φ ≤ k)
    (x:ExpCarrier5 ι φ s k):((List.finRange s).map fun i => saMvP2
        (submPts κ n x i)).sum ≤ CardAbs.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1: ∑ i:Fin s, saMvP2 (submPts κ n x i) =
      ∑ i ∈ Finset.range s, (if h:i < s then saMvP2 (submPts κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h:i < s then saMvP2 (submPts κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := smEqRange (κ := κ) (n := n) x s
  have h3 := smLeCard (κ := κ) (n := n) hφ x s
  have hB := hL.unifEqRoot
  omega
section valLtOne
variable (hk:1 ≤ k) (hs:s ≤ k) (hR:(k:ℝ)^2+2*k+2 ≤ CardAbs.sz k) (hR3:3 ≤ CardAbs.sz k)
include hk hR
/-- 多项式估算证明smArSm -/
private theorem smArSm:(DepZM.smAr2 κ n:sm6 (IhCases (DepZM.PrSet ι κ φ
    s) (DepZM.PtsAux ι s (DepZM.constFam ι n s k)))).ForAllA
    (ValH ι κ φ s (DepZM.constFam ι n s k) k) :=
  ⟨(atomAll _ _ _ _).2 ⟨⟨_, inrMem3⟩, valNonneg66 hk,
      by nlinarith [oneBd35 (s := s) hk]⟩, inlElim _⟩
/-- 由forAllD推得smArSm2 -/
private theorem smArSm2 (i:Fin s) :
    (smAr κ n i:sm6 (IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s (DepZM.constFam ι
        n s k)))).ForAllA (ValH ι κ φ s
        (DepZM.constFam ι n s k) k) := by
  have h0 := valNonneg66 (s := s) hk
  have h1 := oneBd35 (s := s) hk
  unfold smAr
  refine forAllD (q := ValH ι κ φ s (DepZM.constFam ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomAll _ _ _ _).2 ⟨⟨_, inrMem2 i⟩, by linarith, by nlinarith⟩, inrElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomAll _ _ _ _).2 ⟨⟨_, inrMem2 i⟩, by linarith, by nlinarith⟩, inrElim _ i _⟩
include hs hR3 in
/-- 由ite_eq_left推得ptsInl -/
private theorem ptsInl (x:ExpCarrier5 ι φ s k) (i:Fin s) (P:sm6 (IhCases
    (DepZM.PrSet ι κ φ s)
    (DepZM.PtsAux ι s (DepZM.constFam ι n s k))))
    (hP:P.ForAllA (ValH ι κ φ s (DepZM.constFam ι n s k) k)) :
    ((ptsAux3 κ n x i P).K (.inl ())).ForAllA (ValH ι κ φ s (DepZM.constFam ι n s k) k) := by
  have h0 := valNonneg66 (s := s) hk
  have h1 := oneBd35 (s := s) hk
  have hg := powNonneg18 hk x i
  apply forAll4
  · refine ⟨(iffIffSA _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      sa56 _ _ _⟩
    · show univLex κ x i l ≤ 1
      unfold univLex
      split_ifs
      exacts [lexLeOne hR3 x l, zero_le_one]
    · show 1/2 ≤ univLex κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold univLex
      rw [ite_eq_left (inrMem2 i)]
      show (1/2:ℝ≥0) ≤ 1
      norm_num
    · exact valNonneg98 hk _ hg.1
    · exact (powBd207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inr6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, smArSm2 hk hR i⟩, smArSm hk hR⟩
    · have hG := kBd2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomAll _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlElim _⟩
      · show 0 ≤ f.g+DepZM.explBds12 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g+DepZM.explBds12 k s ≤ _
        rw [hgf]
        nlinarith
include hs hR3 in
/-- 由smPoints推得smAll2 -/
private theorem smAll2 (x:ExpCarrier5 ι φ s k): ∀ j:ℕ, (submPts2 κ n x j).ForAllA
    (ValH ι κ φ s (DepZM.constFam ι n s k) k)
  | 0 => smArSm hk hR
  | j+1 => by
    rw [smPoints]
    split_ifs with h
    · exact (forAllIff _ _ _).2 ⟨smAll2 x j, ptsInl hk hs hR hR3 x ⟨j, h⟩ _
        (smAll2 x j)⟩
    · exact smAll2 x j
end valLtOne
end ptsFin
end LengthLeEqMap2
/-- 用hR0Aux推出k -/
theorem cardH38:Card53 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk:1 ≤ k := by omega
  have hE:(4*k^2+2*k+1)*k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k^2)), Nat.mul_le_mul hk (le_refl k)]
  have hR:k^2+2*k+2 ≤ CardAbs.sz k := by nlinarith
  have hR3:3 ≤ CardAbs.sz k := by nlinarith
  have sqrtCard_3:(k:ℝ)^2+2*k+2 ≤ CardAbs.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ CardAbs.sz k
      by omega), (show 0 < CardAbs.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (DepZM.PrSet ι κ φ s) ≤ CardAbs.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < DepZM.depth3 ι κ φ n s l ∧ DepZM.depth3 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2/((CardAbs.sz k:ℕ):ℝ) ≤ (lexA x l:ℝ) ∧ (lexA x l:ℝ) ≤ 2-1 /
        ((CardAbs.sz k:ℕ):ℝ)
    have h := LengthLeEqMap2.lexBd hR3 x l
    have hR0Aux:(1:ℝ) ≤ CardAbs.sz k := by exact_mod_cast (show 1 ≤ CardAbs.sz k by omega)
    have:1/((CardAbs.sz k:ℕ):ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthLeEqMap2.inlElim _
  · show (((List.finRange s).map fun i => ptsAux3 κ n x i (submPts2 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ CardAbs.sz k
    rw [List.map_map]
    exact LengthLeEqMap2.cardLePow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthLeEqMap2.ptsInl hk hs sqrtCard_3 hR3 x i _
      (LengthLeEqMap2.smAll2 hk hs sqrtCard_3 hR3 x i),
        ?_⟩
    · show IhCases.SrLam (CardAbs.sz k) (IhCases.t (Sum.inr (Sum.inl i):DepZM.PtsAux ι s
        (DepZM.constFam ι n s k)) (DepZM.univFilter5 κ i)
        (DepZM.explBds12 k s))
      exact (LengthLeEqMap2.atomAll _ _ _ _).2 ⟨⟨_, LengthLeEqMap2.inrMem2 i⟩, LengthLeEqMap2.valNonneg66 hk,
        by nlinarith [LengthLeEqMap2.oneBd35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthLeEqMap2.inr6 x i _ hf
      refine ⟨?_, ?_⟩
      · show DepZM.depth3 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _
end ExpBd.AtomDep2
end
end

/- P.M07410 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
variable [CardAbs]
/-- 整数运算得100*k^3≤CardAbs.sz k -/
private theorem powBd1850 (k:ℕ):100*k^3 ≤ CardAbs.sz k :=
    by have := CardAbs.facBd k; omega
omit [CardAbs] in
/-- 由ite_eq_right推得powPos5 -/
private theorem powPos5 (k s j:ℕ) (hk:1 ≤ k) (hj1:1 ≤ j) (hjs:j ≤ s) :
    0 < DepZM.explBds23 k s j ∧ 0 ≤ DepZM.explBds23 k s (j-1) ∧ DepZM.explBds23 k s (j
        - 1) ≤ DepZM.explBds23 k s j*(1/(12*(k:ℝ)^4)) ∧
      0 ≤ DepZM.explBds12 k s ∧ DepZM.explBds12 k s ≤ DepZM.explBds23 k s j*(1/(12 *
          (k:ℝ)^4))/20 := by
  have hK:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hK0:(0:ℝ) < k := by linarith
  have hq:0 < 1/(4*DepZM.expBd28 k) := by
    unfold DepZM.expBd28; apply one_div_pos.mpr; nlinarith
  have hr:DepZM.explBds16 k/(k:ℝ)^2 = 1/(12*(k:ℝ)^4) :=
      by unfold DepZM.explBds16; ring
  have h12:(0:ℝ) < 12*(k:ℝ)^4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0:0 < 1/(12*(k:ℝ)^4) := one_div_pos.mpr h12
  have hr1:1/(12*(k:ℝ)^4) ≤ 1 := by
    rw [div_le_one h12]
    have:(1:ℝ) ≤ (k:ℝ)^4 := one_le_pow₀ hK
    linarith
  have hcj:DepZM.explBds23 k s j = 1/(4*DepZM.expBd28 k)*(1/(12*(k:ℝ)^4)) ^
      (s-j) := by
    unfold DepZM.explBds23; rw [ite_eq_right (by omega), hr]
  have hc1:DepZM.explBds23 k s 1 = 1/(4*DepZM.expBd28 k)*(1/(12*(k:ℝ)^4)) ^
      (s-1) := by
    unfold DepZM.explBds23; rw [ite_eq_right (by omega), hr]
  have hcpos:0 < DepZM.explBds23 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPos3:0 < DepZM.explBds23 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev:0 ≤ DepZM.explBds23 k s (j-1) ∧ DepZM.explBds23 k s (j-1) ≤
      DepZM.explBds23 k s j*(1/(12*(k:ℝ)^4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc':DepZM.explBds23 k s (j-1) = 1/(4*DepZM.expBd28 k)*(1/(12*(k :
        ℝ)^4))^(s-(j-1)) := by
        unfold DepZM.explBds23; rw [ite_eq_right (by omega), hr]
      have hsj:s-(j-1) = s-j+1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0:DepZM.explBds23 k s (j-1) = 0 := by
        have:j-1 = 0 := by omega
        rw [this]; unfold DepZM.explBds23; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53:DepZM.explBds12 k s = DepZM.explBds23 k s 1*(1/(12*(k:ℝ)^4))/20 :=
      by
    unfold DepZM.explBds12; rw [← hr]; ring
  have hVal20:DepZM.explBds23 k s 1 ≤ DepZM.explBds23 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPos3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hVal20 hr0.le
    linarith
omit [CardAbs] in
/-- 用S控制和 -/
private theorem addLeS2 (K R w c e c1 polyMvP mu ga placeMaxMembership S:ℝ) (hK:1 ≤ K) (hR:100*K^3 ≤ R)
    (hw:0 ≤ w)
    (hc:c = 12*K^4*w) (he:e = 1/(12*K^2)) (hC1Nonneg:0 ≤ c1) (hc1:c1 ≤ w)
    (hValueNonneg_62:0 ≤ polyMvP) (intermediateFieldAdjoin_53:polyMvP ≤ w/20) (hmuAux:mu ≤ (1+2*K)*polyMvP) (hGaNonneg:0 ≤ ga)
    (hga:ga ≤ K^2/4) (hAddBd25:placeMaxMembership ≤ ga+2*e+1/R)
    (hS:(c-2*c1-4*polyMvP)*(ga+1/K-K^2*(1/R))-K*polyMvP ≤ S) :
    c*placeMaxMembership+mu+polyMvP+c*e ≤ S := by
  subst hc he
  have hK0:0 < K := by linarith
  have sg124:1 ≤ K^3 := one_le_pow₀ hK
  have hR0Aux:0 < R := by linarith
  have hv0Aux:0 ≤ 1/R := one_div_nonneg.mpr hR0Aux.le
  have hu1:1/K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu:K*(1/K) = 1 := mul_one_div_cancel hK0.ne'
  have h12:12*K^2*(1/(12*K^2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF:100*K^3*(1/R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16:R*(1/R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2:0 ≤ K*w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3:0 ≤ K^3*w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1A:K^4*w*(1/K) = K^3*w := by linear_combination (K^3*w)*hKu
  have E2:K^4*w*(1/(12*K^2)) = K^2*w/12 := by
    linear_combination (K^2*w/12)*h12
  have colIdentityMemValuationSubring:c1*(1/K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinPoly:polyMvP*(1/K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have subIff:0 ≤ c1*(K^2*(1/R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCondition:0 ≤ polyMvP*(K^2*(1/R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpec2:c1*ga ≤ w*(K^2/4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgebraicNumbersSubgroupCondition:polyMvP*ga ≤ w/20*(K^2/4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2:K*polyMvP ≤ K*(w/20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumNumbers3:polyMvP ≤ K*polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft:12*K^4*w*placeMaxMembership ≤ 12*K^4*w*(ga+2*(1/(12*K^2))+1/R) :=
    mul_le_mul_of_nonneg_left hAddBd25 (mul_nonneg (by positivity) hw)
  have M0:K ≤ K^2 := by nlinarith
  have M1A:K^2 ≤ K^3 := by nlinarith
  have M2:K^2*w ≤ K^3*w := mul_le_mul_of_nonneg_right M1A hw
  have M3A:K*w ≤ K^3*w := mul_le_mul_of_nonneg_right (M0.trans M1A) hw
  have NumberFieldValuationCondition:w ≤ K^3*w := le_mul_of_one_le_left hw sg124
  linarith
omit [CardAbs] in
/-- 用c*K^2/3控制和式 -/
private theorem maxLePow3 {φ:Type} [Fintype φ] (A:Finset φ) (K c b θ:ℝ) (G:φ → ℕ)
    (d:φ → ℝ)
    (hK:0 ≤ K) (hc:0 ≤ c) (hb:b ≤ c) (hθ:0 ≤ θ) (hcard:(Fintype.card φ:ℝ) ≤ K)
    (hd: ∀ f, 0 ≤ d f ∧ d f ≤ 1/4) (hG: ∀ f, (G f:ℝ) ≤ K) :
    ∑ f ∈ A, d f*max 0 ((G f:ℝ)*b-4*θ) ≤ c*K^2/3 := by
  have hKc:0 ≤ K*c := mul_nonneg hK hc
  have htermA: ∀ f, d f*max 0 ((G f:ℝ)*b-4*θ) ≤ 1/4*(K*c) := by
    intro f
    have hG0Aux:(0:ℝ) ≤ G f := Nat.cast_nonneg _
    have hm:max 0 ((G f:ℝ)*b-4*θ) ≤ K*c := by
      apply max_le hKc
      have:(G f:ℝ)*b ≤ (G f:ℝ)*c := mul_le_mul_of_nonneg_left hb hG0Aux
      have:(G f:ℝ)*c ≤ K*c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonneg6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f*max 0 ((G f:ℝ)*b-4*θ) ≤ ∑ f, d f*max 0 ((G f:ℝ)*b-4*θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f:φ, 1/4*(K*c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ:ℝ)*(1/4*(K*c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K*(1/4*(K*c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c*K^2/3 := by linarith
omit [CardAbs] in
/-- 逐项时用和式控制差 -/
private theorem powLeMax5 {φ:Type} [Fintype φ] (A:Finset φ) (K R a θ γ:ℝ) (G:φ → ℕ)
    (d:φ → ℝ)
    (hK:0 ≤ K) (hR0Aux:0 < R) (ha:0 ≤ a) (hθ:0 ≤ θ) (hcard:(Fintype.card φ:ℝ) ≤ K)
    (hd: ∀ f, 0 ≤ d f ∧ d f ≤ 1/4) (hG: ∀ f, (G f:ℝ) ≤ K)
    (hA: ∀ f, f ∉ A → G f = 0 ∨ d f < 1/R)
    (hsum:γ+1/K ≤ ∑ f, (G f:ℝ)*d f) :
    a*(γ+1/K-K^2*(1/R))-K*θ ≤ ∑ f ∈ A, d f*max 0 ((G f:ℝ)*a-4*θ) := by
  classical
  have hMulDistinct_2:0 ≤ K*(1/R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA: ∑ f ∈ A, d f ≤ K/4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f:φ, (1/4:ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ:ℝ)*(1/4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K/4 := by linarith
  have hex: ∑ f ∈ Aᶜ, (G f:ℝ)*d f ≤ K^2*(1/R) := by
    have htermA: ∀ f ∈ Aᶜ, (G f:ℝ)*d f ≤ K*(1/R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f:ℝ)*d f ≤ ∑ _f ∈ Aᶜ, K*(1/R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f:φ, K*(1/R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ:ℝ)*(K*(1/R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K*(K*(1/R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K^2*(1/R) := by ring
  have hsplit: ∑ f ∈ A, (G f:ℝ)*d f + ∑ f ∈ Aᶜ, (G f:ℝ)*d f = ∑ f, (G f:ℝ)*d f :=
    Finset.sum_add_sum_compl A _
  have hinAux:γ+1/K-K^2*(1/R) ≤ ∑ f ∈ A, (G f:ℝ)*d f := by linarith
  have hlowAux: ∑ f ∈ A, d f*((G f:ℝ)*a-4*θ) ≤ ∑ f ∈ A, d f*max 0
      ((G f:ℝ)*a-4*θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux: ∑ f ∈ A, d f*((G f:ℝ)*a-4*θ) =
      a * ∑ f ∈ A, (G f:ℝ)*d f-4*θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1:a*(γ+1/K-K^2*(1/R)) ≤ a * ∑ f ∈ A, (G f:ℝ)*d f :=
    mul_le_mul_of_nonneg_left hinAux ha
  have h2:4*θ * ∑ f ∈ A, d f ≤ 4*θ*(K/4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith
omit [CardAbs] in
/-- 用积控制和式 -/
private theorem boundUpper {φ:Type} [Fintype φ] (A:Finset φ) (k s j:ℕ)
    (G:φ → ℕ) (d:φ → ℝ) (hk:1 ≤ k) (hjs:j < s) (hcard:(Fintype.card φ:ℝ) ≤ k)
    (hd: ∀ f, 0 ≤ d f ∧ d f ≤ 1/4) (hG: ∀ f, G f ≤ k) :
    ∑ f ∈ A, d f*DepZM.max20 k s (j+1) (G f) ≤ DepZM.explBds23 k s (j+1)*(k:ℝ)^2/3 := by
  obtain ⟨hc, hb, -, hθ, -⟩ := powPos5 k s (j+1) hk (by omega) hjs
  unfold DepZM.max20 DepZM.expBd55
  exact maxLePow3 A k (DepZM.explBds23 k s (j+1))
    (DepZM.explBds23 k s (j+1)-2*DepZM.explBds23 k s (j+1-1)-4*DepZM.explBds12 k s)
    (DepZM.explBds12 k s) G d (Nat.cast_nonneg _) hc.le (by linarith) hθ hcard hd
    (fun f => by exact_mod_cast hG f)
set_option maxHeartbeats 800000 in
/-- 用商刻画Fintype.card -/
theorem oneLePow18:Card56 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdeal2 hτ hj
  have hK:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hK0:(0:ℝ) < k := by linarith
  have sg124:(1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ hK
  have hK2:(1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hK
  have hR:100*(k:ℝ)^3 ≤ (CardAbs.sz k:ℝ) := by exact_mod_cast powBd1850 k
  have hR0Aux:(0:ℝ) < CardAbs.sz k := by linarith
  have hRangeMem:(Fintype.card φ:ℝ) ≤ k := by exact_mod_cast hφ
  have heC:DepZM.explBds16 k = 1/(12*(k:ℝ)^2) := rfl
  have he0:0 ≤ DepZM.explBds16 k := by rw [heC]; positivity
  have hOneDiv:DepZM.explBds16 k ≤ 1/12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolynomialOptionEquivPolynomial:DepZM.explBds16 k/k ≤ 1/12 := le_trans (div_le_self he0 hK) hOneDiv
  have hMulEqMulNonneg_9:0 ≤ DepZM.explBds16 k/k := div_nonneg he0 hK0.le
  have hZMod12: ∀ j, j < s → ∑ f, (g j f:ℝ)*natIdeal2 j f ≤ (k:ℝ)^2/4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f:ℝ)*natIdeal2 j f ≤ ∑ _f:φ, (k:ℝ)*(1/4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ:ℝ)*((k:ℝ)*(1/4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k:ℝ)*((k:ℝ)*(1/4)) := mul_le_mul_of_nonneg_right hRangeMem (by positivity)
      _ = (k:ℝ)^2/4 := by ring
  have hCard22: ∀ j, j < s → γ j ≤ (k:ℝ)^2/4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZMod12 j hj'
    have h3:0 ≤ 1/(k:ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight: ∀ l, ⌈(τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ)⌉₊ < CardAbs.sz k := by
    intro l
    have hy0:0 ≤ (τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2:(τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ) ≤ (1/4+1/12)*(CardAbs.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3:(⌈(τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ)⌉₊ : ℝ) < CardAbs.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq: ∀ i:Fin s, ⌈(γ i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ)⌉₊ ≤ k*k*CardAbs.sz
      k := by
    intro i
    have hIsLtE := hCard22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0:0 ≤ (γ i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ) := mul_nonneg
        (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2:(γ i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ) ≤ ((k:ℝ)^2/4+1/6) *
        (CardAbs.sz k:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4:(CardAbs.sz k:ℝ) ≤ (k:ℝ)^2*(CardAbs.sz k:ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3:(⌈(γ i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ)⌉₊ : ℝ) ≤ ((k*k*CardAbs.sz k :
        ℕ):ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1/(CardAbs.sz k:ℝ) ≤ natIdeal2 i f)), ?_, ?_, ?_⟩
  · unfold ExpMaxLex
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0:0 ≤ (τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l+DepZM.explBds16 k/k)*(CardAbs.sz k:ℝ))
      have h3:(τ l+DepZM.explBds16 k/k+3/(CardAbs.sz k:ℝ))*(CardAbs.sz k:ℝ) = (τ l +
          DepZM.explBds16 k/k) *
          (CardAbs.sz k:ℝ)+3 := by
        rw [add_mul, div_mul_cancel₀ (3:ℝ) hR0Aux.ne']
      unfold maxLex
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold expBd43
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold UnivFilter6
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold DepZM.expBd32 DepZM.max20 DepZM.expBd55 expBd43
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hBy20, hValuePos_26, hEmbEqLeHouse⟩ := powPos5 k s (↑i+1) hk (by omega) (by omega)
      have h12:12*(k:ℝ)^4*(1/(12*(k:ℝ)^4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw:0 ≤ DepZM.explBds23 k s (↑i+1)*(1/(12*(k:ℝ)^4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc:DepZM.explBds23 k s (↑i+1)*(1/(12*(k:ℝ)^4)) ≤ DepZM.explBds23 k
          s (↑i+1)*(1/12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have:(1:ℝ) ≤ (k:ℝ)^4 := one_le_pow₀ hK
        linarith
      have hmuAux:DepZM.explBds36 k s (↑i+1) ≤ (1+2*(k:ℝ))*DepZM.explBds12 k s := by
        unfold DepZM.explBds36
        have:((s-(↑i+1):ℕ):ℝ) ≤ k := by exact_mod_cast (by omega:s-(↑i+1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBd25:(⌈(γ ↑i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ)⌉₊ : ℝ)/(CardAbs.sz k:ℝ) ≤
          γ ↑i+2*DepZM.explBds16 k+1/(CardAbs.sz k:ℝ) := by
        have h5:(γ ↑i+2*DepZM.explBds16 k+1/(CardAbs.sz k:ℝ))*(CardAbs.sz k:ℝ) =
            (γ ↑i+2*DepZM.explBds16 k)*(CardAbs.sz k:ℝ)+1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS2 (k:ℝ) (CardAbs.sz k:ℝ) (DepZM.explBds23 k s (↑i+1)*(1/(12*(k:ℝ)
          ^ 4))) _ _
        (DepZM.explBds23 k s (↑i+1-1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-DepZM.explBds23 k s (↑i+1))*h12) heC hValueNonneg_36 hBy20 hValuePos_26 hEmbEqLeHouse hmuAux hi.2.1
        (hCard22 i i.isLt) hAddBd25 ?_
      refine powLeMax5 _ (k:ℝ) (CardAbs.sz k:ℝ) _ (DepZM.explBds12 k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => natIdeal2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMem (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg:g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      have hi := hj i i.isLt
      exact boundUpper _ k s i (g i) (natIdeal2 i) hk i.isLt hRangeMem
        (fun f => (hi.1 f).2) (fun f => (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]
end ExpBd.AtomDep2
end
end

/- P.M13230 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
variable [CardAbs]
section dep151
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} {p:ℕ} [Fact p.Prime]
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 用外延性证属于smDep的判据 -/
private theorem supId3L {Q:psIdl (ResGeo.PFC p) fun _:ι => n} {x:ℝ} :
    DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (DepZM.depth3 ι κ φ n s)
        _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h: ∀ l:ι, (fun _:ι => n) l = DepZM.depth3 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj:Function.Injective (DepZM.elimInr45 (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1:(Sum.inl v.1.1:DepZM.PrSet ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2:(DepZM.elimInr45 (κ := κ) (φ := φ) (s := s) n v).1.2 = (DepZM.elimInr45 (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (DepZM.elimInr45 n) a) (by
    rw [DepZM.sf20, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
omit [CardAbs] in
/-- 比较valLtOne2第1参数的影响 -/
private theorem memUnivLe {i j:Fin s} (h:j ≤ i) (l:DepZM.PrSet ι κ φ s):valLtOne2
    (DepZM.univFilter5 κ j) l ≤ valLtOne2
    (DepZM.univFilter5 κ i) l := by
  have sub:l ∈ DepZM.univFilter5 (ι := ι) (φ := φ) κ j → l ∈ DepZM.univFilter5 (ι := ι)
      (φ := φ) κ i := by
    simp only [DepZM.univFilter5, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
/-- 比较smSF28第5参数的影响 -/
private theorem leBaseLe4 {N:ℝ} {y:DepZM.PtsAux ι s (DepZM.constFam ι n s k) →
    DepZM.PrSet ι κ φ s → ℤ}
    (x:ExpCarrier5 ι φ s k) (j:Fin s) {i:ℕ}
    (h:(j:ℕ) < i):DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y (submPts κ n x j)
        ≤ DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y
        (submPts2 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [submPts2, dite_eq_left j.2, DepZM.smSF6]
    exact le_sup_right
  | succ i _ ih =>
    rw [submPts2]
    split_ifs
    · rw [DepZM.smSF6]
      exact le_sup_of_le_left ih
    · exact ih
end dep151
/-- 构造CardMvP25所需见证 -/
theorem hkOneLeCast2:ExpBd23 := by
  intro h1f mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 hAddLeL z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have dvdRflAlg := hAddLeL.le
  have hk:1 ≤ k := by omega
  have hk':(1:ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := DepZM.valPos159 (s := s) hk
  have hNBd7:3 ≤ DepZM.explBds12 k s*N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr:0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq:DepZM.expBd28 k = k*k+k := by rw [DepZM.expBd28]; ring
  have hkkAux:(k:ℝ) ≤ k*k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatH hρ hu
  obtain ⟨r, hr⟩: ∃ r:Pt p κ (psIdl (ResGeo.PFC p) fun _:ι => n),
    r = fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩: ∃ U:ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))^g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hρ hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hu hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm: ∀ j, (DepZM.expBd51 k s (j+1) N:ℝ) ≤ DepZM.explBds23 k s (j+1)*N :=
      fun j =>
    Nat.floor_le (mul_pos (DepZM.addPos10 hk j) inlInr).le
  have hprodA: ∀ (j:ℕ) (P:Fin (DepZM.expBd51 k s (j+1) N) → psIdl (ResGeo.PFC p)
      fun _:ι => n),
      (∀ a, P a ∈ DepZM.smSF20 p n k r τ γ U j) →
      ∏ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ smDep p (DepZM.depth3
          ι κ φ n s) _ 1 (N/4) :=
          fun j P hP => by
    rw [← map_prod, supId3L]
    refine DepZM.depBd6 ?_ (DepZM.powLeDep2 (DepZM.smDepBd13 j) _ (prodPow
        hP))
    have h1 := mul_le_mul_of_nonneg_right (DepZM.mulBd218 (s := s) hk (j+1))
        inlInr.le
    have h2 := mul_le_mul (hm j) (show
        (k:ℝ) ≤ DepZM.expBd28 k
            by linarith) (by linarith) (mul_pos (DepZM.addPos10 hk j) inlInr).le
    linarith
  have hI:sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k*k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine zMem22 (ev (ResGeo.PFC p)
        (fun _:κ => n) r) fun a ha => DepZM.depBd6 ?_
        (supId3L.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H: ∀ (j:ℕ) (i:Fin s), (i:ℕ) = j →
      ∀ P:Fin (DepZM.expBd51 k s (i+1) N) → psIdl (ResGeo.PFC p) fun _:ι => n, (∀ a,
          P a ∈ DepZM.smSF20 p n k r τ γ U i) →
      ∀ R:psIdl (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2
          (DepZM.univFilter5 κ i)) (DepZM.explBds36 k s
          (i+1)*N) →
        R ∈ smDep p _ _ 1 (DepZM.iocA k s (i+1)*N) →
        (∏ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a))*R ∈ DepZM.smSF28
            p (DepZM.depth3 ι κ φ n s) N y'
            (submPts κ n x i) from
    fun i P hP R h1 h2 => DepZM.smIffDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Aux
  subst hij
  have hs:0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (DepZM.iocBd7 hk hs (show (i:ℕ)+1 ≤ s from i.2))
      inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (DepZM.iocBd7 hk hs i.2.le) inlInr.le
  have hqm:DepZM.expBd28 k*DepZM.expBd51 k s (i+1) N+DepZM.iocA k s (i+1)
      * N ≤ DepZM.iocA k s i*N := by
    have := mul_le_mul_of_nonneg_left (hm i) (DepZM.valPos128 hk).le
    rw [DepZM.ioc18 i.2]
    linarith
  have hOT:(∏ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a))*R ∈ smDep5 p
      (DepZM.depth3 ι κ φ n s)
      (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Aux) (by linarith)
  refine DepZM.qSF4 (DepZM.smIffDep.2 ⟨hOT, hCutEqMin i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, sMonA⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matA61:g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCast:(1:ℝ) ≤ g i f := Nat.one_le_cast.2 sMonA
  have hCastLe:(g i f:ℝ) ≤ k := Nat.cast_le.2 matA61
  show _ ∈ DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y' (((submPts2 κ n x i ⊓
      smAr κ n i) ⊓ DepZM.smAr2 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZM.max20 k s (i+1) (x.2.2.1 i
        f)+DepZM.explBds12 k s)))
  rw [DepZM.smSF6, DepZM.smSF6, DepZM.smSF6, hDLeG]
  obtain ⟨Z₀, dependsOn13⟩: ∃ Z₀, Z₀ = DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y'
      (submPts2 κ n x i) ⊔ DepZM.smSF28 p
      (DepZM.depth3 ι κ φ n s) N y' (smAr κ n i) ⊔
    DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y' (DepZM.smAr2 κ n) ⊔
        DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZM.max20 k s (i+1) (g i f) +
          DepZM.explBds12 k s))) := ⟨_,
          rfl⟩
  have evalIdEval:DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y' (submPts2 κ n x i) ≤ Z₀ :=
    dependsOn13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupLeLeft2:DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y' (smAr κ n i) ≤ Z₀ := dependsOn13 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have hLeSupLeLeft:DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y' (DepZM.smAr2 κ n) ≤
      Z₀ := dependsOn13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos:DepZM.smSF28 p (DepZM.depth3 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZM.max20 k s (i+1)
          (g i f)+DepZM.explBds12 k s))) ≤ Z₀ := dependsOn13 ▸ le_sup_right
  rw [← dependsOn13]
  obtain ⟨Z, hZImpl⟩: ∃ Z:Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _:ι => n),
      ∀ X, X ∈ Z ↔ DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n X*R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (DepZM.sf20 (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩: ∃ b, b = ⌊3*DepZM.explBds12 k s*N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩: ∃ c, c = 1 + ∑ a ∈ Finset.range i, DepZM.expBd51 k s (a+1) N := ⟨_, rfl⟩
  have b1A:3*DepZM.explBds12 k s*N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A:(b:ℝ) ≤ 3*DepZM.explBds12 k s*N+1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3*DepZM.explBds12 k s*N by positivity)]
  have hAddEqBy:(c:ℝ) ≤ 1+2*DepZM.explBds23 k s i*N := by
    have h1 := mul_le_mul_of_nonneg_right (DepZM.rangeLeMul6 hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_:a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1:DepZM.explBds23 k s (i+1)*N < DepZM.expBd51 k s (i+1) N+1 :=
      Nat.lt_floor_add_one _
  have s1 := DepZM.mulLeAdd43 hk i.2
  have s2 := DepZM.mulLeAdd35 hk i.2
  have hMulLeNonnegRight7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeNonnegRight8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩: ∃ E, DepZM.expBd51 k s (i+1) N = E+b+c := by
    have:b+c ≤ DepZM.expBd51 k s (i+1) N := by
      have:((b+c:ℕ):ℝ) ≤ DepZM.expBd51 k s (i+1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨DepZM.expBd51 k s (i+1) N-(b+c), by omega⟩
  have hEImpl:(DepZM.expBd51 k s (i+1) N:ℝ) = E+b+c := by exact_mod_cast hE
  have saAux4:(0:ℝ) ≤ E := Nat.cast_nonneg _
  have b0A:(0:ℝ) ≤ b := Nat.cast_nonneg _
  have c0:(0:ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle:((Submodule.span _
      {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i)*smDep p _ _ 1 k) ^
      DepZM.expBd51 k s (i+1) N ≤ Z := by
    rw [hE]
    refine DepZM.sLeZ (y := k*k) ?_ hI ((DepZM.arLeDep i).trans
        (DepZM.depBd6 hkkAux)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact DepZM.depBd6 (mul_le_mul_of_nonneg_right hCastLe
          (by linarith)) (powDep (supId3L.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg:DepZM.max20 k s (i+1) (g i f) = g i f*(DepZM.explBds23 k s
          (i+1)-2*DepZM.explBds23 k s i-4*DepZM.explBds12 k s)-4 *
              DepZM.explBds12 k s := by
        rw [DepZM.max20, DepZM.expBd55, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ DepZM.explBds23 k s
            (i+1)-2*DepZM.explBds23 k s i-4*DepZM.explBds12 k s by linarith) hOneLeCast
        linarith
      have := DepZM.smIffDep.2 (hπ i f (DepZM.max20 k s (i+1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1:(DepZM.explBds23 k s (i+1)-2*DepZM.explBds23 k s i-4 *
            DepZM.explBds12 k s)*N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith:(0:ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulDep (supId3L.2 hC) hR2Aux) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLe saAux4)
            (by linarith:(0:ℝ) ≤ k)
        push_cast; linarith))
      rw [DepZM.smSF6] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupLeLeft2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine zMem22 (ev (ResGeo.PFC p) (fun _:κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (DepZM.powLeSmDep inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (DepZM.powLeDep2 inf_le_right b hB) a
          ha)
          (by linarith:(0:ℝ) ≤ k)
      have := DepZM.smIffDep.2 (hY i a _ _
          (by linarith) (mulDep (supId3L.2 hC) hR2Aux) (by push_cast; linarith))
      rw [DepZM.smSF6] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupLeLeft2 hLeSupLeLeft this
    · rw [hc]
      refine DepZM.arLeZ
          (fun a => DepZM.expBd51 k s (a+1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ2 (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC':C ∈ smDep p _ _ 1 ((k*k+k)*(E+b+c)) := by
        refine DepZM.depBd6 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkAux c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mulDep (hprodA j P' hP') hR2Aux) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (DepZM.sf20 p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J hJA => ?_)).1 (hLeSupLeLeft2 (DepZM.smIffDep.2 hΓ))
      have hjs:j < s := hj.trans i.2
      rw [mul_left_comm]
      refine evalIdEval (leBaseLe4 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1:R ∈ smDep p _ _ (valLtOne2 (DepZM.univFilter5 κ (⟨j, hjs⟩:Fin s))) (DepZM.explBds36
          k s (i+1)*N) :=
          depIffSupp.2 fun a ha =>
          (suppLeSumLe (memUnivLe (show (⟨j, hjs⟩:Fin s) ≤ i from hj.le)) a).trans
              (depIffSupp.1 hR1 a ha)
        refine DepZM.depBd6 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (DepZM.addBd317 hk (show j+1 < i+1
            by omega) i.2) inlInr.le
        show _ ≤ DepZM.explBds36 k s (j+1)*N
        linarith
      · refine DepZM.depBd6 ?_ (mulDep (hS J hJA).2.1 hR2Aux)
        have := mul_le_mul_of_nonneg_right (DepZM.iocBd6 hk (show j+1 ≤ i from hj)
            i.2.le) inlInr.le
        show _ ≤ DepZM.iocA k s (j+1)*N
        linarith
  exact hle (prodPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end ExpBd.AtomDep2
end
end

/- P.M92240 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
section arith
/-- 整数运算得2≤CardAbs.sz k -/
private theorem szBd4 (k:ℕ):2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
/-- 整数运算得36*k^3≤CardAbs.sz k -/
private theorem powBd1337 (k:ℕ):36*k^3 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
/-- 用CardAbs.sz k控制0:ℝ -/
private theorem szPos (k:ℕ):(0:ℝ) < CardAbs.sz k := by
  have := szBd4 k
  exact_mod_cast (show 0 < CardAbs.sz k by omega)
/-- 用DepZM.explBds16控制商 -/
private theorem mulBd62 {k:ℕ} (hk:0 < k):(3*k:ℝ)/CardAbs.sz k ≤ DepZM.explBds16
    k := by
  have hR:(36*(k:ℝ)^3) ≤ CardAbs.sz k := by exact_mod_cast powBd1337 k
  have hk':(0:ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := szPos k
  have hk2Aux:(0:ℝ) < 12*(k:ℝ)^2 := by positivity
  rw [DepZM.explBds16, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith
omit [CardAbs] in
/-- 转换数域得0<DepZM.explBds12 k s -/
private theorem valPos58 {k:ℕ} (s:ℕ) (hk:0 < k):0 < DepZM.explBds12 k s := by
  have hk':(0:ℝ) < k := by exact_mod_cast hk
  have hq:0 < DepZM.expBd28 k := by unfold DepZM.expBd28; positivity
  have he:0 < DepZM.explBds16 k := by unfold DepZM.explBds16; positivity
  have hc:0 < DepZM.explBds23 k s 1 := by
    unfold DepZM.explBds23
    rw [ite_eq_right one_ne_zero]
    positivity
  unfold DepZM.explBds12
  positivity
end arith
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} {p:ℕ} [Fact p.Prime]
omit [Fintype ι] [Fintype φ] in
/-- 转换数域证maxLex不超过一 -/
private theorem maxLeOne (x:ExpCarrier5 ι φ s k) (l:ι):(maxLex x l:ℝ) ≤ 1 :=
    by
  have h2 := szBd4 k
  have hx:(x.1 l:ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hle:(max 2 (x.1 l:ℕ):ℕ) ≤ CardAbs.sz k := max_le h2 hx.le
  simp only [maxLex, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (szPos k)]
  exact_mod_cast hle
omit [Fintype κ] in
omit [Fintype ι] [Fintype φ] in
/-- 分情形证lexA x l:ℝ不超过一 -/
private theorem lexLeOne (x:ExpCarrier5 ι φ s k) (l:DepZM.PrSet ι κ φ s) :
    (lexA x l:ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact maxLeOne x l
  · simp [lexA]
  · simp [lexA]
  · exact maxLeOne x l
  · simp [lexA]
/-- 将univLex值化为maxLex x l -/
private theorem inlE20 (x:ExpCarrier5 ι φ s k) (i:Fin s) (l:ι):(univLex κ x i
    (.inl l):ℝ) = maxLex x l := by
  have hT:(Sum.inl l:DepZM.PrSet ι κ φ s) ∈ DepZM.univFilter5 κ i :=
      by simp [DepZM.univFilter5]
  simp only [univLex, hT, ↓reduceIte]
  rfl
/-- 分类时用valLtOne2控制univLex -/
private theorem reduceIteLe (x:ExpCarrier5 ι φ s k) (i:Fin s) (l:DepZM.PrSet ι κ φ s) :
    (univLex κ x i l:ℝ) ≤ valLtOne2 (DepZM.univFilter5 κ i) l := by
  by_cases h:l ∈ DepZM.univFilter5 κ i
  · simp only [univLex, valLtOne2, h, ↓reduceIte]
    exact lexLeOne x l
  · simp [univLex, valLtOne2, h]
omit [CardAbs] [Fact (Nat.Prime p)] in
/-- 证明idlEqP保持加法 -/
private theorem add154 {ι':Type} {dep:ι' → ℕ} (τ:ι' → ℝ) (c:ℝ) (b:ProjH dep) :
    idlEqP p (fun l => τ l+c) b = idlEqP p τ b+c*idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring
omit [Fact p.Prime] in
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 用外延性证elimInr45为单射 -/
private theorem inj53:Function.Injective (DepZM.elimInr45 (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u:inrE (DepZM.depth3 ι κ φ n s) => u.1) h
  simp only [DepZM.elimInr45, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] [Fact (Nat.Prime p)] in
/-- 对b归纳证映射后idlEqP不变 -/
private theorem finsuppDom2 (ω:DepZM.PrSet ι κ φ s → ℝ) (b:ProjH (fun _:ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (DepZM.elimInr45 (κ := κ) (φ := φ) (s := s) n) b) = idlEqP p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 改写证DepZM.sf20属于smDep -/
private theorem supE9 {ω:DepZM.PrSet ι κ φ s → ℝ} {γ:ℝ} {P:psIdl (ResGeo.PFC p)
    (fun _:ι => n)}
    (h:P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) :
    DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (DepZM.depth3 ι κ φ n s)
        (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (DepZM.elimInr45 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective inj53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppDom2]
  exact depIffSupp.1 h b hb
omit [CardAbs] [Fact (Nat.Prime p)] in
/-- 环化简证连乘属于smDep -/
private theorem prodMemDep {K:Type} [CommRing K] {ι':Type} {dep:ι' → ℕ} {ω:ι' → ℝ}
    {γ:ℝ} :
    ∀ (m:ℕ) (Q:Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m*γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m+1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e:((m+1:ℕ):ℝ)*γ = γ+m*γ := by push_cast; ring
    rw [e]
    exact hh
end
/-- 线性组合证积属于smDep6 -/
theorem ltLtLeUnfold4:CardPr10 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk:0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15:(0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfold8:0 ≤ expBd43 x i := by unfold expBd43; positivity
  have hExp2 := mulBd62 hk
  have he:0 ≤ DepZM.explBds16 k := by unfold DepZM.explBds16; positivity
  have hfac: ∀ a, DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (DepZM.depth3 ι κ φ n s) (ResGeo.PFC p) (fun l => (univLex κ x i l:ℝ))
              (expBd43 x i) := by
    intro a
    apply supE9
    refine depIffSupp.2 fun b hb => ?_
    have h1:idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2:idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc:0 ≤ DepZM.explBds16 k/k+3/CardAbs.sz k :=
        by unfold DepZM.explBds16; positivity
    have h3:(DepZM.explBds16 k/k+3/CardAbs.sz k)*idlEqP p 1 b ≤ (DepZM.explBds16 k/k +
        3/CardAbs.sz k)*k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lam86:DepZM.explBds16 k/k*k = DepZM.explBds16 k := by field_simp
    have lam87:3/(CardAbs.sz k:ℝ)*k = 3*k/CardAbs.sz k := by ring
    have h4:(DepZM.explBds16 k/k+3/CardAbs.sz k)*k = DepZM.explBds16 k+3*k /
        CardAbs.sz k := by rw [add_mul, lam86, lam87]
    have h5 := hAevalNeZero_6 i
    have key:idlEqP p
        (fun l => τ l+(DepZM.explBds16 k/k+3/CardAbs.sz k)) b ≤ expBd43 x i := by
      rw [add154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (univLex κ x i (.inl l):ℝ) ≤ _
    rw [inlE20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m
      (fun a => DepZM.sf20 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valPos58 s hk
  have hNpos:0 < N := lt_of_lt_of_le (szPos k) hN
  have hmgAux := mul_le_mul_of_nonneg_right hm hUnfold8
  have hNBd7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold DepZM.expBd32
  nlinarith
end ExpBd.AtomDep2
end
end

/- P.M97954 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
variable [CardAbs]
section lists
omit [CardAbs] in
/-- 由hq推得filterEqSum -/
private theorem filterEqSum {α:Type} (L:List α) (q:α → Bool) (a:α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq:q h = true
    · simp [hq, ih]
    · simp [hq, ih]
omit [CardAbs] in
/-- 将和展开为有限和 -/
theorem univE6 {α:Type} [Fintype α] (q:α → Bool) (a:α → ℝ) :
    (((Finset.univ:Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section spec
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} {p:ℕ} [Fact p.Prime]
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 推出DepZM.depth3 ι κ φ n s l≤n -/
private theorem addBd32 (hn:0 < n) (l:DepZM.PrSet ι κ φ s):DepZM.depth3 ι κ φ n s l
    ≤ n := by
  rcases l with m | c | castGt | matrixMvPolynomial | u <;> simp [DepZM.depth3]; omega
omit [CardAbs] in
/-- 化简证inr属于univFilter5 -/
theorem inrSg (i j:Fin s) (f:φ) :
    (.inr (.inr (.inl (j, f))):DepZM.PrSet ι κ φ s) ∈ (DepZM.univFilter5 κ i:Finset
        (DepZM.PrSet ι κ φ s)) := by
  simp [DepZM.univFilter5]
omit [CardAbs] in
/-- univFilter5包含于univFilter5 -/
theorem sgInc {i j:Fin s} (h:j ≤ i):(DepZM.univFilter5 κ j:Finset (DepZM.PrSet ι
    κ φ s)) ⊆ DepZM.univFilter5 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [DepZM.univFilter5] at hl ⊢
  exact hl.trans h
omit [CardAbs] in
/-- univFilter29包含于univFilter5 -/
theorem sgInc2 (i:Fin s):(DepZM.univFilter29 κ:Finset (DepZM.PrSet ι κ φ s)) ⊆
    DepZM.univFilter5 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u
      <;> simp [DepZM.univFilter5, DepZM.univFilter29] at hl ⊢
/-- 逐分支定义sgMvP -/
def sgMvP {d:ℕ} (e:ι ≃ Fin d) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (i:Fin s) :
    DepZM.PrSet ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
/-- 逐分支定义sg22 -/
private def sg22 (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (i:Fin s) (w:ι → ℤ) :
    DepZM.PrSet ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0
omit [CardAbs] [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 分类，把求值化为sg22 -/
theorem evalEqSg {d:ℕ} (e:ι ≃ Fin d) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (i:Fin s) (w:ι → ℤ) (l:DepZM.PrSet ι κ φ s) :
    eval (fun a => w (e.symm a)) (sgMvP e ρ u i l) = sg22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [sgMvP, sg22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
omit [CardAbs] [Fintype κ] [Fintype φ] in
/-- 把DepZM.evalDep化为sg22 -/
theorem inrSubgp (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (i:Fin s)
    (g:ι → Fin (DepZM.constFam ι n s k+1)) (l:DepZM.PrSet ι κ φ s) :
    DepZM.evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = sg22 ρ u i
        (fun m => (g m:ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl

omit [CardAbs] [Fintype κ] [Fintype φ] [Fact (Nat.Prime p)] in
/-- 由refl推得sg46 -/
theorem sg46 (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (i:Fin s)
    (hρ: ∀ c, (p:ℤ)^n ∣ eval z (ρ c)) (l:DepZM.PrSet ι κ φ s) :
    sg22 ρ u i z l ≡ DepZM.evalDep (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p:ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [sg22, DepZM.evalDep]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _
omit [CardAbs] in
/-- 比较evalDep第7个输入 -/
theorem inrInl14 (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    {i j:Fin s} (h:j ≤ i) (l:DepZM.PrSet ι κ φ s) (hl:l ∈ (DepZM.univFilter5 κ j :
        Finset (DepZM.PrSet ι κ φ s))) :
    DepZM.evalDep (s := s) (k := k) n z ρ u (.inr (.inl j)) l = DepZM.evalDep (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [DepZM.univFilter5] at hl; simp [DepZM.evalDep, hl, hl.trans h])
omit [CardAbs] in
/-- 比较evalDep第7个输入 -/
theorem inlInr42 (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (i:Fin s) (l:DepZM.PrSet ι κ φ s) (hl:l ∈ (DepZM.univFilter29 κ:Finset
        (DepZM.PrSet ι κ φ s))) :
    DepZM.evalDep (s := s) (k := k) n z ρ u (.inl ()) l = DepZM.evalDep (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [DepZM.univFilter29] at hl <;> rfl
omit [Fact (Nat.Prime p)] in
omit [CardAbs] [Fintype κ] [Fintype φ] in
/-- 改写证明elimEnd6 -/
theorem elimEnd6 (hn:0 < n) {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ}
    {y':DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ} (hy :
        DepZM.ZMOD5 p n y' (DepZM.evalDep (s := s) (k := k) n z ρ u))
    {v w:DepZM.PtsAux ι s (DepZM.constFam ι n s k)} {l:DepZM.PrSet ι κ φ s}
    (h:DepZM.evalDep (s := s) (k := k) n z ρ u v l = DepZM.evalDep (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p:ℤ)^DepZM.depth3 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (addBd32 hn l))
end spec
section logBd167
omit [CardAbs] in
/-- 转换数域得0<DepZM.explBds16 k -/
private theorem valPos28 {k:ℕ} (hk:1 ≤ k):0 < DepZM.explBds16 k := by
  have hk0Aux:(0:ℝ) < k := by exact_mod_cast hk
  unfold DepZM.explBds16
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
omit [CardAbs] in
/-- 线性组合证商不超过一 -/
private theorem powLeOne {k:ℕ} (hk:1 ≤ k):DepZM.explBds16 k/(k:ℝ)^2 ≤ 1 := by
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  have h2:(1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold DepZM.explBds16
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
omit [CardAbs] in
/-- 比较explBds23在1和j处 -/
theorem unfoldNegLe {k s j:ℕ} (hk:1 ≤ k) (hj:1 ≤ j):DepZM.explBds23 k s 1 ≤
    DepZM.explBds23 k s j := by
  have hk0Aux:(0:ℝ) < k := by exact_mod_cast hk
  unfold DepZM.explBds23
  rw [ite_eq_right one_ne_zero, ite_eq_right (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold DepZM.expBd28; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valPos28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end logBd167
end ExpBd.AtomDep2
end
end

/- P.M18003 -/
section
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 对l归纳证属于smSm3的判据 -/
private theorem smSmIff10 {ι V:Type} [Fintype ι] [DecidableEq ι] {p:ℕ}
    [Fact p.Prime] {dep:ι → ℕ} {N:ℝ}
    {y:V → ι → ℤ} {q:smDep5 p dep (ResGeo.PFC p) N} (x₀:sm6 (IhCases ι V)) (l:List (sm6
        (IhCases ι V))) :
    q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) ↔ q ∈ smSm3 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ smSm3 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto
variable [CardAbs]
/-- 比较smSm3第5参数的影响 -/
private theorem smSmBd2 {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p:ℕ} [Fact p.Prime] {N:ℝ}
    {y:DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ}
    (i:Fin s) :
    smSm3 p (DepZM.depth3 ι κ φ n s) N y (DepZM.smAr κ n i) ≤
        smSm3 p (DepZM.depth3 ι κ φ n s) N y (smAr κ n i) := by
  intro q hq
  unfold DepZM.smAr at hq
  unfold smAr
  rw [smSmIff10] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨castLeSucc g, by simp, rfl⟩)
/-- 构造CardMvP15所需见证 -/
theorem supLeSupRight2:CardMvP15 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N
      y' hρ hy i B A DA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := DepZM.supLeSupRight2 h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg
      z ρ u p N
      y' hρ hy i B A DA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (smSmBd2 i) _ hA⟩
/-- 构造CardMvP13所需见证 -/
theorem supLeSupRight:CardMvP13 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N
      y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := DepZM.supLeSupRight h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u
      p N y'
      hu hy i f gg E A DA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (smSmBd2 i) _ hA⟩
/-- 构造CardMvP12所需见证 -/
theorem explBds66:CardMvP12 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N
      y' hy i C A ElimCardValuationSubringCondition DA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      DepZM.explBds66 h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N
          y' hy i C A ElimCardValuationSubringCondition DA
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, smSmBd2 i hA⟩
end ExpBd.AtomDep2
end
end

/- P.M65367 -/
section
open scoped NNReal
namespace ExpBd.AtomDep2
variable [CardAbs]
/-- 整数运算证τ不超过一 -/
theorem facUnfold:PtsFinCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR:2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
  have hM: ∀ m:ι, maxLex x m ≤ 1 := fun m => by
    unfold maxLex
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show lexA x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl
end ExpBd.AtomDep2
end

/- P.M40343 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF MvPolynomial
variable [CardAbs]
omit [CardAbs] in
/-- 线性组合得Q*a≤J -/
private theorem mulLeJ {Q Q' a J:ℝ} (hQ:0 ≤ Q) (hQQ':Q ≤ Q') (hJA:0 ≤ J)
    (h:Q'*a ≤ J) :
    Q*a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have:Q*a ≤ 0 := by nlinarith
    linarith
/-- 用le_rfl推出AdmRules -/
theorem hJA2:Card57 := by
  intro mulNegOfNegOfPos ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw
      hMBd hyeAux hρ
      hQQ_2 hA
  have hk:1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Aux, hOneDiv, hL⟩ := logBd167 hAddLeL hk
  have hIdealEqPosOfNeZero:(0:ℝ) < CardAbs.sz k := by linarith
  have hJ':((Q:ℝ)+1)*(CardAbs.sz k:ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim:(0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ:(CardAbs.sz k:ℝ) ≤ J := by nlinarith
  have hIdealEqBy:(0:ℝ) < J := by linarith
  have hJ0Aux:(0:ℝ) ≤ J := hIdealEqBy.le
  have he1:1/(CardAbs.sz k:ℝ) ≤ DepZM.explBds16 k/k := by
    have:1/(CardAbs.sz k:ℝ) ≤ 2/(CardAbs.sz k:ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl:((Q:ℝ)+1)*(CardAbs.sz k:ℝ) ≤ (((Q+1)*CardAbs.sz k:ℕ):ℝ) :=
      by push_cast; exact le_rfl
  have hQQ':(Q:ℝ) ≤ (((Q+1)*CardAbs.sz k:ℕ):ℝ) := by nlinarith
  have hQPos:0 < (Q+1)*CardAbs.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := CardAbs.facBd k; omega)
  have inl57: ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMAux: ∀ m, 1/(CardAbs.sz k:ℝ) ≤ (maxLex x m:ℝ) := fun m =>
      by linarith [(hA2 m).1, inl57 m]
  have htT: ∀ l, 1/(CardAbs.sz k:ℝ) ≤ (lexA (κ := κ) x l:ℝ) := by
    have h1:1/(CardAbs.sz k:ℝ) ≤ ((1:ℝ≥0):ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMAux m
    · exact h1
    · exact h1
    · exact htMAux m
    · exact h1
  have hgp: ∀ (gp:ι → Fin (DepZM.constFam ι n s k+1)) m, ((gp m:ℕ)) ≤
      DepZM.arIneq (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk: ∀ l, (Q:ℝ)*(intHt (y l)-e l*Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeAux l).2
  have hz0Aux: ∀ l:DepZM.PrSet ι κ φ s, ((0:ℕ):ℝ)*Real.log q ≤
      ((lexA (κ := κ) x l:ℝ)-1 /
      (CardAbs.sz k:ℝ))*J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0: ∀ a:ℤ, (Q:ℝ)*intHt a ≤ J → (Q:ℝ)*(intHt a-((0:ℕ):ℝ)*Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hplAux: ∀ (j:Fin s) (f:φ), (e (pl j f):ℝ)*Real.log q ≤ J/4 := fun j f => by
    have h1 := (hyeAux (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((GcdEqZeroIffDvd.ptsAux5 (κ := κ) (s := s) (k := k) n e pl v l:ℕ) :
        ℝ)*Real.log q ≤
        ((lexA (κ := κ) x l:ℝ)-1/(CardAbs.sz k:ℝ))*J ∧
      (Q:ℝ)*(intHt (GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl v l) -
        ((GcdEqZeroIffDvd.ptsAux5 (κ := κ) (s := s) (k := k) n e pl v l:ℕ) :
            ℝ)*Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨DepZM.aLeMul5 hJ0Aux (hyeAux m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · refine ⟨DepZM.aLeMul2 NNReal.coe_one hJ0Aux (hplAux j f) hHQQ_5, ?_⟩
      have h := htLeRk (pl j f)
      rw [hQQ_2 j j.2 f] at h
      exact h
    · by_cases hji:j ≤ i
      · have hvAux:GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          ite_eq_left hji
        have htRank:GcdEqZeroIffDvd.ptsAux5 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := ite_eq_left hji
        rw [hvAux, htRank]; exact ⟨DepZM.aLeMul5 hJ0Aux (hyeAux m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux:GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          ite_eq_right hji
        have htRank:GcdEqZeroIffDvd.ptsAux5 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.mulLeJ6 hAevalGtElim
          (DepZM.arLeLog6 k (hgp gp m)) hL hOneDiv hIdealEqPosOfNeZero hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.mulLeJ2 hAevalGtElim
          (mulNegOfNegOfPos ι k _ (DepZM.arIneq (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m:ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDiv hJ')⟩
    · have hvAux:GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f):ℕ):ℤ) := by
        show eval (fun m => ((gp m:ℕ):ℤ)) (X (pl j f):MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hvAux]
      exact ⟨hz0Aux _, hs0 _ (DepZM.mulLeJ6 hAevalGtElim
          (DepZM.arLeLog6 k (hgp gp _)) hL hOneDiv hIdealEqPosOfNeZero hJ')⟩
    · by_cases hji:j ≤ i
      · have hvAux:GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m:ℕ):ℤ) := ite_eq_left hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (DepZM.mulLeJ6 hAevalGtElim
            (DepZM.arLeLog6 k (hgp gp m)) hL hOneDiv hIdealEqPosOfNeZero hJ')⟩
      · have hvAux:GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (DepZM.arLeJ hJ0Aux)⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change univLex κ x i l = lexA (κ := κ) x l ∨
      (univLex κ x i l = 0 ∧ GcdEqZeroIffDvd.ptsAux4 (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold univLex
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [DepZM.univFilter5]) hl
      · exact absurd (by simp [DepZM.univFilter5]) hl
      · exact absurd (by simp [DepZM.univFilter5]) hl
      · have hji: ¬ j ≤ i := fun h => hl (by simp [DepZM.univFilter5, h])
        exact ite_eq_right hji
      · exact absurd (by simp [DepZM.univFilter5]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hWMemM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q:ℤ) ∣ w i f ∧ 2*intHt (w i f) ≤ (((1:ℝ≥0):ℝ)-1 /
          (CardAbs.sz k:ℝ))*J
      exact ⟨hw0, fun hq => hMBd (hq.trans hWMemM),
          DepZM.mulBd173 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))
end ExpBd.AtomDep2
end
end

/- P.M51915 -/
section
open scoped BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
section
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {n:ℕ}
/-- 由idlEqP推得powEqFinsupp2 -/
private theorem powEqFinsupp2 {σ:Type} (c:σ → ℕ) (a:ProjH (fun _:σ => n)) :
    idlEqP p (fun l => (c l:ℝ)) a*(p:ℝ)^n =
      (Finsupp.weight (fun v:inrE (fun _:σ => n) => c v.1.1*p^v.1.2) a:ℝ)*p := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    simp only [idlEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha+hb
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, natBd, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
/-- 转换数域证Q属于smDep -/
private theorem qDep14 {σ:Type} (c:σ → ℕ) {x:ℤ}
    {Q:psIdl K (fun _:σ => n)}
    (h:Q ∈ (WVD.mvP14 K fun v:inrE (fun _:σ => n) => ((c v.1.1*p^v.1.2:ℕ):ℤ)).F x) :
    Q ∈ smDep p _ K (fun l => (c l:ℝ)) (x*p/(p:ℝ)^n) := by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [WVD.finsupp2] at h1
  have h2:((Finsupp.weight (fun v:inrE (fun _:σ => n) => c v.1.1*p^v.1.2) a:ℕ):ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp2]
  exact mul_le_mul_of_nonneg_right h2 hp.le
/-- 证明weight保持加法 -/
private theorem finsupp44 {σ:Type} (f g:σ → ℤ) (c:ℤ) (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => f v+c*g v) a = Finsupp.weight f a+c*Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]
variable {ι φ:Type} {s:ℕ}
/-- 逐分支定义inr31 -/
private def inr31:ExpCarrier3 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
/-- 用mvPMem推出WVD.AnalyticAtH -/
private theorem wittHom (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) (m:ℕ) (c:ℤ) :
    WVD.AnalyticAtH (p := p) (WVD.mvP14 K u) 0 m
      (c:WittVector p (psIdl K (fun _:ExpCarrier3 ι φ s => n))) := fun j _ => by
  have e:(c:WittVector p (psIdl K (fun _:ExpCarrier3 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c:WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C:K →+* psIdl K (fun _:ExpCarrier3 ι φ s => n))]
  exact WVD.mvPMem u _
omit [Fact p.Prime] in
/-- 用monotoneMvP推出WVD.AnalyticAtH -/
private theorem evalGtInl (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) (γ:ℤ) (l:ι)
    (h: ∀ j (hj:j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ*(p:ℤ)^j) (m:ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 用monotoneMvP推出WVD.AnalyticAtH -/
private theorem mvP764 (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) (γ:ℤ)
    (h: ∀ j (hj:0 < j ∧ j < n), u ⟨(inrInl7, j), hj.2⟩ ≤ γ*(p:ℤ)^j) (m:ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVec53 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVec53, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 传递WVD.AnalyticAtH条件 -/
private theorem mvPHi (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) {γ:ℤ}
    (hγ:0 ≤ γ) (m j:ℕ)
    (hν:WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVec53 (ι := ι) (φ := φ) (s := s) p K n)) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (((n:ℤ)-1)*γ) j
      (wittVec48 (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi':(i:ℤ) ≤ (n:ℤ)-1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittHom u j _).mul (hν.pow i)).ofeqA (zero_add _)).mono (WVD.monotoneMvP u)
    (mul_le_mul_of_nonneg_right hi' hγ)
/-- 系数属于F -/
private theorem evalInl9
    (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) (integer31:ℤ) {γ:ℤ} (hγ:0 ≤ γ) (l:ι) (m j:ℕ)
    (hx:WVD.AnalyticAtH (WVD.mvP14 K u) integer31 j (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l)))
    (hν:WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVec53 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l)*wittVec48 p K n m).coeff j ∈
      (WVD.mvP14 K u).F ((integer31+((n:ℤ)-1)*γ)*(p:ℤ)^j) :=
  (hx.mul (mvPHi u hγ m j hν)) j le_rfl
/-- 改写证mvP50属于F -/
private theorem mvP844 (k:ℕ) (τ:ι → ℝ)
    (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ) (G:inrE (fun _:ι => n) → ℤ)
    (hG: ∀ v:inrE (fun _:ι => n), (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl v.1.1) *
      wittVec48 p K n (explBds20 n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F (G v))
    (a:ProjH (fun _:ι => n)) (c:K) :
    mvP50 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (WVD.mvP14 K u).F (Finsupp.weight G a) := by
  have hC: ∀ c:K, algebraMap K (psIdl K (fun _:ExpCarrier3 ι φ s => n)) c ∈
      (WVD.mvP14 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem u c
  exact WVD.MulSubgroups.mvPLeSupp (WVD.mvP14 K u) (WVD.monotoneMvP u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])
/-- 化简证mvP50属于F -/
private theorem mvP983 (k:ℕ) (τ:ι → ℝ)
    (u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ)
    (hx: ∀ l j (hj:j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν: ∀ j (hj:0 < j ∧ j < n), u ⟨(inrInl7, j), hj.2⟩ ≤ 0) (P:psIdl K (fun _:ι => n)) :
    mvP50 (s := s) (φ := φ) p K n k τ P ∈ (WVD.mvP14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := mvP844 (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    WVD.monotoneMvP u (le_of_eq (by simp))
      (evalInl9 u 0 le_rfl v.1.1 _ v.1.2
        (evalGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (mvP764 u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _:inrE (fun _:ι => n) => (0:ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h
/-- 线性组合证mvP50属于smDep -/
private theorem mvP936 (k:ℕ) (τ:ι → ℝ) (padicIntDistinct:ExpCarrier3 ι φ s → ℕ)
    (c:ι → ℕ) (g:ℕ) (hc: ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg:padicIntDistinct inrInl7 ≤ g)
    (a:ProjH (fun _:ι => n)) (c₀:K) :
    mvP50 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ smDep p _ K (fun l => (padicIntDistinct l:ℝ))
      (idlEqP p (fun l => (c l:ℝ)) a+((n:ℝ)-1)*idlEqP p (fun _ => (g:ℝ)) a) := by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  set u:inrE (fun _:ExpCarrier3 ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1*p^v.1.2:ℕ):ℤ)
    with hu
  have hG: ∀ v:inrE (fun _:ι => n),
      (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl v.1.1) *
        wittVec48 p K n (explBds20 n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F
        (((c v.1.1*p^v.1.2:ℕ):ℤ)+((n:ℤ)-1)*((g*p^v.1.2:ℕ):ℤ)) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by push_cast; ring))
      (evalInl9 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (evalGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (mvP764 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qDep14 padicIntDistinct (mvP844 k τ u _ hG a c₀)
  rw [finsupp44, WVD.finsupp2, WVD.finsupp2] at h
  refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (le_of_eq ?_)
  have sa29 := powEqFinsupp2 (p := p) c a
  have Eval6 := powEqFinsupp2 (p := p) (fun _:ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -sa29-((n:ℝ)-1)*Eval6
/-- 化简证整数运算证系数为一 -/
private theorem coeffWittVec2 (hn:0 < n) (m:ℕ) :
    (wittVec48 (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν:WittVector.constantCoeff (wittVec53 (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [wittVec53]
  obtain ⟨m', rfl⟩: ∃ m', n = m'+1 := ⟨n-1, by omega⟩
  rw [← WittVector.constantCoeff_apply, wittVec48, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]
/-- 由algHom_ext推得mvP854 -/
private theorem mvP854 (k:ℕ) (τ:ι → ℝ) :
    (mvP50 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _:ι => n) K) =
      (grpOver p (fun _:ExpCarrier3 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e:mvP50 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _:ι => n) K l).coeff 0) =
      (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0: ∀ (σ:Type) (l:σ), (aevalId p (fun _:σ => 0) K l).coeff 0 = 0 := by
        simp [aevalId]
      rw [h0, h0, map_zero]
    · calc mvP50 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _:ι => n) K l).coeff 0)
          _ = mvP50 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (aevalId p (fun _:ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [aevalId, hn]]
          _ = (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l) *
              wittVec48 p K n (explBds20 n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, coeffWittVec2 hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]
end
section
variable {ι φ:Type} {s:ℕ} {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {n:ℕ} (k:ℕ)
  (τ:ι → ℝ)
/-- 化简证mvP50属于smDep -/
theorem mvP493 (P:psIdl K (fun _:ι => n)) :
    mvP50 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K inr10 0 := by
  have h := qDep14 (p := p) inr31
    (mvP983 (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [inr31])
      (fun j hj => by simp [inr31, inrInl7]) P)
  have hω: ∀ l, inr10 (ι := ι) (φ := φ) (s := s) l ≤ (inr31 l:ℝ) := by
    rintro (l | _ | _) <;> simp [inr10, inr31]
  exact depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans (by simp))
/-- 用add_le_add推出mvP50 -/
theorem mvP324 {P:psIdl K (fun _:ι => n)} {d e:ℝ} (hn:0 < n)
    (hd:P ∈ smDep p _ K 1 d) (he:P ∈ smDep p _ K (fun l => (explBds20 n k τ l:ℝ)) e) :
    mvP50 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K (lexA n k τ) (e+(n-1)*d) ∧
      mvP50 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K 1 (n*d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := mvP936 (s := s) (φ := φ) (p := p) (K := K) k τ
      (inlInr45 n k τ) (explBds20 n k τ) 1 (fun l => le_rfl)
      (by simp [inlInr45, inrInl7]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1:(0:ℝ) ≤ n-1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω: ∀ l, lexA (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (inlInr45 n k τ l:ℝ) := by
      rintro (l | _ | _) <;> simp [lexA, inlInr45]
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans ?_)
    exact add_le_add (depIffSupp.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := mvP936 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans ?_
    calc idlEqP p 1 a+((n:ℝ)-1)*idlEqP p 1 a = n*idlEqP p 1 a := by ring
      _ ≤ n*d := mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) n.cast_nonneg
/-- 把mvP50化为grpOver -/
theorem mvP468 (U:MvPolynomial ι ℤ) :
    mvP50 (s := s) (φ := φ) p K n k τ (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      grpOver p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl:ι → ExpCarrier3 ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (mvP854 k τ) _
end
end ExpBd.IntegerRed
end
end

/- P.M76538 -/
section
open scoped BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} {s:ℕ} {p:ℕ} [Fact p.Prime]
  {n:ℕ} (k:ℕ) (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ)
/-- 推出g (aeval x P)=aeval (g∘x) P -/
private theorem mvP7 {A B σ:Type*} [CommRing A] [CommRing B] (g:A →+* B)
    (x:σ → A) (P:MvPolynomial σ ℤ):g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P
/-- 整数运算，把和化为积 -/
private theorem pow781 (m i:ℕ) :
    (-1:ℤ)^(i+1)*((m+1+(i+1)-1).choose (i+1):ℤ) +
        (-1)^i*((m+1+i-1).choose i:ℤ) =
      (-1)^(i+1)*((m+(i+1)-1).choose (i+1):ℤ) := by
  rw [show m+1+(i+1)-1 = m+i+1 by omega, show m+1+i-1 = m+i by omega,
    show m+(i+1)-1 = m+i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring
/-- 逐项，将积展开为有限和 -/
private theorem range84 {R:Type*} [CommRing R] (x:R) (d:ℕ)
    (hx:x^(d+1) = 0) (a b:ℕ → ℤ) (h0:a 0 = b 0) (h: ∀ i, a (i+1)+a i = b (i+1)) :
    (∑ i ∈ Finset.range (d+1), (a i:R)*x^i)*(1+x) =
      ∑ i ∈ Finset.range (d+1), (b i:R)*x^i := by
  have e:(∑ i ∈ Finset.range (d+1), (a i:R)*x^i)*x =
      ∑ i ∈ Finset.range d, (a i:R)*x^(i+1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i:R)*x^i),
    Finset.sum_range_succ' (fun i => (b i:R)*x^i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring
/-- 对m归纳得(x^m).coeff j=0 -/
private theorem coeffEqZero17 {S:Type*} [CommRing S] [CharP S p] (x:WittVector p S)
    (hx:x.coeff 0 = 0) (m:ℕ): ∀ j < m, (x^m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e:x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl:i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
omit [Fact p.Prime] in
/-- 化简证系数为零 -/
private theorem wittVec99 (K:Type) [CommRing K] :
    (wittVec53 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVec53]
/-- 对m归纳证积为一 -/
private theorem wittTruncate3 (hn:0 < n) (m:ℕ) :
    WittVector.truncate n (wittVec48 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n m) *
      WittVector.truncate n (1+wittVec53 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n)^m =
        1 := by
  obtain ⟨d, rfl⟩: ∃ d, n = d+1 := ⟨n-1, by omega⟩
  set N := WittVector.truncate (d+1)
    (wittVec53 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (d+1)) with hN
  have inlInr:N^(d+1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeffEqZero17 _ (wittVec99 _) (d+1) i i.isLt]
    simp
  have hB: ∀ m, WittVector.truncate (d+1)
      (wittVec48 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (d+1) m) =
      ∑ i ∈ Finset.range (d+1),
        (((-1:ℤ)^i*((m+i-1).choose i:ℤ):ℤ):TruncatedWittVector p (d+1) _) *
          N^i := by
    intro m
    rw [wittVec48, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := range84 N d inlInr
      (fun i => (-1:ℤ)^i*((m+1+i-1).choose i:ℤ))
      (fun i => (-1:ℤ)^i*((m+i-1).choose i:ℤ)) (by simp) (pow781 m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1+N)^m), ← mul_assoc, step, ih]
/-- 环化简，将aeval化为积 -/
private theorem evalEqSup {R:Type*} [CommRing R] (w:ι → ℕ)
    (U:MvPolynomial ι ℤ) (x:ExpCarrier3 ι φ s → R) (b:ℕ → R)
    (hb: ∀ m, b m*x inrInl7^m = 1) :
    aeval (fun l => x (Sum.inl l)*b (w l)) U =
      b (suppSup4 w U)*aeval x (eval19 (s := s) w (suppSup4 w U) U) := by
  classical
  have h1:x inrInl7*b 1 = 1 := by rw [mul_comm, ← pow_one (x inrInl7), hb]
  have hu:IsUnit (x inrInl7) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [eval19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle:Finsupp.weight w a ≤ suppSup4 w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL:(a.prod fun i e => b (w i)^e)*x inrInl7^Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR:b (suppSup4 w U)*x inrInl7^(suppSup4 w U-Finsupp.weight w a) *
      x inrInl7^Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key:(a.prod fun i e => b (w i)^e) =
      b (suppSup4 w U)*x inrInl7^(suppSup4 w U-Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring
/-- 改写证mvPPoly5为一 -/
private theorem inlInrX (K:Type) [Field K] (hn:0 < n) :
    mvPPoly5 (ι := ι) (φ := φ) (s := s) K n hn (X (inlInr27 n hn)) = 1 := by
  rw [mvPPoly5, aeval_X, ite_eq_left rfl]
/-- 改写得mvPPoly5 K n hn (X v)=X v -/
private theorem evalEqRightEq (K:Type) [Field K] (hn:0 < n)
    {v:inrE (fun _:ExpCarrier3 ι φ s => n)} (hvAux:v ≠ inlInr27 n hn) :
    mvPPoly5 K n hn (X v) = X v := by
  rw [mvPPoly5, aeval_X, ite_eq_right hvAux]
/-- 把维特映射化为inrInl34 -/
private theorem wittEqInrInl (hn:0 < n) (l:ExpCarrier3 ι φ s) :
    WittVector.map (mvPPoly5 (ResGeo.PFC p) n hn).toRingHom
      (aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) l) =
        inrInl34 p (ResGeo.PFC p) n l := by
  have hNeA: ∀ {l:ExpCarrier3 ι φ s} {m:ℕ} (h:m < n), l ≠ inrInl7 ∨ m ≠ 0 →
      (⟨(l, m), h⟩:inrE (fun _:ExpCarrier3 ι φ s => n)) ≠ inlInr27 n hn := by
    rintro l m h hl he
    simp only [inlInr27, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni: ∀ l, l ≠ inrInl7 → WittVector.map (mvPPoly5 (ResGeo.PFC p) n hn).toRingHom
      (aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) l) =
        aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [aevalId, WittVector.coeff_mk]
    by_cases hm:m < n
    · rw [dite_eq_left hm]
      exact evalEqRightEq _ hn (hNeA hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd: ∀ m,
        (1:WittVector p (psIdl (ResGeo.PFC p) (fun _:ExpCarrier3 ι φ s => n))).coeff m = 0 ∨
        (wittVec53 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (wittVec99 _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show inrInl34 p (ResGeo.PFC p) n (Sum.inr (Sum.inl ())) =
      1+wittVec53 p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [aevalId, wittVec53, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact inlInrX _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm:m+1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact evalEqRightEq _ hn (hNeA hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [inrInl7])
/-- 逐点，把维特映射化为系数 -/
theorem wittMvP6 (i:κ) {j:ℕ} (hj:j < n) :
    (WittVector.map (mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom
        (sf51 p n ρ i)).coeff j =
      (wittVec48 p (ResGeo.PFC p) n (suppSup4 (explBds20 n k τ) (ρ i)) *
        aeval (inrInl34 p (ResGeo.PFC p) n)
          (eval19 (s := s) (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn:0 < n := by omega
  suffices h:WittVector.truncate n (WittVector.map
      (mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom
        (sf51 p n ρ i)) =
      WittVector.truncate n
        (wittVec48 p (ResGeo.PFC p) n (suppSup4 (explBds20 n k τ) (ρ i)) *
          aeval (inrInl34 p (ResGeo.PFC p) n)
            (eval19 (s := s) (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx: ∀ l:ι, WittVector.truncate n (WittVector.map
      (mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom
        (aevalId p (fun _:ι => n) (ResGeo.PFC p) l)) =
      WittVector.truncate n (inrInl34 (s := s) (φ := φ) p (ResGeo.PFC p) n (Sum.inl l)) *
        WittVector.truncate n (wittVec48 p (ResGeo.PFC p) n (explBds20 n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm:(aevalId p (fun _:ι => n) (ResGeo.PFC p) l).coeff m = X ⟨(l, (m:ℕ)), m.isLt⟩ := by
      simp [aevalId, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvP50, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (inrInl34 (s := s) (φ := φ) p (ResGeo.PFC p) n (Sum.inl l)) *
          WittVector.truncate n (wittVec48 p (ResGeo.PFC p) n (explBds20 n k τ l)))
          (ρ i) := by
        rw [sf51, mvP7, mvP7]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (evalEqSup (explBds20 n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ inrInl34 p (ResGeo.PFC p) n)
          (fun m => WittVector.truncate n (wittVec48 p (ResGeo.PFC p) n m))
          (fun m => wittTruncate3 hn m)).trans ?_
        rw [map_mul, mvP7]
/-- 逐点，把mvPPoly5化为系数 -/
theorem sf96 (hn:0 < n) (u:ℕ → φ → MvPolynomial ι ℤ) (i:κ)
    {j:ℕ} (_hj:j < n) :
    mvPPoly5 (ResGeo.PFC p) n hn ((sf35 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (inrInl34 p (ResGeo.PFC p) n)
        (eval19 (s := s) (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [sf35, mvP147]
  refine (WittVector.map_coeff (mvPPoly5 (ResGeo.PFC p) n hn).toRingHom _ j).symm.trans ?_
  have h: ⇑(WittVector.map (mvPPoly5 (ResGeo.PFC p) n hn).toRingHom) ∘
      aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) = inrInl34 p (ResGeo.PFC p) n :=
    funext (wittEqInrInl hn)
  rw [mvP7, h]
end ExpBd.IntegerRed
end
end

/- P.M05615 -/
section
open scoped BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
section
variable {ι φ:Type} {s:ℕ} {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {n k:ℕ} {hn:0 < n}
  {τ:ι → ℝ}
omit [Fact p.Prime] in
/-- 将prodA值化为m -/
private theorem prodA7 (m:ℕ) :
    prodA (φ := φ) (s := s) p n k τ (Finsupp.single (inlInr27 n hn) m) = m := by
  rw [prodA, Finsupp.weight_single]
  simp [inlInr27, inrInl7, inlInr45]
omit [Fact p.Prime] in
/-- 证明prodA保持加法 -/
private theorem prod158 (a b:ProjH (fun _:ExpCarrier3 ι φ s => n)) :
    prodA p n k τ (a+b) = prodA p n k τ a+prodA p n k τ b :=
  map_add _ a b
omit [Fact p.Prime] in
/-- 将suppMonomial25展开为系数和 -/
private theorem monomial52 (N:ℕ) (F:psIdl K (fun _:ExpCarrier3 ι φ s => n))
    {S:Finset (ProjH (fun _:ExpCarrier3 ι φ s => n))} (hS:F.support ⊆ S) :
    suppMonomial25 p K n k hn τ N F = ∑ a ∈ S,
      monomial (a+Finsupp.single (inlInr27 n hn) (N-prodA p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]
omit [Fact p.Prime] in
/-- 反证，将suppMonomial25化为和 -/
theorem add228 (N:ℕ) (F G:psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    suppMonomial25 p K n k hn τ N (F+G) =
      suppMonomial25 p K n k hn τ N F+suppMonomial25 p K n k hn τ N G := by
  classical
  have hS:(F+G).support ⊆ F.support ∪ G.support := by
    intro a ha
    by_contra h
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_union.mpr h)
    exact (mem_support_iff.mp ha) (by change F.coeff a + G.coeff a = 0; rw [notMem_support_iff.mp h₁, notMem_support_iff.mp h₂, add_zero])
  rw [monomial52 N _ hS,
    monomial52 N F Finset.subset_union_left,
    monomial52 N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _
omit [Fact p.Prime] in
/-- 将suppMonomial25化为数乘 -/
theorem monomialSmulEq (N:ℕ) (c:K) (F:psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    suppMonomial25 p K n k hn τ N (c • F) = c • suppMonomial25 p K n k hn τ N F := by
  rw [monomial52 N _ support_smul, suppMonomial25, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]
/-- 由toFun构造toFunMapAdd38 -/
private def toFunMapAdd38 (N:ℕ) :
    psIdl K (fun _:ExpCarrier3 ι φ s => n) →ₗ[K] psIdl K (fun _:ExpCarrier3 ι φ s => n) where
  toFun := suppMonomial25 p K n k hn τ N
  map_add' := add228 N
  map_smul' := monomialSmulEq N
omit [Fact p.Prime] in
/-- 将suppMonomial25展开为有限和 -/
private theorem sumIdentity_299P182 {α:Type*} (N:ℕ) (S:Finset α)
    (f:α → psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    suppMonomial25 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, suppMonomial25 p K n k hn τ N (f i) :=
  map_sum (toFunMapAdd38 (p := p) (k := k) (hn := hn) (τ := τ) N) f S
omit [Fact p.Prime] in
/-- 将suppMonomial25化为单项式 -/
private theorem monomialIdentity_33P182 (N:ℕ) (b:ProjH (fun _:ExpCarrier3 ι φ s => n)) (c:K) :
    suppMonomial25 p K n k hn τ N (monomial b c) =
      monomial (b+Finsupp.single (inlInr27 n hn) (N-prodA p n k τ b)) c := by
  classical
  rw [monomial52 N _ support_monomial_subset, Finset.sum_singleton]
  simp
omit [Fact p.Prime] in
/-- suppMonomial25属于restrictSupport -/
private theorem restrictSuppMem2 (N:ℕ) (F:psIdl K (fun _:ExpCarrier3 ι φ s => n))
    {S:Set (ProjH (fun _:ExpCarrier3 ι φ s => n))}
    (h: ∀ a ∈ F.support,
      a+Finsupp.single (inlInr27 n hn) (N-prodA p n k τ a) ∈ S) :
    suppMonomial25 p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha
omit [Fact p.Prime] in
/-- 推出prodA p n k τ a≤N -/
private theorem prodLeN {N:ℕ}
    {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)} (hF:F ∈ addMvP2 p K n k τ N)
    {a:ProjH (fun _:ExpCarrier3 ι φ s => n)} (ha:a ∈ F.support) :
    prodA p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
omit [Fact p.Prime] in
/-- 逐项，将suppMonomial25化为积 -/
theorem addEqMul17 {N N':ℕ} {F G:psIdl K (fun _:ExpCarrier3 ι φ s => n)}
    (hF:F ∈ addMvP2 p K n k τ N) (hG:G ∈ addMvP2 p K n k τ N') :
    suppMonomial25 p K n k hn τ (N+N') (F*G) =
      suppMonomial25 p K n k hn τ N F*suppMonomial25 p K n k hn τ N' G := by
  have hFG:F*G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a+b) (F.coeff a*G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, monomial52 N F subset_rfl,
    monomial52 N' G subset_rfl, Finset.sum_mul_sum, sumIdentity_299P182]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sumIdentity_299P182]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [monomialIdentity_33P182]
  have := prodLeN hF ha
  have := prodLeN hG hb
  rw [monomial_mul_monomial, prod158,
    show N+N'-(prodA p n k τ a+prodA p n k τ b) =
      (N-prodA p n k τ a)+(N'-prodA p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]
omit [Fact p.Prime] in
/-- 将suppMonomial25化为幂 -/
theorem inlInrApply (N:ℕ) :
    suppMonomial25 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (inlInr27 n hn)^N := by
  rw [← C_1, C_apply, monomialIdentity_33P182, X_pow_eq_monomial]
  simp [prodA]
omit [Fact p.Prime] in
/-- 化简证suppMonomial25属于sm237 -/
theorem memEqProdMem {N:ℕ} {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)}
    (hF:F ∈ addMvP2 p K n k τ N) :
    suppMonomial25 p K n k hn τ N F ∈ sm237 p K n k τ N := by
  refine restrictSuppMem2 N F fun a ha => ?_
  have := prodLeN hF ha
  simp only [Set.mem_ofPred_eq, prod158, prodA7]
  omega
/-- 清分母，将idlEqP化为和 -/
private theorem finsuppEqPow11 (ω:ExpCarrier3 ι φ s → ℝ)
    (a:ProjH (fun _:ExpCarrier3 ι φ s => n)) (m:ℕ) :
    idlEqP p ω (a+Finsupp.single (inlInr27 n hn) m) =
      idlEqP p ω a+m*(ω inrInl7/(p:ℝ)^(n-1)) := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have hpn:(p:ℝ)^n = (p:ℝ)^(n-1)*p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hRangeNotMem:natBd p (inlInr27 (ι := ι) (φ := φ) (s := s) n hn) = 1/(p:ℝ)^(n-1) := by
    simp only [natBd, inlInr27, zero_add, pow_one, hpn]
    field_simp
  rw [idlEqP, idlEqP, map_add, Finsupp.weight_single, nsmul_eq_mul, hRangeNotMem, mul_one_div]
  rfl
/-- suppMonomial25属于smDep -/
theorem smDepMem7 {N:ℕ} {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)} {d:ℝ}
    (hF:F ∈ smDep p _ K 1 d) :
    suppMonomial25 p K n k hn τ N F ∈ smDep p _ K 1 (d+N/(p:ℝ)^(n-1)) := by
  refine restrictSuppMem2 N F fun a ha => ?_
  have h1:idlEqP p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2:((N-prodA p n k τ a:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, finsuppEqPow11, Pi.one_apply, mul_one_div]
  gcongr
/-- 化简证suppMonomial25属于smDep -/
theorem smPredEq {N:ℕ} {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)}
    {d:ℝ}
    (hF:F ∈ smDep p _ K (inr10 (ι := ι) (φ := φ) (s := s)) d) :
    suppMonomial25 p K n k hn τ N F ∈ smDep p _ K inr10 d := by
  refine restrictSuppMem2 N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, finsuppEqPow11]
  simpa [inr10, inrInl7] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
omit [Fact p.Prime] in
/-- 推出lexA n k τ l=inlInr45 n k τ l -/
private theorem lex2 (l:ExpCarrier3 ι φ s) :
    lexA n k τ l = inlInr45 n k τ l := by
  rcases l with l | _ | _ <;> simp [lexA, inlInr45]
/-- 清分母，将idlEqP化为商 -/
private theorem lexEqProd (a:ProjH (fun _:ExpCarrier3 ι φ s => n)) :
    idlEqP p (lexA n k τ) a = (prodA p n k τ a:ℝ)/(p:ℝ)^(n-1) := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  simp only [idlEqP, prodA, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn:(p:ℝ)^n = (p:ℝ)^(n-1)*p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [natBd, lex2, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring
/-- 用外延性证属于smDep的判据 -/
theorem smIffPow (E:ℕ) (F:psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    F ∈ smDep p _ K (lexA n k τ) E ↔ F ∈ addMvP2 p K n k τ (p^(n-1)*E) := by
  have hp:(0:ℝ) < (p:ℝ)^(n-1) := by
    have := (Fact.out:p.Prime).pos
    positivity
  have hsetAux:{a:ProjH (fun _:ExpCarrier3 ι φ s => n) | idlEqP p (lexA n k τ) a ≤ E} =
      {a | prodA p n k τ a ≤ p^(n-1)*E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lexEqProd, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [smDep, addMvP2, hsetAux]
omit [Fact p.Prime] in
/-- 将mvPPoly5值化为monomial e c -/
private theorem monomial55 (e:ProjH (fun _:ExpCarrier3 ι φ s => n))
    (he:e (inlInr27 n hn) = 0) (m:ℕ) (c:K) :
    mvPPoly5 K n hn (monomial (e+Finsupp.single (inlInr27 n hn) m) c) = monomial e c := by
  have h1:mvPPoly5 K n hn (X (inlInr27 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [mvPPoly5]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, mvPPoly5, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvAux => ?_
  have:v ≠ inlInr27 n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp hvAux he
  simp [this]
omit [Fact p.Prime] in
/-- 逐项求suppMonomial25的值 -/
theorem gE33 {N:ℕ} {G:psIdl K (fun _:ExpCarrier3 ι φ s => n)}
    (hG:G ∈ sm237 p K n k τ N) :
    suppMonomial25 p K n k hn τ N (mvPPoly5 K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, sumIdentity_299P182]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw:prodA p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (inlInr27 n hn) b
  rw [← hsplit, prod158, prodA7] at hw
  conv_lhs => rw [← hsplit]
  rw [monomial55 _ Finsupp.erase_same, monomialIdentity_33P182,
    show N-prodA p n k τ (b.erase (inlInr27 n hn)) = b (inlInr27 n hn) by omega,
    hsplit]
end
end ExpBd.IntegerRed
end
end
