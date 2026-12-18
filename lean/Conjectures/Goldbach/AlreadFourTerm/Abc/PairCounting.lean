import Conjectures.Goldbach.AlreadFourTerm.Abc.RankWeights
import Conjectures.Goldbach.AlreadFourTerm.Abc.GradedMonomials
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M25011 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
namespace AllMapTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem rangeE {l : ι} (hl : 0 < dep l) : ∃ β : InrD dep, InrD.submatId β = l := ⟨⟨(l, 0), hl⟩, rfl⟩
theorem valueNeZero_336 (β : InrD dep) : (Pi.single β 1 : InrD dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this
theorem depNeZero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : InrD dep => ω (InrD.submatId β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := rangeE (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this
theorem univDistinct_3 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (InrD dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := rangeE (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (InrD dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this
theorem depthAux_9 {R : UFTopUnif} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : NatAbsMin R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → unifOnA) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.logLeRk2 (fun _ => (0 : ℝ)) = 0 := by
    simp only [UFTopUnif.logLeRk2, UFTopUnif.mvPIffHyperfilter, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l
section All
variable (s : UFRep) {R : UFTopUnif} {τ : ι → ℝ≥0}
theorem depAux_64 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) :
    (UFRep.M dep s (V := ι → unifOnA)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  have hNeA := univDistinct_3 (dep := dep) hd
  unfold UFRep.M
  split
  · rename_i h
    exact absurd h hNeA
  · rename_i β l h
    refine (sm6.smIffAll _ _ _).2 ⟨⟨⟨h0, Or.inl (valueNeZero_336 _)⟩, h0, Or.inr (valueNeZero_336 _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (valueNeZero_336 β')⟩, h0, Or.inr (valueNeZero_336 β')⟩
theorem depAux_57 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) :
    (UFRep.psIdl dep s (V := ι → unifOnA)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨depAux_64 s hd h0, (sm6.forAllD _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact depNeZero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (valueNeZero_336 β)⟩
theorem depGt_7 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) {V : Type} {Y : V → ι → unifOnA}
    (hY : ∀ v, NatAbsMin R τ (Y v)) {k : ℕ} {a : IhCases ι V} (ha : a.SrLam k) :
    (UFRep.S dep s (ptA Y a)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depAux_64 s hd h0, hY z, Or.inl ?_⟩, depAux_57 s hd h0⟩
    exact depNeZero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depAux_64 s hd h0, h0, Or.inr ?_⟩, depAux_57 s hd h0⟩
    exact depNeZero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'
end All
section Map
variable (s : UFRep) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf
theorem depAux_66 : (UFRep.M dep s (V := V)).map (DepTight.map f) = UFRep.M dep s := by
  unfold UFRep.M
  generalize (Finset.univ : Finset (InrD dep)).toList = L
  cases L with
  | nil => simp only [sm6.map, sm6.atomE2, DepTight.map, hf]
  | cons β l =>
    simp only [sm6.map, sm6.submodEq_52, List.map_map, Function.comp_def, sm6.accCardE2, sm6.atomE2, DepTight.map,
      UFRep.dep7, UFRep.intE, hf]
    rfl
theorem depAux_71 : (UFRep.psIdl dep s (V := V)).map (DepTight.map f) = UFRep.psIdl dep s := by
  have hM := depAux_66 (dep := dep) s f hf
  simp only [sm6.map] at hM
  simp only [UFRep.psIdl, sm6.map, sm6.accCardE2, hM]
  simp only [sm6.smId34, List.map_map, Function.comp_def, sm6.atomE2, DepTight.map, UFRep.intE, UFRep.evRange, hf]
theorem depEq_55 (b : IhCases ι V) : (UFRep.S dep s b).map (DepTight.map f) = UFRep.S dep s (ptA f b) := by
  have hM := depAux_66 (dep := dep) s f hf
  have hO := depAux_71 (dep := dep) s f hf
  simp only [sm6.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [UFRep.S, ptA, sm6.map, sm6.accCard3, sm6.accCardE2, hM, hO]
    rfl
  | c ω γ =>
    simp only [UFRep.S, ptA, sm6.map, sm6.accCard3, sm6.accCardE2, hM, hO]
    simp only [sm6.atomE2, DepTight.map, UFRep.evRange, hf]
end Map
theorem depEq_84 (s : UFRep) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : sm6 (IhCases ι U)) :
    (x.accCard fun a => UFRep.S dep s (ptA Y a)).map (DepTight.map f) =
      x.accCard fun a => UFRep.S dep s (ptA (fun v => f (Y v)) a) := by
  rw [sm6.map, sm6.accCardE]
  refine congrArg (sm6.accCard · x) (funext fun a => ?_)
  have e : ptA (fun v => f (Y v)) a = ptA f (ptA Y a) := by cases a <;> rfl
  rw [e, ← depEq_55 s f hf]
  rfl
theorem isLocalRingIffVal_3 (i m : ℕ) : residueFieldValSubring i m (0 : ι → unifOnA) = 0 := by
  funext l
  simp [residueFieldValSubring]
theorem relBound_88 {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) {V : Type} {Y : V → ι → unifOnA} (hY : ∀ v, NatAbsMin R τ (Y v)) {k : ℕ}
    {q : sm6 (IhCases ι V) × sm6 (IhCases ι V)} (hq : q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.filterPrimes, |RLat.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      RLat.rel (sub4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (sub4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have hred := W.red (q.1.accCard fun a => UFRep.S dep s (ptA Y a)) (q.2.accCard fun a => UFRep.S dep s (ptA Y a))
    (hq.1.accCard fun _ ha => depGt_7 s hd h0 hY ha) (hq.2.accCard fun _ ha => depGt_7 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 hred δ hδ] with p hp
  rw [depEq_84 s _ (isLocalRingIffVal_3 _ _), depEq_84 s _ (isLocalRingIffVal_3 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le
end AllMapTheory
open AllMapTheory in
theorem depHalfPos (X : mat7) : ArithCond_145 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η hNeA hDepPos_3 hτ hY default2 hη
  have hd : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  have h0 : NatAbsMin R τ 0 := depthAux_9 hτ
  obtain ⟨s, v₀, σ₀, hv₀, hDepHalfPos⟩ := hD dep R.n k 𝒲 (η / 2) hNeA hDepPos_3 default2 (half_pos hη)
  refine ⟨s, ?_⟩
  have hred := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    relBound_88 W s hd h0 hY (default2 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [hred, W.ex, W.facBd.eventually_ge_atTop σ₀, W.small 1] with p hp hex hbig finsuppSingle_53
  obtain ⟨hℓ, aevalAux_80⟩ := hDepHalfPos p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 hbig
    (by simpa using finsuppSingle_53)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (aevalAux_80 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
end Arithmetic.G
end
end
/- P.M27366 -/
section
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
theorem keyVal_3 (h : ∀ T : FinRules, T.ArBd → ValCond_31 T) : ComputableMonotoneCond := by
  intro T hT
  by_contra hNeA
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ intHt M ≤ T.k * J ∧ ¬ PrimeValCond T J y M := by
    intro i
    have hi : ¬ T.ValConj i i := fun hh => hNeA ⟨i, i, hh⟩
    simp only [FinRules.ValConj, not_forall, exists_prop] at hi
    obtain ⟨J, hJA, y, hy, M, hM, hlpAux, hc⟩ := hi
    exact ⟨J, y, M, hJA, hy, hM, hlpAux, hc⟩
  choose J y M hJA using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(hJA i).1, (hJA i).2.1, (hJA i).2.2.1, (hJA i).2.2.2.1⟩
  exact (hJA i).2.2.2.2 hi
theorem keyVal_2 (hD : DepSubmodCond PPM.matrixAux_219) (hL : DepMatrixCond_7 PPM.matrixAux_219) (hA : ArithCond_145 PPM.matrixAux_219)
    (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond :=
  keyVal_3 (hB hL (hA hD) hR)
theorem keyVal (hP : ∀ R : UFTopUnif, 0 < R.n → Nonempty (PPM.FSF PPM.matrixAux_219 R))
    (hD : DepSubmodCond PPM.matrixAux_219) (hW : ArithCond_154 PPM.matrixAux_219) (hA : ArithCond_145 PPM.matrixAux_219)
    (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond :=
  keyVal_2 hD (hW hP) hA hR hB
end Arithmetic.G
end
end
/- P.M04007 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (CardSubMemH smZMod57 smZMod56 fractionSr fIff degNeEval morGt srA eval3 evalEqZero3 BindD MatZeroLocus msMorGt)
namespace AtomsInter
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}
variable [Fintype B]
end Finite
section SubgroupCoreConditionCondition
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : srA B)
theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreConditionCondition
section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem depAux_104 (hι : Nonempty ι) (hDepPos_3 : ∀ l, 0 < dep l) : Nonempty (InrD dep) :=
  ⟨⟨(hι.some, 0), hDepPos_3 hι.some⟩⟩
end Blocks
section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
variable {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) (σ : ℝ)
variable {σ} {s : UFRep} {P : BindD} (hB : Nonempty (InrD dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA hN hΔ
end Atoms
section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}
variable (p dep) {V : Type} (N : ℝ)
theorem depEq_87 (hDepPos_3 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : IhCases ι V) :
    submodSubfield_11 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = submodSubfield_11 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (PPM.WCP.natEqPoly p dep _ N)
      (PPM.WCP.depE11 fun l _ =>
        PPM.WCP.wittVecE5 (zModZMOD (hDepPos_3 l) _))
  | c ω γ => rfl
theorem depEq_100 (hDepPos_3 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : sm6 (IhCases ι V)) :
    comapA p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = comapA p dep N y x x' := by
  have e : submodSubfield_11 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = submodSubfield_11 p dep N y :=
    funext (depEq_87 p dep N hDepPos_3 y)
  rw [comapA, comapA, e]
end Mirror
end AtomsInter
end Arithmetic.G
end
end
/- P.M99170 -/
section
namespace Arithmetic.E.ConstantFamily
theorem arithmeticComparisonConstant : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal :=
  arithmeticComparisonConstant_2 G.depDepE unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubmod_3 depMax cardMulNonneg
    depCond_3 maxNonneg oneLeMulOfOneLeOfOneLe_4 leAddLeftPosOfNeZero
end Arithmetic.E.ConstantFamily
end
/- P.M54061 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def elimTraceEnd_4 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => eisensteinSeriesUpperHalfPlane (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l
open Classical in
def elimTraceEnd_5 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end valBd9
def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1
def CardMvPoCond : Prop := MvPolyCardCond_23 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k),
    (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intHt (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC k : ℕ) : ℝ) * (intHt (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroH k ((Q + 1) * constantSizeC k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → MaxSubgroupCond x g τ γ →
    AdmRules (subgroupElim_2 ι κ φ n s k x) Q J q (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl) (elimTraceEnd_5 (s := s) (k := k) n e pl)
def MvPolyPrimeCond_13 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  ZMODH q ((p : ℤ) ^ n) y e z →
  (∀ v, ZMODH q ((p : ℤ) ^ n) (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v) (elimTraceEnd_5 (s := s) (k := k) n e pl v)
      (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)
end Arithmetic.E.ConstStmt
end
end
/- P.M90600 -/
section
open scoped BigOperators
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple
theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]
theorem powDvdEval_3 {ι : Type} [Fintype ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have hq0Aux : (q : ℚ) ≠ 0 := by
    rintro h
    exact hpq (by rw [show q = 0 by exact_mod_cast h]; exact dvd_zero _)
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with den12
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXEq_2
  have hN : N = 0 := by
    have h1 : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXEq_2]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D),
        prodEqSum_4 (q : ℚ) e d _ D (hW d hd)]
      have hy : ∀ i, (q : ℚ) ^ e i * ((y i : ℚ) / (q : ℚ) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)
      simp only [hy]
    have h2 : (N : ℚ) = 0 := by rw [h1, hP, mul_zero]
    exact_mod_cast h2
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, hXEq_2]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), prodEqSum_4 (q : ℤ) e d z D (hW d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hdvd : (p : ℤ) ^ n ∣ (q : ℤ) ^ D * eval z P := by
    rw [hN] at hcong
    exact (Int.modEq_zero_iff_dvd).mp hcong
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpq (Int.natCast_dvd_natCast.mpr h))
  exact hcop.dvd_of_dvd_mul_left hdvd
theorem arithmeticAux_68 : MvPolyPrimeCond_13 := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => powDvdEval_3 n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
    · simp only [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
  · simp only [elimTraceEnd_4, elimTraceEnd_5, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [eisensteinSeriesUpperHalfPlane]
end Arithmetic.E.ConstStmt
end
/- P.M94695 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
theorem Arithmetic.AbsCast.subIff6 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, toAffPt2 s := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 100 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 100 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
end toAffPt2
theorem Arithmetic.AbsCast.logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic.AbsCast.addLeSubring_8 n C₀ hm),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem Arithmetic.AbsCast.oneBd31 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end
end
end
/- P.M71132 -/
section
end
/- P.M57821 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
def ArithRulesCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArBd → 0 < J → Arithmetic.E.AdmRules T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J ∧ Arithmetic.intHt (y r.z f.ϖ) / J ≤ 1
def PrimeCond_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J
def ComputableArithCond_2 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (Arithmetic.E.constantM D P)
end Arithmetic.E.AtomRulesTh
end
/- P.M40448 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
namespace MemComplMemFinsetProdTheory
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
theorem supportEq_5 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
theorem depMembership_2 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
theorem depBound_8 (x y : ℝ) : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulDep ha hb
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx
theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y := fun _ hQ => qMemDep hQ h
theorem mulMemDep_10 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ M * smDep p dep K ω x) (hQ : Q ∈ smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * smDep p dep K ω x * smDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1
theorem mulMemDep_7 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ smDep p dep K ω x) (hQ : Q ∈ M * smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP
theorem mulMemDep_8 (A B : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ A * smDep p dep K ω x) (hQ : Q ∈ B * smDep p dep K ω y) : P * Q ∈ (A * B) * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * smDep p dep K ω x * (B * smDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1
theorem pMemDep (M : Submodule K (psIdl K dep)) {x y : ℝ} {P : psIdl K dep} (hP : P ∈ M * smDep p dep K ω x) (h : x ≤ y) :
    P ∈ M * smDep p dep K ω y :=
  xMemMul le_rfl (depBound h) hP
theorem pMemSubmodDep_5 (M : Submodule K (psIdl K dep)) {P : psIdl K dep} (hP : P ∈ M) : P ∈ M * smDep p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (depMembership_2 (p := p) (ω := ω))
theorem prodMemDep {α : Type} (S : Finset α) (f : α → psIdl K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ smDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ smDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulDep (h j (Finset.mem_insert_self _ _)) (ih fun i mvPolyAux_63 => h i (Finset.mem_insert_of_mem mvPolyAux_63))
end gen
section aevalEq_36
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
theorem depMembership_23 {α : Type} [DecidableEq α] (M : Submodule K (psIdl K dep)) (A : α → Submodule K (psIdl K dep))
    (y : α → psIdl K dep) {a b c e β : ℝ} (hAddBd15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ smDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * smDep p dep K ω a ⊔ M * smDep p dep K ω b) (hc : ∀ i, y i ∈ smDep p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ smDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * smDep p dep K ω (S.card * a) ⊔ M * smDep p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · have h1 : (1 : psIdl K dep) ∈ (1 : Submodule K (psIdl K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep (mulDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Aux, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1A, hy1, y2, hy2, hyyAux⟩ := Submodule.mem_sup.1 (hy j)
    have hDepEq_7 : x1 ∈ smDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvAux => mulDep (hIhy hu) hvAux) hx1
    have e1 : y j * (x1 + x2Aux) = y1A * x1 + y2 * x1 + y j * x2Aux := by rw [← hyyAux]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact pMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact pMemDep _ (mulMemDep_10 M hy2 hDepEq_7) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBd15 hn])
    · exact pMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)
theorem aevalEqPow_4 (U : Fin 2 → psIdl K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]
theorem addBound_46 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega
theorem aevalMemDep {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → psIdl K dep) (hU : ∀ i, U i ∈ smDep p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ smDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4]
  refine Submodule.smul_mem _ _ (qMemDep (mulDep (powDep (hU 0) _) (powDep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]
theorem powMemDep_3 (M : Submodule K (psIdl K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : psIdl K dep}
    (hu : u ∈ smDep p dep K ω e) (hu' : u' ∈ smDep p dep K ω e) (hd : u - u' ∈ M * smDep p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * smDep p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ smDep p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i mvPolyAux_63 => qMemDep (mulDep (powDep hu i) (powDep hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 mvPolyAux_63
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mulMemDep_10 M hd hs
theorem aevalMemDep_2 (M : Submodule K (psIdl K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → psIdl K dep)
    (hU : ∀ i, U i ∈ smDep p dep K ω e) (hU' : ∀ i, U' i ∈ smDep p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * smDep p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * smDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4, aevalEqPow_4, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  refine add_mem (pMemDep M (mulMemDep_10 M (powMemDep_3 M he (hU 0) (hU' 0) (hd 0) _) (powDep (hU 1) _)) ?_)
    (pMemDep M (mulMemDep_7 M (powDep (hU' 0) _) (powMemDep_3 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
end aevalEq_36
section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem grpOverMemSubmodDep_7 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : grpOver p dep K f ∈ smDep p dep K 1 δ :=
  SigDep.qDep (grpDep h0 hf)
theorem polynomialEq_10 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
theorem coeffEqWittVector_5 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl
theorem grpOverEqCoeff_2 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : Pt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
theorem grpOverEqAevalEq {r m : ℕ} (l : LtA r) : grpOver p (arithmeticAux_2 r m) K (X l) = (aevalId p (arithmeticAux_2 r m) K l).coeff 0 ^ p ^ m := by
  rw [grpOver, aeval_X]
  show (aevalId p (arithmeticAux_2 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]
variable (K) in
def mvPolyAux_760 (r : ℕ) : Fin 2 → MvPolynomial (LtA r) K := ![X LtA.a, X LtA.c - X LtA.a]
variable (K) in
def mvPolyAux_902 (r : ℕ) : Fin 2 → MvPolynomial (LtA r) K := ![X LtA.coeffGt ^ r * X LtA.aevalEqCoeff, X LtA.equivPerm_2 ^ r * X LtA.b0A]
theorem grpOverEq_37 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) (grpOver p (depA 2 (m + 1)) K h) = grpOver p (arithmeticAux_2 r m) K (aeval (mvPolyAux_902 K r) h) := by
  have key : (ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m)).comp (grpOver p (depA 2 (m + 1)) K) =
      (grpOver p (arithmeticAux_2 r m) K).comp (aeval (mvPolyAux_902 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, grpOverEqCoeff_2]
    fin_cases i
    · simp only [aevalEqCoeffGt, mvPolyAux_902, Fin.zero_eta, Matrix.cons_val_zero]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalEq, grpOverEqAevalEq]
      ring
    · simp only [aevalEqCoeffGt, mvPolyAux_902, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalEq, grpOverEqAevalEq]
      ring
  exact DFunLike.congr_fun key h
theorem castRingHomEqMvPoly_6 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (LtA r) K) = mvPolyAux_760 K r 0 - mvPolyAux_902 K r 0 := by
  simp [rel, mvPolyAux_760, mvPolyAux_902]
theorem castRingHomEqMvPoly_5 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (LtA r) K) = mvPolyAux_760 K r 1 - mvPolyAux_902 K r 1 := by
  simp [rel, mvPolyAux_760, mvPolyAux_902]
  ring
theorem mvPolyEqRename_3 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    mvPolyAux_63 K d r h i = rename (fun y => (y, i)) (aeval (mvPolyAux_760 K r) h) := by
  rw [polynomialEq_10, mvPolyAux_63]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [mvPolyAux_760]
theorem mvPolyIsHomog_63 {r : ℕ} (j : Fin 2) : (mvPolyAux_760 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
theorem mvPolyIsHomog_82 {r : ℕ} (j : Fin 2) : (mvPolyAux_902 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
theorem grpOverMemSubmodDep_33 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticAux_2 r m) K (mvPolyAux_760 K r j) ∈ smDep p (arithmeticAux_2 r m) K 1 1 := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolyIsHomog_63 (K := K) (r := r) j)
theorem grpOverMemSubmodDep_37 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticAux_2 r m) K (mvPolyAux_902 K r j) ∈ smDep p (arithmeticAux_2 r m) K 1 ((r : ℝ) + 1) := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolyIsHomog_82 (K := K) (r := r) j)
end copy
section cardFac
variable {p : ℕ} [Fact p.Prime]
theorem grpOverMemSubmod_13 (hR : PrimeCharPCond_15) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) - grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_902 _ r) h) ∈
      submodAux_76 p (APF.ResGeo.PFC p) r m k * smDep p (arithmeticAux_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [polynomialEq_10, polynomialEq_10]
  refine aevalMemDep_2 _ (by positivity) _ _ (fun i => qMemDep (grpOverMemSubmodDep_33 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => grpOverMemSubmodDep_37 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show mvPolyAux_760 (APF.ResGeo.PFC p) r ((fun i => i) ⟨0, by omega⟩) - mvPolyAux_902 _ r ((fun i => i) ⟨0, by omega⟩) =
      mvPolyAux_760 _ r 0 - mvPolyAux_902 _ r 0 from rfl, ← castRingHomEqMvPoly_6]
    exact pMemSubmodDep_5 _ (hR p r m k 2 hk)
  · rw [show mvPolyAux_760 (APF.ResGeo.PFC p) r ((fun i => i) ⟨1, by omega⟩) - mvPolyAux_902 _ r ((fun i => i) ⟨1, by omega⟩) =
      mvPolyAux_760 _ r 1 - mvPolyAux_902 _ r 1 from rfl, ← castRingHomEqMvPoly_5, map_add]
    exact pMemSubmodDep_5 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))
end cardFac
section qMemSubmodDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
theorem qMemSubmodDep_18 {Q : psIdl K (arithmeticAux_2 r m)} (ω : LtA r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff}) A) (h2 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.b0A}) A)
    (h3 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.coeffGt}) B) (h4 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.equivPerm_2}) B)
    (h5 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0) :
    Q ∈ smDep p (arithmeticAux_2 r m) K ω (ω LtA.aevalEqCoeff * A + ω LtA.b0A * A + ω LtA.coeffGt * B + ω LtA.equivPerm_2 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2 {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω LtA.aevalEqCoeff) (SigDep.valNonneg21 {LtA.aevalEqCoeff} x)
    have n2A := mul_nonneg (hω LtA.b0A) (SigDep.valNonneg21 {LtA.b0A} x)
    have toNNRealSubm := mul_nonneg (hω LtA.coeffGt) (SigDep.valNonneg21 {LtA.coeffGt} x)
    have powBdA3 := mul_nonneg (hω LtA.equivPerm_2) (SigDep.valNonneg21 {LtA.equivPerm_2} x)
    have addLePow := mul_nonneg hS (SigDep.valNonneg21 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x)
    by_cases hx : x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2} : Finset (LtA r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : valLtOne2 {LtA.aevalEqCoeff} (LtA.aevalEqCoeff : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n1 ⊢; linarith
      · have : valLtOne2 {LtA.b0A} (LtA.b0A : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n2A ⊢; linarith
      · have : valLtOne2 {LtA.coeffGt} (LtA.coeffGt : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at toNNRealSubm ⊢; linarith
      · have : valLtOne2 {LtA.equivPerm_2} (LtA.equivPerm_2 : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at powBdA3 ⊢; linarith
    · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x = 1 := by
        show (if x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupp.2 fun a ha => ?_
  have e : idlEqP p (fun x => ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2 {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x) a =
      ω LtA.aevalEqCoeff * idlEqP p (valLtOne2 {LtA.aevalEqCoeff}) a + ω LtA.b0A * idlEqP p (valLtOne2 {LtA.b0A}) a + ω LtA.coeffGt * idlEqP p (valLtOne2 {LtA.coeffGt}) a +
      ω LtA.equivPerm_2 * idlEqP p (valLtOne2 {LtA.equivPerm_2}) a + (∑ y, ω y) * idlEqP p (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) a := by
    simp only [supportEq_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1A := mul_le_mul_of_nonneg_left (depIffSupp.1 h1 a ha) (hω LtA.aevalEqCoeff)
  have k2A := mul_le_mul_of_nonneg_left (depIffSupp.1 h2 a ha) (hω LtA.b0A)
  have k3 := mul_le_mul_of_nonneg_left (depIffSupp.1 h3 a ha) (hω LtA.coeffGt)
  have k4 := mul_le_mul_of_nonneg_left (depIffSupp.1 h4 a ha) (hω LtA.equivPerm_2)
  have k5 := mul_le_mul_of_nonneg_left (depIffSupp.1 h5 a ha) hS
  have := suppLeSumLe (p := p) hle a
  rw [e] at this
  linarith
end qMemSubmodDep_18
theorem submodLeSubmodUniv {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r)) ≤ submodUniv_3 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : sm26 m * (l + 2 * s * r) ≤ sm26 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r))
      ≤ 2 * (sm26 m * (l + s)) + 2 * (sm26 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (sm26 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (sm26 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = submodUniv_3 r s l m := by unfold submodUniv_3; ring
def submodCoeffGt (r s l m : ℕ) (τ : LtA r → ℝ) : ℝ :=
  τ LtA.aevalEqCoeff * ((sm26 m * (l + s) : ℕ) : ℝ) + τ LtA.b0A * ((sm26 m * (l + s) : ℕ) : ℝ) +
    τ LtA.coeffGt * ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) + τ LtA.equivPerm_2 * ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ)
def submodSpanAux_7 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : LtA r → ℝ) : Set (psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) :=
  {Q | Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
      submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) ∧
    Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) ∧ Q ∈ smDep p (arithmeticAux_2 r m) _ τ (submodCoeffGt r s l m τ)}
section depAux_173
variable {p : ℕ} [Fact p.Prime]
theorem univAux_27 (r m : ℕ) (j : Fin 2) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m j) := by
  have hu : ∀ y : LtA r, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) y) := fun y =>
    (depMem3 (n := m + 1) Finset.univ y m).ofeqA (by simp)
  fin_cases j
  · exact (((hu LtA.coeffGt).pow r).mul (hu LtA.aevalEqCoeff)).ofeqA (by push_cast; ring)
  · exact (((hu LtA.equivPerm_2).pow r).mul (hu LtA.b0A)).ofeqA (by push_cast; ring)
theorem subfieldMemSubmod_6 (depAux_134 : PrimeSubfieldCond_19) (depAux_136 : PrimeSubfieldCond_24) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : submodUniv_3 r s l m ≤ k) (τ : LtA r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1))}
    (hx : x ∈ sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) x ∈
      Submodule.span (APF.ResGeo.PFC p) (submodSpanAux_7 p r s l m k τ) *
        smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ) := by
  have hspImpl : sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (APF.ResGeo.PFC p) (submodSpanAux_7 p r s l m k τ) *
        smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨Pt, hE, b1A, b2A, b3A, b4A, ptLePow⟩ := depAux_134 p r s l m P hr hl hp hP
    have hK := depAux_136 p r s l m k P Pt hr hl hp hk hP hE
    have coeff52 := qMemSubmodDep_18 (p := p) 1 (fun _ => zero_le_one) b1A b2A b3A b4A ptLePow
    have hKBound := submodLeSubmodUniv s l m hr
    have hEvalGtElim : Pt ∈ submodSpanAux_7 p r s l m k τ := by
      refine ⟨hK, qMemDep coeff52 ?_, qMemSubmodDep_18 τ hτ b1A b2A b3A b4A ptLePow⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (submodUniv_3 r s l m : ℝ) := by
        exact_mod_cast hKBound
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : LtA r, grpOver_2 p _ r m y ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 1 := fun y => by
      show grpOver p (arithmeticAux_2 r m) _ (X y) ∈ _
      simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (APF.ResGeo.PFC p) y)
    have hab : grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2 ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (1 + 1) :=
      mulDep (hX LtA.coeffGt) (hX LtA.equivPerm_2)
    have hCoeffBound_2 := SigDep.depMemDep (p := p) (dep := arithmeticAux_2 r m) (K := APF.ResGeo.PFC p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := aevalEqCoeffGt p _ r m) (univAux_27 r m) hA
    rw [show (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt *
        ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) A =
        Pt * ((grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m *
          ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span hEvalGtElim) (qMemDep (mulDep (powDep hab _) hCoeffBound_2) ?_)
    push_cast; linarith
  exact hspImpl hx
end depAux_173
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime]
theorem toLinearMapMembership_2 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx
theorem xMemArith {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (psIdl K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ} {x : psIdl K fun _ : ι => n}
    (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
theorem submodDepBound_26 (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 x).map (boxAux_3 p _ d r m i).toLinearMap ≤
      smDep p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (depAux_139 p d r m k i).2.2 1 x Q hQ
theorem boxMemSubmod_2 (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (S : Set (psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)))
    (a b : ℝ) {x : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)}
    (hx : x ∈ Submodule.span _ S * smDep p (arithmeticAux_2 r m) _ 1 a ⊔ submodAux_76 p (APF.ResGeo.PFC p) r m k * smDep p (arithmeticAux_2 r m) _ 1 b) :
    boxAux_3 p _ d r m i x ∈ Submodule.span _ ((boxAux_3 p _ d r m i).toLinearMap '' S) * smDep p (arithmeticAux_59 d r m) _ 1 a ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k * smDep p (arithmeticAux_59 d r m) _ 1 b := by
  obtain ⟨u, hu, v, hvAux, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := toLinearMapMembership_2 (boxAux_3 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact xMemMul le_rfl (submodDepBound_26 depAux_139 d r m k i a) this
  · exact xMemMul (depAux_139 p d r m k i).1 (submodDepBound_26 depAux_139 d r m k i b) (toLinearMapMembership_2 _ hvAux)
theorem boxMemSubmod (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)}
    (hQ : Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ G} ⊔ submodAux_76 p (APF.ResGeo.PFC p) r m k) *
      smDep p (arithmeticAux_2 r m) _ 1 x) :
    boxAux_3 p _ d r m i Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver p (arithmeticAux_59 d r m) _ (X (LtA.maxLeRange, i)) ^ G} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 x := by
  refine xMemMul ?_ (submodDepBound_26 depAux_139 d r m k i x) (toLinearMapMembership_2 (boxAux_3 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (depAux_139 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, grpOver_2, (depAux_139 p d r m k i).2.1, rename_X]
theorem depMembership_4 (d r m : ℕ) (y : LtA r × Fin d) :
    grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X y) ∈ smDep p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) 1 1 := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_59 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (APF.ResGeo.PFC p) y)
theorem prodMemSubfield {d r s l m κ k : ℕ} (τ : LtA r → ℝ)
    (hk : d * (submodUniv_3 r s l m + sm26 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → psIdl (APF.ResGeo.PFC p) (arithmeticAux_59 d r m))
    (hg : ∀ i, g i ∈ smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) ∧
      g i ∈ smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (submodCoeffGt r s l m τ) ∧
      g i ∈ (Submodule.span _ {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} ⊔
        submodAux_128 p _ d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m)) :
    ∏ i, g i ∈ submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (submodUniv_3 r s l m : ℝ) := Nat.cast_nonneg _
  have hValueEqZero_15 : (d : ℝ) * ((submodUniv_3 r s l m : ℝ) + ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (APF.ResGeo.PFC p)
      {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} ≤
      smDep p (arithmeticAux_59 d r m) _ 1 ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (qMemDep (powDep (depMembership_4 d r m (LtA.maxLeRange, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (APF.ResGeo.PFC p)
      {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} *
        smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) ⊔ submodAux_128 p _ d r m k * smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (depMembership_23 (submodAux_128 p _ d r m k) _ g (β := ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) + submodUniv_3 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1))) =
      (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r 0, i))) ^ germFilter d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine xMemArith (rr := aevalAevalEq_8 p _ d r m) (τ := fun x => τ x.1) (γ := gam d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r j, i))) ^ germFilter d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0Aux hG]
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gam, submodCoeffGt]
    push_cast; ring
  · obtain ⟨u, hu, v, hvAux, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (xMemMul ?_ (depBound (by nlinarith [mul_nonneg hd0Aux hG])) hu)
      (xMemMul (le_sup_right.trans le_sup_left) (depBound (by linarith)) hvAux)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left
end exMatDiagonal
theorem submodUnivBound {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (submodUniv_3 r s l m + 2 * submodUniv_2 r s l m + (r + 1) * δ) ≤ powEqMul d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by unfold submodUniv_3; ring
  have hg : submodUniv_2 r s l m ≤ r ^ 4 * (sm26 m * l) := by
    unfold submodUniv_2
    calc sm26 m * ((r - 1) * l - s * r) ≤ sm26 m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (sm26 m * l) := by ring
      _ ≤ r ^ 4 * (sm26 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (sm26 m * l) ≤ r ^ 4 * (sm26 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (sm26 m * (l + s)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have liftAux_38 : κ + 1 ≤ sgEquiv d κ (d + 1) := by
    unfold sgEquiv
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * sgEquiv d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) liftAux_38)
  have e2 : powEqMul d r s l m κ / 2 = d * (50 * (r ^ 4 * (sm26 m * (l + s + 1))) + 50 * r ^ 4 * sgEquiv d κ (d + 1)) := by
    unfold powEqMul
    rw [show 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (sm26 m * (l + s + 1))) + 50 * r ^ 4 * sgEquiv d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)
theorem submodUnivBound_2 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (submodUniv_3 r s l m + sm26 m * (l - (2 * s + 1))) ≤ powEqMul d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by unfold submodUniv_3; ring
  have h0 : sm26 m * (l - (2 * s + 1)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (sm26 m * (l + s)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : powEqMul d r s l m κ = d * (100 * (r ^ 4 * (sm26 m * (l + s + 1))) + 100 * (r ^ 4 * sgEquiv d κ (d + 1))) := by
    unfold powEqMul; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)
end MemComplMemFinsetProdTheory
open MemComplMemFinsetProdTheory in
theorem finrankBoundLeRfl : PrimeLocalResolutionDataCond := by
  intro dep135 hR depAux_139 depAux_134 depAux_136 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ hcert τ hτ
  obtain ⟨hr2Aux, -, hDep_14⟩ := dep135 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have hKBound : submodUniv_3 r s l m ≤ k := by omega
  have hk1Aux : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have honeA : grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) ∈
      Submodule.span _ (submodSpanAux_7 p r s l m k τ) * smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submodAux_76 p _ r m k * smDep p (arithmeticAux_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := subfieldMemSubmod_6 depAux_134 depAux_136 hr hl hrp hKBound τ hτ δ hcert
    rw [grpOverEq_37] at hE
    rw [← sub_add_cancel (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_902 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (grpOverMemSubmod_13 hR r m k hk1Aux h δ htd)) (Submodule.mem_sup_left hE)
  have hMinpolyEq_2 : grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (δ * 1) := by
    rw [polynomialEq_10]; exact aevalMemDep zero_le_one _ (fun j => grpOverMemSubmodDep_33 j) h δ htd
  have hyi : ∀ i, grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_63 _ d r h i) =
      boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) := fun i => by
    rw [mvPolyEqRename_3]; exact ((depAux_139 p d r m k i).2.1 _).symm
  have logHeightAux_9 : grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ 0) =
      ∏ i, boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [mvPolyAux_43]
  rw [logHeightAux_9]
  have hg0 : (0 : ℝ) ≤ submodUniv_2 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submodUniv_3 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hAevalEqNeZero := mul_nonneg hr0 hValueNonneg
  have coeffAux_62 : ∀ i, Submodule.span (APF.ResGeo.PFC p) ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ) ≤
      smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (depAux_139 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (depMembership_23 (submodAux_128 p _ d r m k) (fun i => Submodule.span _ ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ))
    (fun i => boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)))
    (β := (submodUniv_3 r s l m : ℝ) + (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) coeffAux_62
    (fun i => boxMemSubmod_2 depAux_139 d r m k i _ _ _ honeA) (fun i => (depAux_139 p d r m k i).2.2 1 _ _ hMinpolyEq_2) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (submodUnivBound s l m κ δ hd hr hδ)
  push_cast at hb
  have frobFp : ∏ i, Submodule.span (APF.ResGeo.PFC p) ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ) ≤
      submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prodMemSubfield τ ((submodUnivBound_2 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hEuclideanDomainEq_2⟩ := hg (Finset.mem_univ i)
    rw [← hEuclideanDomainEq_2]
    exact ⟨(depAux_139 p d r m k i).2.2 1 _ Q hQ.2.1, (depAux_139 p d r m k i).2.2 τ _ Q hQ.2.2, boxMemSubmod depAux_139 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, hvAux, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (xMemMul (frobFp.trans le_sup_left) (depBound ?_) hu) (xMemMul le_sup_right (depBound ?_) hvAux)
  · nlinarith [mul_nonneg hd0Aux hK0]
  · nlinarith
end Arithmetic.A
end
end
/- P.M37946 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
namespace MainPredTheory
section AnalyticAtH
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
theorem wittVec34 (c : ℤ) : WVD.AnalyticAtH Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WVD.AnalyticAtH.aevalIff
  | succ i ih => push_cast; exact ih.add WVD.AnalyticAtH.ackMem
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WVD.AnalyticAtH.ackMem.exAlgClos
theorem cardMembership_6 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WVD.AnalyticAtH Φ (γ i) m (c i)) : WVD.AnalyticAtH Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert i t mvPolyAux_63 ih =>
    rw [Finset.prod_insert mvPolyAux_63, Finset.sum_insert mvPolyAux_63]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
theorem totalEval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WVD.AnalyticAtH Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WVD.AnalyticAtH Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WVD.AnalyticAtH Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    cardMembership_6 _ fun n _ => (hU n).pow (a n)
  have h2 := (wittVec34 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WVD.AnalyticAtH.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2
omit [Fact p.Prime] in
theorem mvP7 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end AnalyticAtH
section MvPolyAevalCond
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def aevalEqAeval : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m)) := fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
def wittLow : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m)) := fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
theorem mvPolyEq : isoLin p K r m = ev (p := p) K (arithmeticAux_2 r m) (aevalEqAeval p K r m) := rfl
theorem mvPolyEq_663 : mvPolyAux_72 p K r m = ev (p := p) K (arithmeticAux_2 r m) (wittLow p K r m) := rfl
end MvPolyAevalCond
theorem mvPolyDistinct_3 (r : ℕ) : rel r 0 = X LtA.aevalEqCoeff - mvPolyAux_269 r := rfl
theorem relEqSub_6 (r : ℕ) : rel r 1 = X LtA.b0A - mvPolyAux_246 r := rfl
theorem aevalEq_432 {r : ℕ} {A : Type} [CommRing A] {f f' : LtA r → A}
    (h : ∀ y, y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A → f y = f' y) : aeval f (mvPolyAux_269 r) = aeval f' (mvPolyAux_269 r) ∧ aeval f (mvPolyAux_246 r) = aeval f' (mvPolyAux_246 r) := by
  have hu : ∀ v j, f (LtA.u v j) = f' (LtA.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (LtA.q i) = f' (LtA.q i) := fun i => h _ (by simp) (by simp)
  have halAux : f LtA.coeffGt = f' LtA.coeffGt := h _ (by simp) (by simp)
  have hbe : f LtA.equivPerm_2 = f' LtA.equivPerm_2 := h _ (by simp) (by simp)
  constructor <;> simp [mvPolyAux_269, mvPolyAux_246, rkEqSm, map_prod, hu, hq, halAux, hbe]
end MainPredTheory
namespace MainPredTheory
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
def truncateAux_5 (r : ℕ) : Finset (LtA r) := {LtA.aevalEqCoeff, LtA.b0A}
def truncateAux_6 (r : ℕ) (l : LtA r) : ℕ := if l ∈ truncateAux_5 r then 1 + 6 * r ^ 4 else 1
def truncateAux_4 (r : ℕ) (l : LtA r) : ℕ := if l ∈ truncateAux_5 r then 1 else 0
theorem truncateNe : (LtA.b0A : LtA r) ≠ LtA.aevalEqCoeff := by simp
theorem aevalEqEq_103 {y : LtA r} (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) : wittLow p K r m y = aevalId p (arithmeticAux_2 r m) K y := by
  simp [wittLow, ha, hb]
theorem aevalEqEq_102 {y : LtA r} (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) : aevalEqAeval p K r m y = aevalId p (arithmeticAux_2 r m) K y := by
  simp [aevalEqAeval, ha, hb]
theorem aevalEq_542 : wittLow p K r m LtA.aevalEqCoeff = aeval (aevalId p (arithmeticAux_2 r m) K) (rel r 0) := by
  simp [wittLow, mvPolyDistinct_3, map_sub]
theorem aevalEq_575 : wittLow p K r m LtA.b0A = aeval (aevalId p (arithmeticAux_2 r m) K) (rel r 1) := by
  simp [wittLow, relEqSub_6, map_sub, truncateNe]
theorem aevalEqEq_112 : aevalEqAeval p K r m LtA.aevalEqCoeff = aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r) := by
  simp [aevalEqAeval]
theorem aevalEqEq_143 : aevalEqAeval p K r m LtA.b0A = aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) := by
  simp [aevalEqAeval, truncateNe]
theorem mvPolyEqQ_4 (Q : psIdl K (arithmeticAux_2 r m)) : mvPolyAux_72 p K r m (isoLin p K r m Q) = Q := by
  set φ : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_2 r m) := (mvPolyAux_72 p K r m : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_2 r m)) with hφ
  set U := aevalId p (arithmeticAux_2 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (wittLow p K r m l) := fun l => wittVecE2 (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) l
  have hR : ∀ R : MvPolynomial (LtA r) ℤ, aeval (wittLow p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R toExt20
    rw [mvP7 (WittVector.map φ) U R, mvP7 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← mvP7 (WittVector.truncate (m + 1)) (wittLow p K r m) R, toExt20]
  have hRLeA := (aevalEq_432 (f := wittLow p K r m) (f' := U) fun y ha hb => aevalEqEq_103 ha hb)
  have h : ∀ l, WittVector.truncate (arithmeticAux_2 r m l) (Pt.map φ (aevalEqAeval p K r m) l) =
      WittVector.truncate (arithmeticAux_2 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (aevalEqAeval p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = LtA.aevalEqCoeff
    · subst ha
      rw [aevalEqEq_112, map_add, map_add, hR _ hRLeA.1, hT]
      rw [show wittLow p K r m LtA.aevalEqCoeff = U LtA.aevalEqCoeff - aeval U (mvPolyAux_269 r) by simp [wittLow, U], map_sub, sub_add_cancel]
    by_cases hb : l = LtA.b0A
    · subst hb
      rw [aevalEqEq_143, map_add, map_add, hR _ hRLeA.2, hT]
      rw [show wittLow p K r m LtA.b0A = U LtA.b0A - aeval U (mvPolyAux_246 r) by simp [wittLow, U, truncateNe], map_sub, sub_add_cancel]
    rw [aevalEqEq_102 ha hb, hT, aevalEqEq_103 ha hb]
  calc mvPolyAux_72 p K r m (isoLin p K r m Q) = ev K (arithmeticAux_2 r m) (Pt.map φ (aevalEqAeval p K r m)) Q := by
        rw [mvPolyEq]; exact sfE _ _ _
    _ = ev K (arithmeticAux_2 r m) U Q := by rw [evalId5L h]
    _ = Q := depEqQ Q
theorem mvPolyEqCoeff_42 (j : ℕ) (hj : j < m + 1) :
    mvPolyAux_72 p K r m (X ⟨(LtA.aevalEqCoeff, j), hj⟩) = (aevalAevalEq p K r m 0).coeff j := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(LtA.aevalEqCoeff, j), hj⟩).trans ?_
  show (wittLow p K r m LtA.aevalEqCoeff).coeff j = _
  rw [aevalEq_542]; rfl
theorem mvPolyEqCoeff_20 (j : ℕ) (hj : j < m + 1) :
    mvPolyAux_72 p K r m (X ⟨(LtA.b0A, j), hj⟩) = (aevalAevalEq p K r m 1).coeff j := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(LtA.b0A, j), hj⟩).trans ?_
  show (wittLow p K r m LtA.b0A).coeff j = _
  rw [aevalEq_575]; rfl
theorem mvPolyEq_363 (y : LtA r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) :
    mvPolyAux_72 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(y, j), hj⟩).trans ?_
  show (wittLow p K r m y).coeff j = _
  rw [aevalEqEq_103 ha hb]
  exact APF.PPM.WCP.DepVec.aevalIdL (p := p) (K := K) (dep := arithmeticAux_2 r m) (l := y) hj
end Main
end MainPredTheory
namespace MainPredTheory
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
theorem submodDepOut_2 {T : Finset (LtA r)} {g : LtA r → ℕ} {z : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m))}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) T) (g l) m (z l))
    {A : psIdl K (arithmeticAux_2 r m)} {γ : ℝ} (hA : A ∈ smDep p (arithmeticAux_2 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (arithmeticAux_2 r m) z A ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := depMem7 (Q := A) (dep4 p (arithmeticAux_2 r m) K (m + 1) T) SigDep.monotoneDep SigDep.algDep (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := depIffSupp.1 hA a ha
      rw [depE] at h2
      have e : ∑ l, (g l : ℝ) * ((domDeg p a l : ℝ) * p / (p : ℝ) ^ (arithmeticAux_2 r m l)) =
          (∑ l, (g l : ℝ) * (domDeg p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [arithmeticAux_2]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := SigDep.qDep4 (fun _ => le_rfl) h1
  refine depIffSupp.2 fun a ha => (depIffSupp.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _
theorem univGt (T : Finset (LtA r)) (l : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (aevalId p (arithmeticAux_2 r m) K l) :=
  (depMem3 (p := p) (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) T l m).ofeqA (by split_ifs <;> simp)
theorem depUniv_4 (l : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) 1 m (aevalId p (arithmeticAux_2 r m) K l) :=
  (univGt (p := p) (K := K) Finset.univ l).ofeqA (by simp)
theorem totalDegreeBound_61 (hr : 2 ≤ r) : (mvPolyAux_269 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvPolyAux_246 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have singleIdentity : mvPolyAux_269 r = X LtA.aevalEqCoeff - rel r 0 := by rw [mvPolyDistinct_3]; ring
  have evalIdentity : mvPolyAux_246 r = X LtA.b0A - rel r 1 := by rw [relEqSub_6]; ring
  constructor
  · rw [singleIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relAux_5 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [evalIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relAux_5 hr 1).1); rw [totalDegree_X]; exact h1
theorem depUniv_7 (f : MvPolynomial (LtA r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (aevalId p (arithmeticAux_2 r m) K) f) :=
  (totalEval SigDep.monotoneDep zero_le_one depUniv_4 f).mono SigDep.monotoneDep
    (by rw [mul_one]; exact_mod_cast hf)
theorem mvPolyMemSubmodDep_8 (hr : 2 ≤ r) (x : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K 1 x) :
    mvPolyAux_72 p K r m Q ∈ smDep p (arithmeticAux_2 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (wittLow p K r m l) := by
    intro l
    by_cases ha : l = LtA.aevalEqCoeff
    · subst ha; rw [aevalEq_542]; exact depUniv_7 _ (relAux_5 hr 0).1
    by_cases hb : l = LtA.b0A
    · subst hb; rw [aevalEq_575]; exact depUniv_7 _ (relAux_5 hr 1).1
    rw [aevalEqEq_103 ha hb]
    exact (depUniv_4 l).mono SigDep.monotoneDep h1
  have := SigDep.depMemDep (fun _ => le_rfl) hz hQ
  rw [mvPolyEq_663]
  convert this using 2
  push_cast; ring
theorem natDegreeLeTotalDegree_3 (hr : 2 ≤ r) (x y : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hy : 0 ≤ y) (hx : Q ∈ smDep p (arithmeticAux_2 r m) K 1 x)
    (hab : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y) :
    isoLin p K r m Q ∈ smDep p (arithmeticAux_2 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p K r m Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y := by
  set U := aevalId p (arithmeticAux_2 r m) K
  obtain ⟨hRLeA, hRb⟩ := totalDegreeBound_61 hr
  have h6Aux : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) (truncateAux_6 r l) m (aevalEqAeval p K r m l) := by
      intro l
      by_cases ha : l = LtA.aevalEqCoeff
      · subst ha
        have hg : ((truncateAux_6 r LtA.aevalEqCoeff : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateAux_6, truncateAux_5]
        rw [hg, aevalEqEq_112]
        refine ((depUniv_4 _).mono SigDep.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolyAux_269 r) hRLeA).mono SigDep.monotoneDep (by push_cast; linarith))
      by_cases hb : l = LtA.b0A
      · subst hb
        have hg : ((truncateAux_6 r LtA.b0A : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateAux_6, truncateAux_5]
        rw [hg, aevalEqEq_143]
        refine ((depUniv_4 _).mono SigDep.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolyAux_246 r) hRb).mono SigDep.monotoneDep (by push_cast; linarith))
      have hg : ((truncateAux_6 r l : ℕ) : ℤ) = 1 := by simp [truncateAux_6, truncateAux_5, ha, hb]
      rw [hg, aevalEqEq_102 ha hb]
      exact depUniv_4 l
    have hA : Q ∈ smDep p (arithmeticAux_2 r m) K (fun l => ((truncateAux_6 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine depIffSupp.2 fun a ha => ?_
      have h1 := depIffSupp.1 hx a ha
      have h2 := depIffSupp.1 hab a ha
      have e : idlEqP p (fun l => ((truncateAux_6 r l : ℕ) : ℝ)) a = idlEqP p 1 a + 6 * (r : ℝ) ^ 4 * idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a := by
        rw [depE, depE, depE, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) <;> simp [truncateAux_6, truncateAux_5, valLtOne2, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := submodDepOut_2 hz hA
    rw [SigDep.univEqOne] at this
    rw [mvPolyEq]; exact this
  · set U' : LtA r → WittVector p (psIdl K (arithmeticAux_2 r m)) := fun s => if s ∈ truncateAux_5 r then 0 else U s
    have hU' : ∀ s, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ truncateAux_5 r
      · simp only [U', if_pos hs]; exact WVD.AnalyticAtH.aevalIff
      · simp only [U', if_neg hs]; exact (univGt (truncateAux_5 r) s).ofeqA (by simp [hs])
    have hcong : ∀ y, y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A → U y = U' y := fun y ha hb => by simp [U', truncateAux_5, ha, hb]
    have h0 : ∀ R : MvPolynomial (LtA r) ℤ, aeval U R = aeval U' R →
        WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (totalEval SigDep.monotoneDep le_rfl hU' R).mono SigDep.monotoneDep (by simp)
    have hc := aevalEq_432 hcong
    have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) (truncateAux_4 r l) m (aevalEqAeval p K r m l) := by
      intro l
      by_cases ha : l = LtA.aevalEqCoeff
      · subst ha
        have hg : ((truncateAux_4 r LtA.aevalEqCoeff : ℕ) : ℤ) = 1 := by simp [truncateAux_4, truncateAux_5]
        rw [hg, aevalEqEq_112]
        exact ((univGt (truncateAux_5 r) _).ofeqA (by simp [truncateAux_5])).add (h0 _ hc.1)
      by_cases hb : l = LtA.b0A
      · subst hb
        have hg : ((truncateAux_4 r LtA.b0A : ℕ) : ℤ) = 1 := by simp [truncateAux_4, truncateAux_5]
        rw [hg, aevalEqEq_143]
        exact ((univGt (truncateAux_5 r) _).ofeqA (by simp [truncateAux_5])).add (h0 _ hc.2)
      rw [aevalEqEq_102 ha hb]
      exact (univGt (truncateAux_5 r) l).ofeqA (by simp [truncateAux_4])
    have hw : (fun l => ((truncateAux_4 r l : ℕ) : ℝ)) = valLtOne2 (truncateAux_5 r) := by
      funext l; simp only [truncateAux_4, valLtOne2]; split_ifs <;> simp
    have := submodDepOut_2 hz (hw ▸ hab)
    rw [mvPolyEq]; exact this
end TotalTop
end MainPredTheory
theorem truncateAux_3 : PrimeMvPolyCond_57 := by
  intro p _ r m hr
  refine ⟨fun Q => MainPredTheory.mvPolyEqQ_4 Q, fun j hj => ⟨MainPredTheory.mvPolyEqCoeff_42 j hj, MainPredTheory.mvPolyEqCoeff_20 j hj⟩,
    fun y j hj ha hb => MainPredTheory.mvPolyEq_363 y j hj ha hb, fun x Q _ hQ => MainPredTheory.mvPolyMemSubmodDep_8 hr x Q hQ,
    fun x y Q hy hx hab => MainPredTheory.natDegreeLeTotalDegree_3 hr x y Q hy hx hab⟩
end Arithmetic.A
end
end
/- P.M58091 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace FilterPosAddFilterNegSupportFilterTheory
section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
omit [Fact p.Prime] in
theorem finsuppWeightApplyEq {ω ω' : ι → ℝ} {a : ProjH dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    idlEqP p ω a = idlEqP p ω' a := by
  simp only [idlEqP, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hvAux => by rw [h v hvAux]
omit [Fact p.Prime] in
theorem valueEqZero_753 (a : ProjH dep) : idlEqP p (0 : ι → ℝ) a = 0 := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum]
theorem monomialMemSubmodDep_9 {K : Type} [Field K] (ω : ι → ℝ) (a : ProjH dep) {γ : ℝ} (h : idlEqP p ω a ≤ γ) :
    (monomial a (1 : K) : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h
theorem qMemDep_5 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep}
    (hQ : Q ∈ smDep p dep K ω γ) : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
end deg
def mvPolyAux_143 {r m : ℕ} (w : inrE (arithmeticAux_2 r m)) : inrE (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = LtA.b0A then 1 else 0, w.1.2), w.2⟩
theorem finsuppMapDomain_6 (p : ℕ) {r m : ℕ} (A : ProjH (arithmeticAux_2 r m)) :
    idlEqP p (1 : Fin 7 → ℝ) (Finsupp.mapDomain mvPolyAux_143 A) = idlEqP p (1 : LtA r → ℝ) A := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 prodEqMul; exact add_smul _ _ _
def E1Impl (p r m : ℕ) : ProjH (arithmeticAux_2 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (elimInr_44 (LtA.u v j)) ((ex r j - 1) * p ^ m)
theorem elimInr_72 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (elimInr_44 (m := m) (LtA.u v' j') : inrE (arithmeticAux_2 r m)) = elimInr_44 (LtA.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : inrE (arithmeticAux_2 r m) => w.1.1) h
    simpa [elimInr_44] using this
  · rintro ⟨rfl, rfl⟩; rfl
theorem powEq_844 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    E1Impl p r m (elimInr_44 (LtA.u v j)) = (ex r j - 1) * p ^ m := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, elimInr_72, ite_and]
theorem valueEqZero_1418 (p : ℕ) {r m : ℕ} (w : inrE (arithmeticAux_2 r m)) (hw : ∀ v j, elimInr_44 (LtA.u v j) ≠ w) :
    E1Impl p r m w = 0 := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]
theorem grpOverEqMonom_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    grpOver p (arithmeticAux_2 r m) K (map (Int.castRingHom K) (mvP4 r)) = monomial (E1Impl p r m) 1 := by
  simp only [E1Impl, monomial_sum_one, ← X_pow_eq_monomial, mvP4, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [grpOver, aeval_X, aevalId, WittVector.coeff_mk, arithmeticAux_2, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl
end FilterPosAddFilterNegSupportFilterTheory
open FilterPosAddFilterNegSupportFilterTheory in
theorem submodAux_440 : PrimeSubfieldCond_34 := by
  intro hR depAux_133 p _ r s l m k Q hr hl hk hQ1Aux hEvalEvalEq hZImpl
  obtain ⟨h1, h2, h3, h4, h5⟩ := depAux_133 p r m hr
  set D1 : ℝ := ((2 * sm26 m * (l + s) : ℕ) : ℝ) with hD1
  set EvalEvalCondition : ℕ := sm26 m * (l - (2 * s + 1)) with linearCombinationAux_4
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h3Aux : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4Impl : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hG0Aux : (EvalEvalCondition : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show EvalEvalCondition ≤ 2 * sm26 m * (l + s) by
      calc EvalEvalCondition ≤ sm26 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * sm26 m * (l + s) := by ring)
  have hKBound : ((submodUniv_3 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [submodUniv_3]; push_cast; ring
  have hkkImpl : ((submodUniv_3 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have hk1Aux : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold submodUniv_3
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold sm26; positivity)) (by omega))
  have colEqMemValSubring : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have hRangeEq_4 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have honeA : ∀ l' : LtA r, (0 : ℝ) ≤ (1 : LtA r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : ProjH (arithmeticAux_2 r m), (∀ w ∈ b.support, w.1.1 ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) →
      mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (mvPolyAux_72 p (APF.ResGeo.PFC p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (LtA.aevalEqCoeff : LtA r) ≠ LtA.b0A := by simp [LtA.aevalEqCoeff, LtA.b0A]
  have key : ∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Q).support,
      mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) ∈
        (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ EvalEvalCondition} ⊔
          submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) := by
    intro a ha
    obtain ⟨hs1, hs2Aux⟩ := h5 _ _ Q hD0 hQ1Aux hEvalEvalEq
    have hSupportFilter_2 := depIffSupp.1 hs1 a ha
    have hDistEq_8 := depIffSupp.1 hs2Aux a ha
    rw [hx] at hSupportFilter_2
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) := ⟨_, rfl⟩
    obtain ⟨R, hSmEqMaxSm⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) := ⟨_, rfl⟩
    have hAddEqFinsupp : A + R = a := by rw [hA, hSmEqMaxSm]; exact Finsupp.filter_pos_add_filter_neg a _
    have hByEq_575 : ∀ w ∈ A.support, w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportEqBy_10 : ∀ w ∈ R.support, w.1.1 ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) := by
      intro w hw; rw [hSmEqMaxSm, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportFilter : idlEqP p 1 A = idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a := by
      rw [← hAddEqFinsupp, mLeAdd, finsuppWeightApplyEq (ω' := 0) (a := R) (fun w hw => by simp [valLtOne2, hSupportEqBy_10 w hw]),
        valueEqZero_753, add_zero]
      exact finsuppWeightApplyEq fun w hw => by simp [valLtOne2, hByEq_575 w hw]
    have piSp : idlEqP p 1 a = idlEqP p 1 A + idlEqP p 1 R := by rw [← hAddEqFinsupp, mLeAdd]
    have hToNNRealEqCoeToNNReal_4 : 0 ≤ idlEqP p 1 A := degNonneg honeA A
    have hDegreeNonnegEq_3 : 0 ≤ idlEqP p 1 R := degNonneg honeA R
    have hdA : idlEqP p 1 A ≤ D1 := hSupportFilter ▸ hDistEq_8
    have hsplit : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) =
        mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : APF.ResGeo.PFC p) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, hAddEqFinsupp]
      rw [this, map_mul, hfix R hSupportEqBy_10]
    have hFinrankEqNatDegree_2 : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) ∈
        smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (6 * r ^ 4 * idlEqP p 1 A) :=
      h4 _ _ hToNNRealEqCoeToNNReal_4 (monomialMemSubmodDep_9 _ _ le_rfl)
    have hCoeffBound_2 : ev (APF.ResGeo.PFC p) (fun _ : Fin 7 => m + 1) (aevalAevalEq p (APF.ResGeo.PFC p) r m)
        (monomial (Finsupp.mapDomain mvPolyAux_143 A) 1) = mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (mvPolyAux_72 p (APF.ResGeo.PFC p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := hByEq_575 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((aevalAevalEq p _ r m (mvPolyAux_143 w).1.1).coeff w.1.2) ^ A w = mvPolyAux_72 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have hw2Aux : w = (⟨(LtA.aevalEqCoeff, w.1.2), w.2⟩ : inrE (arithmeticAux_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← hw2Aux] at e
          rw [e]
          simp only [mvPolyAux_143, hy, if_neg hab]
        · have hw2Aux : w = (⟨(LtA.b0A, w.1.2), w.2⟩ : inrE (arithmeticAux_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← hw2Aux] at e
          rw [e]
          simp only [mvPolyAux_143, hy, if_true]
      · intro b; simp
      · intro b m1 prodEqMul; exact pow_add _ _ _
    rcases hZImpl a ha with hz | hz
    ·
      have hmem : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k := by
        rw [← hCoeffBound_2]
        unfold submodAux_76 sm15
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain mvPolyAux_143 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact depIffSupp3.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppMapDomain_6, hSupportFilter]; exact hz
        · refine monomialMemSubmodDep_9 _ _ ?_
          rw [finsuppMapDomain_6]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomialMemSubmodDep_9 _ _ ?_)
      linarith
    ·
      obtain ⟨g, hgdef⟩ : ∃ g, g = grpOver p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (map (Int.castRingHom _) (mvP4 r)) :=
        ⟨_, rfl⟩
      have hle : EvalEvalCondition • E1Impl p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, elimInr_44 (LtA.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [powEq_844, hSmEqMaxSm, Finsupp.filter_apply, if_pos (by simp [elimInr_44])]
          by_cases he : 2 ≤ ex r j
          · calc EvalEvalCondition * ((ex r j - 1) * p ^ m) = (ex r j - 1) * EvalEvalCondition * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [valueEqZero_1418 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - EvalEvalCondition • E1Impl p r m := ⟨_, rfl⟩
      have hAddEqHR : EvalEvalCondition • E1Impl p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have hMonomEq_3 : (monomial R (1 : APF.ResGeo.PFC p) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) =
          g ^ EvalEvalCondition * monomial R' 1 := by
        rw [hgdef, grpOverEqMonom_2, monomial_pow, one_pow, monomial_mul, one_mul, hAddEqHR]
      have inrGt : idlEqP p 1 R = EvalEvalCondition * idlEqP p 1 (E1Impl p r m) + idlEqP p 1 R' := by
        rw [← hAddEqHR, mLeAdd]
        simp only [idlEqP, map_nsmul, nsmul_eq_mul]
      have hAlgebraMapEq_83 : 0 ≤ idlEqP p 1 (E1Impl p r m) := degNonneg honeA _
      have hDegreeNonnegEq : 0 ≤ idlEqP p 1 R' := degNonneg honeA _
      have hContinuousEqBy : grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 1 := by
        have := grpDep (p := p) (dep := arithmeticAux_2 r m) (K := APF.ResGeo.PFC p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (APF.ResGeo.PFC p) (LtA.maxLeRange : LtA r))
        exact depIffSupp.2 fun b hb => by rw [depIffSupp2.1 this b hb]; simp
      have hg : g ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (idlEqP p 1 (E1Impl p r m)) := by
        rw [hgdef, grpOverEqMonom_2]; exact monomialMemSubmodDep_9 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range EvalEvalCondition, grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ i * g ^ (EvalEvalCondition - 1 - i) :=
        ⟨_, rfl⟩
      have hgeom : S * (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g) = grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ EvalEvalCondition - g ^ EvalEvalCondition := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have hNatDegreeEq_15 : S ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (EvalEvalCondition + EvalEvalCondition * idlEqP p 1 (E1Impl p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i mvPolyAux_63 => ?_
        have hi' : i < EvalEvalCondition := Finset.mem_range.1 mvPolyAux_63
        refine qMemDep_5 ?_ (mulDep (powDep hContinuousEqBy i) (powDep hg (EvalEvalCondition - 1 - i)))
        have e1 : (i : ℝ) ≤ EvalEvalCondition := by exact_mod_cast hi'.le
        have e2 : ((EvalEvalCondition - 1 - i : ℕ) : ℝ) ≤ EvalEvalCondition := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have e3A := mul_le_mul_of_nonneg_right e2 hAlgebraMapEq_83
        linarith
      have hrel : grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k := by
        have := hR p r m k 6 hk1Aux
        have e6 : rel r 6 = X LtA.maxLeRange - mvP4 r := rfl
        rw [e6] at this
        simp only [map_sub, map_X] at this
        rw [hgdef]
        exact this
      have hc : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1 ∈
          smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (6 * r ^ 4 * idlEqP p 1 A + idlEqP p 1 R') :=
        mulDep hFinrankEqNatDegree_2 (monomialMemSubmodDep_9 _ _ le_rfl)
      have heq : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) =
          grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ EvalEvalCondition * (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1) -
          (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g) *
            (S * (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, hMonomEq_3]
        linear_combination (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1) * hgeom
      have IsNoetherianRingIsAlgCond : 6 * (r : ℝ) ^ 4 * idlEqP p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left hdA (by positivity)
      have valuationSubringAux_4 : (6 * (r : ℝ) ^ 4 - 1) * idlEqP p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left hdA (by linarith)
      have MatrixIntermediateFieldCond_4 : 0 ≤ (EvalEvalCondition : ℝ) * idlEqP p 1 (E1Impl p r m) := mul_nonneg (Nat.cast_nonneg _) hAlgebraMapEq_83
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (qMemDep_5 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (qMemDep_5 ?_ (mulDep hNatDegreeEq_15 hc)))
      · rw [hKBound]; nlinarith
      · rw [hKBound]; nlinarith
  rw [← h1 Q, (isoLin p (APF.ResGeo.PFC p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hmonAux : (monomial a ((isoLin p (APF.ResGeo.PFC p) r m Q).coeff a) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) =
      (isoLin p (APF.ResGeo.PFC p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)
end Arithmetic.A
end
end
/- P.M05060 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
namespace SigCoeffMonomMulTheory
theorem mvPolyEq_26 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem depEq_18 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : psIdl K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (aevalId p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun k => ?_) Q
  rw [Pt.map, mvPolyEq_26, mvPolyEq_26, mvPolyEq_26]
  congr 2
  funext i
  exact wittVecE2 (K := K) (dep := fun _ : ι => n) z i
theorem mBound_7 {ι : Type} {dep : ι → ℕ} {A : psIdl K dep} {v : inrE dep} {M : ℕ} (h : X v ^ M ∣ A) {a : ProjH dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := suppEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp
theorem finsuppMemSupport_2 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} (v : inrE dep) (k : ℕ) {a : ProjH dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha
theorem coeffDvdSig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : psIdl K (depA 2 (m + 1))} (hQ : ev K _ (sigA p K m v e) Q ∈ sm101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depA 2 (m + 1)) (fun k => sig v e z (SigDep.differentiableOnE k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigA p K m v e) Q := SigDep.powDvdA2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depA 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) = sig v e y (SigDep.differentiableOnE k) := by
    intro A _ y k
    have := SigDep.sigE v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sigA p K m v e = fun k => aeval (aevalId p (depA 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, depEq_18] at h2
  simp only [key] at h2
  exact h2
variable {r m : ℕ}
theorem aevalEqEq_51 (y : LtA r) : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (elimInr_44 y) := by
  simp [aevalId, WittVector.coeff_mk, elimInr_44]
theorem powEq_367 (y : LtA r) : grpOver_2 p K r m y = X (elimInr_44 y) ^ p ^ m := by
  rw [grpOver_2, grpOver, aeval_X, aevalEqEq_51]
  rfl
theorem polynomialEq_85 {y : LtA r} (h0 : y ≠ LtA.aevalEqCoeff) (h1 : y ≠ LtA.b0A) : isoLin p K r m (X (elimInr_44 y)) = X (elimInr_44 y) := by
  rw [isoLin, depEqCoeff]
  show (if y = LtA.aevalEqCoeff then _ else if y = LtA.b0A then _ else aevalId p (arithmeticAux_2 r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, aevalEqEq_51]
variable (p K r m) in
def algMap : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K LtA.coeffGt ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r),
    aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2 ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r)]
theorem addEq_1272 (P : psIdl K (depA 2 (m + 1))) :
    isoLin p K r m (ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P) = ev K (depA 2 (m + 1)) (algMap p K r m + aevalEqCoeffGt p K r m) P := by
  have h1 : aevalEqCoeffGt p K r m = fun k => aeval (aevalId p (arithmeticAux_2 r m) K)
      ((![X LtA.coeffGt ^ r * X LtA.aevalEqCoeff, X LtA.equivPerm_2 ^ r * X LtA.b0A] : Fin 2 → MvPolynomial (LtA r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [aevalEqCoeffGt]
  conv_lhs => rw [h1, isoLin, depEq_18]
  congr 2
  funext k
  fin_cases k
  · simp [algMap, aevalEqCoeffGt]
    ring
  · simp [algMap, aevalEqCoeffGt]
    ring
theorem univAux_27 (k : Fin 2) :
    WVD.AnalyticAtH (dep10 (arithmeticAux_2 r m) K (m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K)) (-1) m (aevalEqCoeffGt p K r m k) := by
  have h : ∀ y : LtA r, WVD.AnalyticAtH (dep10 (arithmeticAux_2 r m) K (m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K))
      (if y ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) then -1 else 0) m (aevalId p (arithmeticAux_2 r m) K y) := fun y => by
    have := depMem9 (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K) y
      (Nat.lt_succ_self m)
    simpa [Pt.map] using this
  fin_cases k
  · exact (((h LtA.coeffGt).pow r).mul (h LtA.aevalEqCoeff)).ofeqA (by simp)
  · exact (((h LtA.equivPerm_2).pow r).mul (h LtA.b0A)).ofeqA (by simp)
theorem sigEq_7 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (SigDep.differentiableOnE k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl
theorem aevalEq_835 {A : Type} [CommRing A] (w : LtA r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (LtA.u v j) ∧ ![w LtA.coeffGt ^ r * aeval w (mvPolyAux_269 r), w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r)] =
      fun k => sig v (ex r j) z (SigDep.differentiableOnE k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (rkEqSm r v) = w (LtA.u v j) ^ ex r j * c := by
    rw [rkEqSm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have singleIdentity : aeval w (mvPolyAux_269 r) = aeval w (rkEqSm r 0) *
      (aeval w (rkEqSm r 2) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 2)) := by
    simp only [mvPolyAux_269, map_mul, map_add, map_pow, aeval_X]
  have evalIdentity : aeval w (mvPolyAux_246 r) = aeval w (rkEqSm r 1) *
      (aeval w (rkEqSm r 2) * w (LtA.q 0) - w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 2)) := by
    simp only [mvPolyAux_246, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r), w (LtA.u 0 j), c * w LtA.coeffGt ^ r *
      (aeval w (rkEqSm r 2) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 2))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).1]
    congr 1
    rw [singleIdentity, hc]
    ring
  · refine ⟨![w LtA.coeffGt ^ r * aeval w (mvPolyAux_269 r), w (LtA.u 1 j), c * w LtA.equivPerm_2 ^ r *
      (aeval w (rkEqSm r 2) * w (LtA.q 0) - w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 2))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).2.1]
    congr 2
    rw [evalIdentity, hc]
    ring
  · refine ⟨![w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r), w (LtA.u 2 j), c *
      (w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 0))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).2.2]
    congr 1
    rw [singleIdentity, evalIdentity, hc]
    ring
theorem volumeEq (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m)),
    z 1 = aevalId p (arithmeticAux_2 r m) K (LtA.u v j) ∧ algMap p K r m = fun k => sig v (ex r j) z (SigDep.differentiableOnE k) :=
  aevalEq_835 (aevalId p (arithmeticAux_2 r m) K) v j
theorem logNonneg_22 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith
theorem SubmodElimInrCond.equivEqZero {s l : ℕ} {y : LtA r} (h0 : y ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) (h1 : ∀ v j, y ≠ LtA.u v j)
    {N : ℕ} {a : ProjH (arithmeticAux_2 r m)} (h : SubmodElimInrCond p r s l m (Finsupp.single (elimInr_44 y) N + a)) : SubmodElimInrCond p r s l m a := by
  rcases h with h | h
  · left
    have e : idlEqP p (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) (Finsupp.single (elimInr_44 (m := m) y) N) = 0 := by
      rw [idlEqP, Finsupp.weight_single]
      show N • (valLtOne2 _ y * _) = 0
      rw [valLtOne2, if_neg h0, zero_mul, smul_zero]
    rwa [mLeAdd, e, zero_add] at h
  · right
    intro v j hj
    have ne : elimInr_44 (m := m) (LtA.u v j) ≠ elimInr_44 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this
end SigCoeffMonomMulTheory
open SigCoeffMonomMulTheory
theorem outPrime_21 : PrimeSubfieldCond_39 := by
  classical
  intro p _ r s l m P Pt hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (isoLin p (APF.ResGeo.PFC p) r m) hE
  rw [addEq_1272, eval10 _ _ P subset_rfl, powEq_367, powEq_367, map_mul, map_pow, map_mul, map_pow, map_pow,
    polynomialEq_85 (by simp) (by simp), polynomialEq_85 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := finsuppMemSupport_2 (elimInr_44 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m)
    (finsuppMemSupport_2 (elimInr_44 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) ha)
  rw [← h1] at h2
  refine SubmodElimInrCond.equivEqZero (y := LtA.equivPerm_2) (N := p ^ m * submodUniv_2 r s l m) (by simp) (by simp)
    (SubmodElimInrCond.equivEqZero (y := LtA.coeffGt) (N := p ^ m * submodUniv_2 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (elimInr_44 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m) + (Finsupp.single (elimInr_44 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ idlEqP p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := suppEqAdd hI
    have h3 := SigDep.depMemSubmodDep_5 (dep := arithmeticAux_2 r m) (fun _ => le_rfl) (univAux_27 (p := p)
      (K := APF.ResGeo.PFC p) (r := r) (m := m)) I
    rw [depEqHom, AlgHom.id_apply] at h3
    have h4 := depIffSupp3.1 h3 c hc
    have h5 := degNonneg (p := p) (SigDep.valNonneg21 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) b
    rw [mLeAdd]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := volumeEq (p := p) (K := APF.ResGeo.PFC p) (m := m) v j
    have h3 := smIffSig.1 ((pMemSm.1 hP).2 v (ex r j) (by omega) (mulMemBall (by omega) j).2) I
    have h4 := coeffDvdSig (M := (ex r j - 1) * (sm26 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := logNonneg_22 (T := sm26 m) (e := ex r j) (l := l) (s := s) (m := m) (x := idlEqP p 1 I)
        (by rw [sm26]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [sm26] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, aevalEqEq_51, ← hb] at h4
    exact mBound_7 (h4.mul_right _) hI
end Arithmetic.A
end
end
/- P.M05198 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.WCP.SuppWt (isHomEqPow)
section totalDegreeMul_4
variable {K : Type} [Field K]
theorem totalDegreeLeN_5 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le
theorem totalDegreeLeN_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)
theorem mvPolyEqZero_105 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _
def mvPolyAux_944 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h
theorem mvPolyNeZero_57 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPolyAux_944 h ≠ 0 := by
  have hidAux : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun hidAux h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold mvPolyAux_944 at e
  rw [e, map_zero]
theorem mvPolyIsHomog_55 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolyAux_944 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvPolyAux_944] using this
def arithmeticAux_286 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → LtA r × Fin d := ![(LtA.a, i), (LtA.c, i)]
theorem renameEq_34 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (arithmeticAux_286 r i) (mvPolyAux_944 h) = mvPolyAux_63 K d r h i := by
  have : (rename (arithmeticAux_286 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [arithmeticAux_286]
  exact DFunLike.congr_fun this h
end totalDegreeMul_4
section totalDegreeMul_3
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)
def mvPolyAux_823 : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.t, i) * X (LtA.a, i) + X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i))
def mvPolyAux_785 (G k : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) * (G.choose k : MvPolynomial (LtA r × Fin d) K)
def mvPolyAux_731 (G : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j)
theorem mvPolyBound_59 : (mvPolyAux_823 K r i).totalDegree ≤ 2 := by
  unfold mvPolyAux_823
  have h1 := totalDegree_mul (X (LtA.t, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.a, i))
  have h2 := totalDegree_mul (X (LtA.s, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.c, i) - X (LtA.a, i))
  have h3 := totalDegree_sub (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.a, i))
  have h4 := totalDegree_add (X (LtA.t, i) * X (LtA.a, i) : MvPolynomial (LtA r × Fin d) K)
    (X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (LtA.t, i) * X (LtA.a, i) : MvPolynomial (LtA r × Fin d) K).totalDegree
      (X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5
theorem mvPolyLeG_2 {G k : ℕ} (hk : k ≤ G) : (mvPolyAux_785 K r i G k).totalDegree ≤ G := by
  unfold mvPolyAux_785
  have h1 := totalDegree_mul (X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) : MvPolynomial (LtA r × Fin d) K)
    (G.choose k : MvPolynomial (LtA r × Fin d) K)
  have h2 := totalDegree_mul (X (LtA.t, i) ^ k : MvPolynomial (LtA r × Fin d) K) (X (LtA.s, i) ^ (G - k))
  rw [mvPolyEqZero_105] at h1
  simp only [totalDegree_X_pow] at h2
  omega
theorem mvPolyBound_68 (G j : ℕ) (hj : j < G) :
    (X (LtA.s, i) * (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j)) : MvPolynomial (LtA r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j) : MvPolynomial (LtA r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (LtA.s, i) : MvPolynomial (LtA r × Fin d) K)
    (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (LtA.m, i) ^ j : MvPolynomial (LtA r × Fin d) K) (mvPolyAux_823 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (mvPolyAux_823 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (mvPolyBound_59 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega
theorem mvPolyLeMul_10 (G : ℕ) : (mvPolyAux_731 K r i G).totalDegree ≤ 2 * G :=
  totalDegreeLeN_4 _ _ _ fun j hj => (mvPolyBound_68 K r i G j (Finset.mem_range.mp hj)).2
theorem mvPolyLeMul_13 (G : ℕ) : (X (LtA.s, i) * mvPolyAux_731 K r i G).totalDegree ≤ 2 * G := by
  unfold mvPolyAux_731
  rw [Finset.mul_sum]
  exact totalDegreeLeN_4 _ _ _ fun j hj => (mvPolyBound_68 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)
end totalDegreeMul_3
section totalDegreeMul_5
variable {K : Type} [Field K] {d r : ℕ}
theorem addEq_877 (i : Fin d) :
    mvPolyAux_297 K d r 4 i = X (LtA.c, i) - (X (LtA.a, i) + X (LtA.b, i)) := by
  have : rel r 4 = X LtA.c - (X LtA.a + X LtA.b) := rfl
  simp [mvPolyAux_297, this]
theorem addEq_692 (i : Fin d) :
    mvPolyAux_297 K d r 5 i = X (LtA.m, i) - (X (LtA.s, i) * X (LtA.b, i) + X (LtA.t, i) * X (LtA.a, i)) := by
  have : rel r 5 = X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a) := rfl
  simp [mvPolyAux_297, this]
theorem powEqMvPoly_3 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (LtA r × Fin d) K)
    (hsum : mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ = X (LtA.c, i) ^ δ * mvPolyAux_823 K r i ^ G) :
    X (LtA.c, i) ^ δ * X (LtA.m, i) ^ G = mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ +
      mvPolyAux_297 K d r 4 i * (-(X (LtA.c, i) ^ δ * (X (LtA.s, i) * mvPolyAux_731 K r i G))) +
      mvPolyAux_297 K d r 5 i * (X (LtA.c, i) ^ δ * mvPolyAux_731 K r i G) := by
  have hg : mvPolyAux_731 K r i G * (X (LtA.m, i) - mvPolyAux_823 K r i) = X (LtA.m, i) ^ G - mvPolyAux_823 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [addEq_877, addEq_692]
  unfold mvPolyAux_823 at hsum hg
  linear_combination (-1 : MvPolynomial (LtA r × Fin d) K) * hsum - X (LtA.c, i) ^ δ * hg
theorem totalDegreeEqMvPoly_5 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (LtA r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ = X (LtA.c, i) ^ δ * mvPolyAux_823 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = mvPolyAux_944 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow (mvPolyNeZero_57 h0) (mvPolyIsHomog_55 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolyAux_785 K r i G k * rename (arithmeticAux_286 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolyAux_785 K r i G k * rename (arithmeticAux_286 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₁ k)))).trans (by omega))
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolyAux_823, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algMap6 := congrArg (rename (arithmeticAux_286 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : arithmeticAux_286 r i 0 = (LtA.a, i) := rfl
    have f1 : arithmeticAux_286 r i 1 = (LtA.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, renameEq_34, pairIdentity, f1] at algMap6
    unfold mvPolyAux_785
    simp only [mul_pow]
    linear_combination (-(X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (LtA r × Fin d) K))) * algMap6
theorem depthAux_2 : MvPolyIsHomogCond_16 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPoly_5 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (LtA.c, i) ^ δ * (X (LtA.s, i) * mvPolyAux_731 K r i G)), X (LtA.c, i) ^ δ * mvPolyAux_731 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, powEqMvPoly_3 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (LtA.c, i) ^ δ : MvPolynomial (LtA r × Fin d) K) (X (LtA.s, i) * mvPolyAux_731 K r i G)
    have := mvPolyLeMul_13 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (LtA.c, i) ^ δ : MvPolynomial (LtA r × Fin d) K) (mvPolyAux_731 K r i G)
    have := mvPolyLeMul_10 K r i G
    simp only [totalDegree_X_pow] at *
    omega
end totalDegreeMul_5
end Arithmetic.A
end
end
/- P.M04267 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
theorem depMembership_36 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
theorem qMemDep_14 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
theorem prodMemDep_5 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ smDep p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using depMembership_36 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self a s)) (ih fun i mvPolyAux_63 => h i (Finset.mem_insert_of_mem mvPolyAux_63))
theorem depMembership_37 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] psIdl K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ smDep p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ smDep p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdegAux : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hdegAux, Finset.sum_mul]
  exact prodMemDep_5 _ _ _ fun i _ => by rw [map_pow]; exact powDep (hX i) (e i)
omit [Fact p.Prime] in
theorem finsuppEqMul_6 (ω : ι → ℝ) (v : inrE dep) (k : ℕ) :
    idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
variable {m : ℕ}
theorem addMembership_34 (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p (fun _ : ι => m + 1) K ω (ω l) := by
  have hvAux : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : grpOver p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), hvAux⟩ : inrE (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [grpOver, aeval_X, DepVec.aevalIdL (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) hvAux]
    rfl
  rw [e]
  refine depIffSupp.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (finsuppEqMul_6 (p := p) ω _ _).trans ?_
  simp only [natBd, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring
end gen
section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}
theorem mulMembership_60 (ω : LtA r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (LtA.a, i) ≤ M) (hc : ω (LtA.c, i) ≤ M) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_63 K d r h i) ∈ smDep p (arithmeticAux_59 d r m) K ω (δ * M) := by
  refine depMembership_37 ((grpOver p (arithmeticAux_59 d r m) K).comp (aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.a, i))
  · simpa using Submodule.sub_mem _ (qMemDep_14 hc (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i)))
      (qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.a, i)))
theorem univMembership_10 (ω : LtA r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_82 K d r κ δ i) ∈ smDep p (arithmeticAux_59 d r m) K ω
      (δ * ω (LtA.c, i) + (subgroupEquivMvPoly d κ i : ℝ) * (ω (LtA.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtA.c, i'))) := by
  simp only [mvPolyAux_82, map_mul, map_pow, map_prod]
  have hP := prodMemDep_5 (p := p) (Finset.univ.erase i) (fun i' => grpOver p (arithmeticAux_59 d r m) K (X (LtA.c, i')))
    (fun i' => ω (LtA.c, i')) fun i' _ => addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i')
  have := mulDep (mulDep (powDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i)) δ)
    (powDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.m, i)) (subgroupEquivMvPoly d κ i))) (powDep hP (subgroupEquivMvPoly d κ i))
  convert this using 2
  ring
theorem univEqRange_3 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
theorem univEqMul_4 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
theorem univEqMul_5 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp
theorem univMembership_11 (ω : LtA r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (LtA.a, i) ≤ M) (hc : ∀ i, ω (LtA.c, i) ≤ M)
    (hE : ∀ i, ω (LtA.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtA.c, i') ≤ E) (j : ℕ) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_43 K d r h κ δ j) ∈ smDep p (arithmeticAux_59 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (subgroupEquivMvPoly d κ i : ℝ)) := by
  rw [mvPolyAux_43, map_mul, map_prod, map_prod]
  have h1 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_63 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => mulMembership_60 ω h hh i (ha i) (hc i)
  have h2 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_82 K d r κ δ i)) (fun i => (δ : ℝ) * M + (subgroupEquivMvPoly d κ i : ℝ) * E)
    fun i _ => qMemDep_14 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (univMembership_10 ω κ δ i)
  refine qMemDep_14 (le_of_eq ?_) (mulDep h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, univEqMul_5, ← Finset.sum_mul]
  ring
end F
theorem univFilter_46 : PrimeMvPolyCond_48 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 hjd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (subgroupEquivMvPoly d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (sgEquiv d κ (k + 1) : ℝ) :=
    univEqRange_3 hjd (fun k => (sgEquiv d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := univMembership_11 (p := p) (K := APF.ResGeo.PFC p) (r := r) (m := m) (1 : LtA r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [univEqMul_4 hd]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    rw [hsum]
    have h1 := rangeLeSubgroupEquiv hd κ (j + 1)
    have h2 := subgroupEquivBound hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := addLeSubgroupEquiv hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      have h6Aux : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1)) h6Aux
      unfold powEqMul
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), sgEquiv d κ (k + 1) ≤ powEqMul d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), sgEquiv d κ (k + 1) : ℕ) : ℝ) ≤ (powEqMul d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) := (hτ _).trans (le_max_left _ _)
    have H := univMembership_11 (p := p) (K := APF.ResGeo.PFC p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ LtA.a) (max (τ LtA.b) (τ LtA.c))) (E := ((d : ℝ) - 1) * τ LtA.c + τ LtA.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [univEqMul_4 hd i]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    simp only [gam]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) ≤ d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith
end Arithmetic.A
end
end
