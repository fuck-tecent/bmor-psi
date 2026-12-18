import Conjectures.Goldbach.AlreadRationalInjection.Foundation.WittCellGeometry

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：复用有理数根基界及数域判别式估计的移植成果，重排依赖，适配 4.36.0，补充中文说明。
每节编号对应 Arithmetic/project-13/src 中同名原文件，供第三项目的有理数单射证明使用。
-/

/-! 比较秩并估计盒中的点数。 -/

/- P.M17319 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
namespace MatZeroLocus
variable (X : MatZeroLocus p Ω j κ)
/-- 证明 X.C.cell E ≤ X.C.cell F。 -/
private theorem expLeRange {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF h.eventuallySubset
omit [Fintype B] [DecidableEq B] in
/-- 证明 Measurable fun ω : srA B => (ω β).1。 -/
private theorem msGt24 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
/-- 给出 X.algIndepEqZero P (X.C.cell E) 的上界。 -/
private theorem cellBd2 (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
/-- 用ω定义 rHBd。 -/
private def rHBd (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 证明 (rHBd p P D H) 的集合的可测性。 -/
private theorem msSet20 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (rHBd p P D H) := by
  have m : Measurable (mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
/-- 给出 box 的逐点定义。 -/
private def box (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
/-- 用线性估计证明 ω ∈ rHBd p P D (box B p P D)。 -/
private theorem boxMem4 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) : ω ∈ rHBd p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega
end MatZeroLocus
namespace SACell
variable {X : MatZeroLocus p Ω j κ} {D c : ℕ} (u : SACell X D c) (P : BindD)
end SACell
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 用线性估计证明 |P.y ω β * (p : ℝ) ^ D - h| < 1。 -/
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
/-- 给出 (h : ℝ) 的上界。 -/
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 清除分母后证明 |P.y ω β - comapA p j D d β| ≤ 2。 -/
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
namespace LiftSubLiftInfCellData
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
/-- 改写后证明 g.lift 的单调性。 -/
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写后证明 g.lift ⊥ = ⊥。 -/
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftSubLiftInfCellData
/-- 用线性估计证明 rank (X.algIndepEqZero P S) ≤ 1。 -/
private theorem MatZeroLocus.oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 求出 degNeEval (eval3 T) 0 ω 的等价表达式。 -/
private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Mod
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 改写后证明差的比较关系。 -/
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
/-- 给出 w.G.midFldGt H 的上界。 -/
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : MatZeroLocus.rHBd p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBd2 P (MatZeroLocus.msSet20 P D H) hF h)
/-- 给出 g.a.G.midFldGt {d} 的上界。 -/
private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
/-- 给出 g.lift (X.algIndepEqZero P (X.C.cell E)) 的上界。 -/
private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBd2 P hE (MatZeroLocus.msSet20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatZeroLocus.boxMem4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
/-- 用反证法证明 comapA p j D d β ≤ P.R + P.Δ + 2。 -/
private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, g.liftEqSucc, le_bot_iff, SASupp.midFldGt, SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this
/-- 逐步推得g.a.G.midFldGt的比较关系。 -/
private theorem move (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod
/-- 逐步推得 (distLeAdd X P D) 的非空性。 -/
theorem atTopAux_4 (X : MatZeroLocus p Ω j κ) {P : BindD} (hP : P.SrLam j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SACell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := g.mono.comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩
end APF.PPM.WittGeo
end
end

/- P.M06566 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐点验证 (WittDualLift p T D N) 的非空性。 -/
theorem depSurj {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] {T : WCP.ProjH (WCP.elimInrDep dep) →₀ A} {D : ℕ}
    (h : WCP.SmBd p (midCl p) T) (hCutEqMin : ∀ I (β : WCP.inrE dep), p ^ (D + β.1.2 + 1) ≤ WCP.domDeg p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (WittDualLift p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WCP.liftE5 p dep (midCl p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hCutEqMin
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := midCl p) ν fun β β' => RestrictRight.commute9 h (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π N) {a | WCP.finsuppWt p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩
/-- 用反证法证明 m.a.T I = 0。 -/
theorem distLeAdd.evRange {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
    {X : MatZeroLocus p Ω j κ} {P : BindD} {D : ℕ} (m : distLeAdd X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WCP.ProjH (elimInrDep j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WCP.domDeg p I β) : m.a.T I = 0 := by
  refine RestrictRight.fEqZero5 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WCP.domDeg p I) = 0 := by
    by_contra hNeA
    have top := m.top _ hNeA β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WCP.domDeg p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [comapA, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.hMulEqAdd_2, zero, zero_mul]
namespace SrCan
variable (S : SrCan dep)
/-- 用WittGeo.comapA定义 comapA。 -/
abbrev comapA (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : ℝ := WittGeo.comapA S.p (fIff dep) S.ddA d β
/-- 用线性估计证明 S.P.ε ≤ 1 / 100。 -/
private theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe]
/-- 用线性估计证明 S.P.Δ 为正。 -/
private theorem valuePos_163 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.facBd]) S.ok.ε_pos.le
/-- 证明 (0 : ℝ) < S.p。 -/
private theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
/-- 用线性估计证明 S.P.N 为正。 -/
theorem valPos7 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.variableChangeEq, S.valuePos_163]) S.ok.ε_pos.le
/-- 用多项式估计证明 8 ≤ S.P.Δ。 -/
theorem factorialBoundValuePosLe : 8 ≤ S.P.Δ := by nlinarith [S.ok.facBd, S.cardDepLe, S.valuePos_163]
/-- 用线性估计证明 S.P.N ≤ S.p。 -/
theorem cutValuePosLe : S.P.N ≤ S.p := by linarith [S.ok.hMulBound_2, S.cut, S.valuePos_163, S.valPos7]
/-- 证明 S.elimInrDep_6 为正。 -/
theorem valuePos_41 : 0 < S.elimInrDep_6 := Finset.prod_pos fun _ _ => pow_pos S.castPosOutLt _
/-- 用反证法证明 S.X.smMat5 S.P ≤ S.X.psIdl S.P。 -/
theorem diffEventuallySubsetLe : S.X.smMat5 S.P ≤ S.X.psIdl S.P := by
  refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) S.P.msSetSr3
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.hMulBound_2, S.valPos7]
/-- 证明 S.X.psIdl S.P ≤ S.X.M S.P。 -/
theorem interSubsetLeftEventuallyLELe : S.X.psIdl S.P ≤ S.X.M S.P :=
  S.X.C.cellBd S.P.msSetSr3 S.P.msSetSr Set.inter_subset_left.eventuallySubset
/-- 求出 S.P.sr28 \ S.P.sr50 的等价表达式。 -/
private theorem depEq_61 : S.P.sr28 \ S.P.sr50 = S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N) := by
  ext ω
  simp only [BindD.sr50, BindD.sr28, BindD.subringAux_55, BindD.sr49, coeffCond, CoeffEvalH, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hO' := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hO' (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hO' (.inr h)⟩
  · rintro ⟨hvAux, hx, hN⟩
    refine ⟨fun β => ⟨(hvAux β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hvAux β).2.not_ge h
    · exact hN.not_ge h
/-- 求出 S.X.analyticAtA S.P 的等价表达式。 -/
theorem analyticAtEqDep : S.X.analyticAtA S.P = (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [← S.depEq_61, measureReal_sdiff (s₂ := S.P.sr50) Set.inter_subset_left S.P.msSetSr3, MatZeroLocus.analyticAtA, RLat.rel,
    inf_eq_right.2 S.interSubsetLeftEventuallyLELe, MatZeroLocus.M, MatZeroLocus.psIdl, S.X.C.hCellEqReal _ S.P.msSetSr,
    S.X.C.hCellEqReal _ S.P.msSetSr3, S.X.law]
/-- 用线性估计证明有限类型的基数的比较关系。 -/
theorem analyticAtLeCard : |S.X.analyticAtA S.P - S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)| ≤
    10 * Fintype.card (WCP.inrE dep) * S.P.ε * (S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [S.analyticAtEqDep]
  refine S.ok.hMulBound_9 _ (measurableSetAux_3 _ _ _) fun x hx β => ⟨(singleLeSumMemUnivMem _ _ _ x hx β).1, ?_⟩
  linarith [(singleLeSumMemUnivMem _ _ _ x hx β).2, S.valPos7]
/-- 以 2 * S.X.analyticAtA S.P 为上界。 -/
private theorem volumeLeAnalyticAt_3 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have hvAux := (mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)).le
  have hε : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hvAux]
/-- 用线性估计证明 S.X.analyticAtA S.P 为正。 -/
theorem analyticAtPos : 0 < S.X.analyticAtA S.P := by
  linarith [S.volumeLeAnalyticAt_3, mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)]
/-- 给出 S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) 的上界。 -/
theorem cardLeAnalyticAt_2 : S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) ≤ 2 * S.X.analyticAtA S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cardLeVolume S.valPos7)) S.ok.r_pos.le).trans S.volumeLeAnalyticAt_3
  rcases Nat.eq_zero_or_pos (Fintype.card (WCP.inrE dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.valuePos_163.le ?_ _
    have hε : S.P.ε * Fintype.card (WCP.inrE dep) ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.variableChangeEq]
    nlinarith [S.valPos7]
/-- 借助整数运算证明乘方的等价条件。 -/
theorem toCMemIntegralBound {t d : WCP.inrE dep → ℕ} : d ∈ S.intBd t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.ddA := pow_pos S.castPosOutLt _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.castPosOutLt _
  have e : S.comapA d β = d β / S.p ^ S.ddA / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
/-- 改写后证明乘方的等价条件。 -/
theorem integralBoundIff_8 {t d : WCP.inrE dep → ℕ} (s : WCP.inrE dep → ℕ) : d + S.p ^ S.ddA • s ∈ S.intBd (t + s) ↔ d ∈ S.intBd t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
/-- 逐点验证 t = t'。 -/
private theorem tEq_25 {t t' d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (h' : d ∈ S.intBd t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)
/-- 以 S.m.lift (S.X.psIdl S.P) 为上界。 -/
theorem cardLeLift : S.m.a.G.midFldGt {d | S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA d β} ≤
    S.m.lift (S.X.psIdl S.P) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  have measGt : MeasurableSet {ω : srA (WCP.inrE dep) | ∀ β, |S.P.y ω β - S.comapA d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs) measurable_const
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) S.P.msSetSr3 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hvAux, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hvAux β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.comapA d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hvAux β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.comapA d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
/-- 给出 S.m.lift (S.X.psIdl S.P) 的上界。 -/
theorem liftLeCard_2 : S.m.lift (S.X.psIdl S.P) ≤ S.m.a.G.midFldGt {d | S.P.N - 2 * Fintype.card (WCP.inrE dep) ≤ ∑ β, S.comapA d β} := by
  refine (S.m.liftLeComap _ S.P.msSetSr3).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hvAux, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hvAux β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.comapA d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hvAux β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.comapA d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  change S.P.N - 2 * Fintype.card (WCP.inrE dep) ≤ ∑ β, S.comapA d β
  linarith only [hN, all]
variable {S}
/-- 改写后证明 S.MatAlg (s + s') (f * g)。 -/
theorem MatAlg.mul {s s' : WCP.inrE dep → ℕ} {f g} (h : S.MatAlg s f) (h' : S.MatAlg s' g) : S.MatAlg (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
/-- 证明 (S.oneLeVal t).sub3 f ≤ S.oneLeVal (t + s)。 -/
theorem MatAlg.oneLeVal {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (t : WCP.inrE dep → ℕ) :
    (S.oneLeVal t).sub3 f ≤ S.oneLeVal (t + s) :=
  RestrictRight.hneSuppLe _ h fun _ hd => (S.integralBoundIff_8 s).2 hd
/-- 用归纳法证明 S.MatAlg s f。 -/
theorem submodSpanInduction_10 {s : WCP.ProjH dep} {f} (h : f ∈ WCP.sm196 S.p (midCl S.p) S.ddA S.m.a.T s) : S.MatAlg s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WCP.domDeg S.p I = S.p ^ S.ddA • (s : WCP.inrE dep → ℕ) from funext hI]
    exact S.m.a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
/-- 改写后证明 S.MatAlg 0 1。 -/
private theorem matrixAux_225 : S.MatAlg 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
/-- 用归纳法证明 S.MatAlg (n • s) (f ^ n)。 -/
private theorem MatAlg.pow {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (n : ℕ) : S.MatAlg (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact matrixAux_225
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
/-- 证明和的等式。 -/
private theorem MatAlg.integralBoundEqZero {s a : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (hNeA : s ≠ a) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * f * S.m.a.G.degMinpoly (S.intBd t) = 0 :=
  RestrictRight.mulEqZero13 _ h fun _ hd hd' =>
    hNeA (add_left_cancel (S.tEq_25 ((S.integralBoundIff_8 s).2 hd) hd'))
variable (S)
/-- 用归纳法证明关于多元多项式的断言。 -/
theorem mvPolyMonom_2 (a : WCP.ProjH dep) : S.MatAlg a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ matrixAux_225
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((submodSpanInduction_10 (S.h.lift.intMem β)).pow n)
/-- 给出 (S.m.a.G.midFldGt H).sub3 f 的上界。 -/
theorem depSubmod_2 {Q : (WCP.inrE dep → ℕ) → Prop} {f} (h : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T Q)
    (H : Set (WCP.inrE dep → ℕ)) :
    (S.m.a.G.midFldGt H).sub3 f ≤ S.m.a.G.midFldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := RestrictRight.submSubalgEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact RestrictRight.hneSuppLe _ (S.m.a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
/-- 改写后证明多元多项式的归属条件。 -/
private theorem lead (a : WCP.ProjH dep) {U : Submodule (midCl S.p) S.m.N.toSMS.saEnd}
    (hU : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → WCP.affHt S.p a < WCP.affHt S.p s →
      ∀ f, S.MatAlg s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← RestrictRight.monomialEqUniv] at h
  refine (iSup₂_le fun s hs f hf => hU s (RestrictRight.finsuppWtE hs.1) hs.2 f (submodSpanInduction_10 hf) : _ ≤ U) h
/-- 逐步推得与多元多项式有关的存在性结论。 -/
theorem mvPolyLeDep (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) : (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)} := by
  have one : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → ∀ f, S.MatAlg s f → f ∈ RestrictRight.submSubalgEnd (S.oneLeVal t)
      (S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)}) :=
    fun s hs f hf => (hf.oneLeVal t).trans (S.m.a.G.sSubLe fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvPolyMonom_2 a))).1 (S.lead a fun s hs _ => one s hs)
/-- 逐步推得多元多项式的等式。 -/
theorem integralBoundEqMvPoly (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) := by
  have h := S.lead a (U := RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)))
    fun s _ hs f hf => hf.integralBoundEqZero (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [RestrictRight.submodIffMul_2, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (RestrictRight.mul224 _ (S.mvPolyMonom_2 a) fun _ hd => (S.integralBoundIff_8 a).2 hd)
/-- 改写后证明多元多项式的等式。 -/
theorem integralBoundEqZero_3 {a a' : WCP.ProjH dep} (hNeA : a' ≠ a) (h : WCP.affHt S.p a ≤ WCP.affHt S.p a') (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.degMinpoly (S.intBd t) = 0 := by
  have one : ∀ s : WCP.ProjH dep, s ≠ a → ∀ f, S.MatAlg s f →
      f ∈ RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)) :=
    fun s hs f hf => hf.integralBoundEqZero (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hNeA _ (S.mvPolyMonom_2 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))
/-- 给出 top 的逐点定义。 -/
private def top : WCP.ProjH dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.submodAux_35
/-- 求出 S.cardEqLinMap 的等价表达式。 -/
private theorem idealEqRH : S.cardEqLinMap = Sub.sub18 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
/-- 以 S.cardEqLinMap 为上界。 -/
theorem subBound_14 {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    Sub.sub18 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.cardEqLinMap := by
  have e : (MvPolynomial.monomial S.top 1 : WCP.psIdl (midCl S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.idealEqRH, e, map_mul, ← (Sub.galConnectionSub _).le_iff_le, Sub.mul15,
    le_bot_iff.1 ((Sub.galConnectionSub _).l_u_le ⊥), Sub.subEqBot5]
/-- 证明 S.m.a.G.IsLocalIdeal S.cardEqLinMap。 -/
theorem sub79 : S.m.a.G.IsLocalIdeal S.cardEqLinMap := S.idealEqRH ▸ S.m.a.G.sub79 (S.mvPolyMonom_2 S.top)
end SrCan
end APF.PPM.WittGeo
end
end

/- P.M19143 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
/-- 改写后证明乘方的等价条件。 -/
theorem ptsIff {p : ℕ} {N : ℝ} {a : WCP.ProjH dep} :
    a ∈ pts (fun β : WCP.inrE dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WCP.finsuppWt p 1 a < N := by
  rw [sum100]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp
/-- 求出 CoeffEvalH (0 : B → ℝ) c N 的等价表达式。 -/
theorem coeffCondEq {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : CoeffEvalH (0 : B → ℝ) c N = coeffCond B N := by
  ext x
  simp [coeffCond, CoeffEvalH, hc]
variable (S : SrCan dep)
/-- 证明 (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2。 -/
theorem oneLeLam (β : WCP.inrE dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 用多项式估计证明 S.P.ε ≤ 1。 -/
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have h := S.ok.cardDepLe
  have hb : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]
/-- 给出 Fintype.card (WCP.inrE dep) * S.P.ε 的上界。 -/
theorem cardBound_79 : Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 以 2 * S.X.analyticAtA S.P 为上界。 -/
theorem volumeLeAnalyticAt : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have h₀ : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (cardBound_79 S) h₀
  nlinarith
/-- 选取 C 使 0 ≤ C。 -/
theorem depNonneg (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SrCan dep,
    S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
        (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.elimInrDep_6 * ((1 + C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hb0Aux, fun S => ⟨volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (cardBound_79 S))
    linarith
  refine (ptsLeVolume (oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left ((evalBd _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  rw [mul_assoc]
  gcongr
/-- 选取 C 使 0 ≤ C。 -/
theorem depNonneg_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SrCan dep, ∃ V' : ℝ,
    S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)), volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (evalBd _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end

/- P.M30928 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
section CMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 证明关于GaloisConnection的断言。 -/
theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSMS.saEnd) :
    GaloisConnection (Sub.sub34 t : M.Sub ι → M.Sub κ) (Sub.sub53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- 给出 rank (A.sub3 f : M.Sub ι) + rank F 的上界。 -/
theorem subBound_40 (f : M.toSMS.saEnd) {A F : M.Sub ι} (h : F ≤ Sub.sub18 f ⊥) :
    rank (A.sub3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  rw [sub6 f (A ⊔ F)]
  exact add_le_add (strictrank.monotone ((Sub.galConnectionSub f).monotone_l le_sup_left))
    (strictrank.monotone (le_inf le_sup_right h))
/-- 求出 rank (A.sub34 t ⊔ B : M.Sub κ) - rank B 的等价表达式。 -/
theorem subEq_41 (t : Matrix κ ι M.toSMS.saEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.sub34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.sub53 t) := by
  have h := congrArg ENNReal.toReal (M.rel26 t A B)
  rw [rel4, rel4, RLat.rel, RLat.rel, inf_eq_right.2 le_sup_right] at h
  exact h
/-- 逐点验证 U.sub3 (t () i) ≤ (U.pow ι).sub34 t。 -/
theorem singleSubLe (t : Matrix Unit ι M.toSMS.saEnd) (U : M.Sub Unit) (i : ι) :
    U.sub3 (t () i) ≤ (U.pow ι).sub34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.evalSm3.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sum15, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep) (t : WCP.inrE dep → ℕ)
/-- 求出 (S.oneLeVal t).sub3 f 的等价表达式。 -/
theorem subEq_155 (f : S.m.N.toSMS.saEnd) :
    (S.oneLeVal t).sub3 f = Sub.sub3 (f * S.m.a.G.degMinpoly (S.intBd t)) ⊤ := (Sub.mul15 _ _ _).symm
/-- 用线性估计证明秩的比较关系。 -/
theorem subLeMvPoly {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
      rank (((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))).sub3 (S.m.a.G.degMinpoly (S.intBd (t + a)))) := by
  rw [← Sub.mul15, subEq_155, S.integralBoundEqMvPoly, ← subEq_155]
  have h₁ := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have h₂ := strictrank.monotone (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
/-- 用归纳法证明秩的比较关系。 -/
theorem cardLeSup (𝒜 : Finset (WCP.ProjH dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    𝒜.card * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WCP.affHt (dep := dep) S.p) with
  | empty => simp [FMS.rank_bot]
  | insert a s hasAux hminAux ih =>
    have kill : (s.sup fun a' => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.sub18 (S.m.a.G.degMinpoly (S.intBd (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galConnectionSub _ _ _).1 <| by
      rw [← Sub.mul15, subEq_155, S.integralBoundEqZero_3 (ne_of_mem_of_not_mem ha' hasAux) (hminAux a' ha'), Sub.botE]
    have h₁ := subBound_40 (A := (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := subLeMvPoly S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hasAux, Nat.cast_succ]
    linarith
/-- 逐步推得有限类型的基数的比较关系。 -/
theorem mvPolyLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p 1 a < S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) :
    (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.midFldGt {d | ∑ β, S.comapA d β < S.P.N - 2 * Fintype.card (WCP.inrE dep)} := by
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.comapA d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.toCMemIntegralBound.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (oneLeLam S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sum100, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WCP.inrE dep) : ℝ) * 8 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.factorialBoundValuePosLe (Nat.cast_nonneg _)
  have hb0Aux : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  change (∑ β, S.comapA d β) < S.P.N - 2 * Fintype.card (WCP.inrE dep)
  linarith
/-- 逐步推得秩的比较关系。 -/
theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard *
        (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) + rank (S.m.lift (S.X.psIdl S.P)) ≤
      rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) := by
  have fin := pts_2 (oneLeLam S) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
  have cardBd2 : 0 ≤ 4 * Fintype.card (WCP.inrE dep) * S.P.Δ := by have := S.factorialBoundValuePosLe; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35 := fun a ha β => by
    have h₁ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (oneLeLam S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.submodAux_35 := (sub_le_self _ cardBd2).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (oneLeLam S β)))
  have lead := cardLeSup S t _ small
  set F := fin.toFinset.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeVal t).pow _).sub34 S.matDep2 := Finset.sup_le fun a ha =>
    singleSubLe S.matDep2 _ ⟨a, (ptsIff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have opTgt := Finset.sup_le fun a ha => mvPolyLeComap S t ht (ptsIff.1 (fin.mem_toFinset.1 ha))
  have mat15 : F ⊓ S.m.lift (S.X.psIdl S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf opTgt S.liftLeCard_2).trans ?_
    rw [← SASupp.inter3, ← S.m.a.G.emptyEqBot]
    exact S.m.a.G.sSubLe fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := rankinf F (S.m.lift (S.X.psIdl S.P))
  have mono := strictrank.monotone (sup_le_sup_right inside (S.m.lift (S.X.psIdl S.P)))
  rw [mat15, FMS.rank_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end

/- P.M69628 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep) (t : WCP.inrE dep → ℕ)
/-- 求出 S.existsAlgIndepOnInjective t (Z ⊓ Z') 的等价表达式。 -/
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z') :
    S.existsAlgIndepOnInjective t (Z ⊓ Z') = S.existsAlgIndepOnInjective t Z ⊓ S.existsAlgIndepOnInjective t Z' := by
  rw [existsAlgIndepOnInjective, S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h), (ProbabilityMin.galoisConnectionSub_3 S.matDep2).u_inf, inf_inf_distrib_left]
  rfl
/-- 求出 (Fintype.card (toLexA S.p dep S.P.N) : ℝ) 的等价表达式。 -/
theorem cardEqPts : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) =
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ProbabilityMin.ptsIff.symm))
/-- 逐步推得 C₀ 非负。 -/
private theorem GeneralPositionA.valNonneg3 {S : SrCan dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 逐步推得秩的比较关系。 -/
private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 求出 S.X.analyticAtA S.P 的等价表达式。 -/
private theorem analyticAtEqSub : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end SrCan
/-- 以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
theorem disjointUnionA (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WCP.inrE dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.valNonneg3
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
private theorem depCondGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.valNonneg3
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top (a := S.X.psIdl S.P))).2
  have bottomA := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomA
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [S.analyticAtEqSub]
/-- 以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionA dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basAux⟩ := depCondGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have completionE := basAux S (hS.trans (min_le_right ..)) t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := S.subLeLift (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SrCan.existsAlgIndepOnInjective, abs_le]
  constructor <;> linarith [S.analyticAtEqSub]
end APF.PPM.WittGeo
end
end

/- P.M92652 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
/-- 求出 WCP.finsuppWt p ω a 的等价表达式。 -/
theorem elimInrE (p : ℕ) (ω : ι → ℝ) (a : WCP.ProjH dep) :
    WCP.finsuppWt p ω a = ∑ β : WCP.inrE dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WCP.finsuppWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明 MvPolynomial.restrictSupport K s ≤ U。 -/
theorem mvPolyLeU {K : Type} [Field K] {s : Set (WCP.ProjH dep)} {U : Submodule K (WCP.psIdl K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this
/-- 求出 (eval3 (evalEqZero3 dep T) β : ℝ) 的等价表达式。 -/
theorem aevalEqEq_32 (T : Finset ι) (β : WCP.inrE dep) : (eval3 (evalEqZero3 dep T) β : ℝ) = WCP.valLtOne2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, WCP.valLtOne2, h]
variable (S : SrCan dep)
/-- 用carrier定义 finrankBound_4。 -/
def finrankBound_4 (t : WCP.inrE dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep) :=
  { carrier := {φ | (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ L}
  , add_mem' {φ ψ} hφ hψ := by
      rw [Set.mem_ofPred_eq, map_add]
      exact (Sub.addBd11 _ _ _).trans (sup_le hφ hψ)
    zero_mem' := by
      rw [Set.mem_ofPred_eq, map_zero, Sub.botE]
      exact bot_le
    smul_mem' c φ hφ := by
      rw [Set.mem_ofPred_eq, map_smul]
      exact (Sub.smulMemLe _ _ _).trans hφ }
/-- 证明 (0 : ℝ) < S.p。 -/
theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
/-- 证明 (1 : ℝ) ≤ (S.p : ℝ) ^ k。 -/
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 证明 S.comapA d β 非负。 -/
theorem comapNonneg_2 (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : 0 ≤ S.comapA d β := by
  have := castPosOutLt S
  unfold SrCan.comapA WittGeo.comapA
  positivity
/-- 求出 S.comapA (d + w) β 的等价表达式。 -/
theorem comapEq_17 (d w : WCP.inrE dep → ℕ) (β : WCP.inrE dep) :
    S.comapA (d + w) β = S.comapA d β + w β / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
  simp only [SrCan.comapA, WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
/-- 给出 Fintype.card (WCP.inrE dep) * S.P.Δ 的上界。 -/
theorem cardBound_75 : Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.cardDepLe
  have := S.ok.ε_pos
  have := S.valPos7
  rw [S.ok.variableChangeEq]
  nlinarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 用线性估计证明乘方的比较关系。 -/
theorem powLeComap (h : S.GeneralPositionA t C₀) {s : WCP.ProjH dep} {d : WCP.inrE dep → ℕ} (hd : d ∈ S.intBd (t + s)) (β : WCP.inrE dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.toCMemIntegralBound.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]
/-- 给出 WCP.smDep9 S.p dep (midCl S.p) 1 S.P.N 的上界。 -/
theorem submodDepLeFinrankBound (h : S.GeneralPositionA t C₀) : WCP.smDep9 S.p dep (midCl S.p) 1 S.P.N ≤ finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
  refine mvPolyLeU fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  rw [← hs, elimInrE] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  change S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA d β
  linarith
/-- 给出 (S.oneLeVal t).colImage v 的上界。 -/
theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexA S.p dep S.P.N → midCl S.p}
    (hvAux : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeVal t).colImage v ≤ S.existsAlgIndepOnInjective t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.scalarImIff.1 hx
  refine ⟨Sub.evalSm3.2 fun a => (S.oneLeVal t).1.smul_mem (v a) hg, hvAux ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sum15, SrCan.matDep2]
/-- 给出 S.m.lift Y 的上界。 -/
theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.psIdl S.P) := by
  rw [← S.m.hLiftEq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.diffEventuallySubsetLe _)
/-- 逐步推得 U.sub3 f ≤ S.m.lift (S.X.psIdl S.P)。 -/
theorem logLeMax {f : S.m.N.toSMS.saEnd} (hf : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2)) (U : S.m.N.Sub Unit) :
    U.sub3 f ≤ S.m.lift (S.X.psIdl S.P) := by
  refine (Sub.monotoneLLe f (le_top.trans S.m.a.G.univEqTop.ge)).trans ((S.depSubmod_2 hf _).trans ?_)
  refine le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.comapA d β := Finset.sum_nonneg fun β _ => comapNonneg_2 S d β
  change S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA (d + w) β
  simp only [comapEq_17, Finset.sum_add_distrib]
  linarith [cardBound_75 S, S.cut, S.ok.hMulBound_2, S.factorialBoundValuePosLe, S.valPos7]
/-- 逐步推得多元多项式的比较关系。 -/
theorem sizeBound_10 (h : S.GeneralPositionA t C₀) (z : WCP.inrE dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤ θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3
        (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T (WCP.wittVec2 S.p (midCl S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubmod_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [comapEq_17 S d w β, (powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, elimInrE] at ha
  simp only [← aevalEqEq_32, evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
/-- 逐步推得维数的比较关系。 -/
theorem submodDepLeFinrankBound_3 (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T) (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map
      (LinearMap.mulLeft (midCl S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subAux_73 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := S.h.lift.point z
  have main := (sizeBound_10 h (fun β => z β.1.1) T ha hJA).trans (liftBound_6 _)
  have small := (logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.subAux_73 z T θ))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
/-- 逐步推得维数的比较关系。 -/
theorem submodDepLeFinrankBound_2 (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WCP.smDep9 S.p dep (midCl S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subAux_74 ω γ)) := by
  refine mvPolyLeU fun a (ha : γ ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.coordLeZero ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.liftBound_2 d).trans (le_trans (S.m.mono ?_) (liftBound_6 _))
  have measGt : MeasurableSet {x : srA (WCP.inrE dep) | ∀ β, |S.P.y x β - S.comapA d β| ≤ 2} := by
    have := S.P.msSr (B := WCP.inrE dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.one7]
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) (msSetBd2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, opTgt⟩
  rw [← hs, elimInrE] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.comapA d β := (abs_le.1 (opTgt β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(powLeComap h hd β).1, S.factorialBoundValuePosLe]) (ω _).2
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M89801 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CRL L] {C : MsSpaceCell Ω L} {g : L ≃o L}
end Fixed
section mEA
variable {B : Type} [Fintype B] [DecidableEq B]
omit [DecidableEq B] in
/-- 化简后得到 degNeEval s 0 ω = ∑ β, s β * (ω β).1。 -/
theorem sumEq_175 (s : B → ℝ≥0) (ω : srA B) : degNeEval s 0 ω = ∑ β, s β * (ω β).1 := by simp [degNeEval]
variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD)
/-- 选取 g 使 (∀ S, rank (g S) = rank S)。 -/
theorem zModE3 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.psIdl P) = X.psIdl P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArHeights2 X.C g {ω | c ≤ degNeEval s t ω} := fun s t c h =>
    ⟨msSetBd2 s t c, by rw [← X.one7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArHeights2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ArHeights2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [single52] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ArHeights2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [degNeEval] using level 0 1 P.N zero_le
  have M : ArHeights2 X.C g P.sr28 := by
    rw [BindD.sr28, Set.ofPred_forall]
    exact .memInter fun β => (v β P.A).eval24 (x β)
  have out : ArHeights2 X.C g {ω | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .indicatorA2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.eval24 (out.mvPNeEval2 sum)).2⟩
/-- 求出 rank (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P) 的等价表达式。 -/
theorem realEq_14 (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  have inter := P.msSetSr.inter (msSetBd2 s t c)
  rw [← cellEqFIff X (inter.union P.msSetSr3), X.C.hCell2 _ _ inter P.msSetSr3,
    X.C.hCellE _ _ P.msSetSr (msSetBd2 s t c), X.one7]
  rfl
/-- 求出 rank (X.M P ⊓ X.Y z s t c ⊔ X.psIdl P) 的等价表达式。 -/
theorem realEq_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  obtain ⟨g, len, hg, hM, hO⟩ := zModE3 X P z
  rw [← realEq_14 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P), g.map_sup, g.map_inf, hg, hM, hO]
omit [DecidableEq B] in
/-- 证明 ω ∈ P.sr49 等条件。 -/
theorem subringStrictBound_2 {ω : srA B} (h : ω ∈ P.sr28) (h' : ω ∉ P.sr50) :
    ω ∈ P.sr49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩
/-- 分情况证明秩的比较关系。 -/
theorem aevalEqLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (eval3 T) 0 (T.card * P.A - θ) ⊔ X.psIdl P) - rank (X.psIdl P) ≤
      (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalH (fun β => eval3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realEq_7, MatZeroLocus.psIdl, cellEqFIff X P.msSetSr3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.sr50
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := subringStrictBound_2 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sumEq_175, evalIdEqSum] at hω
  have powNeZero := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [morGt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at powNeZero
  rw [evalIdEqSum]
  linarith
/-- 用线性估计证明秩的比较关系。 -/
theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) : rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.psIdl P) - rank (X.psIdl P) ≤
    X.analyticAtA P - (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N)) := by
  have le : X.psIdl P ≤ X.M P :=
    X.C.cellBd P.msSetSr3 P.msSetSr Set.inter_subset_left.eventuallySubset
  have disjointSpan : Disjoint (P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50) (P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · simp [degNeEval] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50 ∪ P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N) ⊆ P.sr28 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := exCastSubmat j κ) sub
  rw [measureReal_union disjointSpan (P.measurableSetSubring_6 (measurableSetAux_3 _ _ _))] at add
  rw [realEq_7, MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 le, subCardEq, subCardEq, MatZeroLocus.M, cellEqFIff X P.msSetSr]
  linarith
end mEA
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M19465 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
/-- 用积定义 zMod7。 -/
def zMod7 (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalH τ c N')
/-- 给出 logLeRk 的逐点定义。 -/
def logLeRk (τ : WCP.inrE dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
/-- 用存在条件刻画与商有关的性质。 -/
def sm3 (τ : WCP.inrE dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β
/-- 给出 100 * (Fintype.card (WCP.inrE dep) * S.P.ε) 的上界。 -/
theorem cardLeOne_5 : 100 * (Fintype.card (WCP.inrE dep) * S.P.ε) ≤ 1 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 用线性估计证明 S.P.ε ≤ 1。 -/
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 证明 zMod7 S τ c N' 非负。 -/
theorem zModNonneg (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : 0 ≤ zMod7 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
/-- 证明 zMod7 S τ c N₁ ≤ zMod7 S τ c' N₂。 -/
theorem zModBound_5 (τ : WCP.inrE dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : zMod7 S τ c N₁ ≤ zMod7 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
/-- 以 2 * S.X.analyticAtA S.P 为上界。 -/
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have pos : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := zModNonneg S 0 0 _
  have opTgt := (abs_le.1 S.analyticAtLeCard).1
  nlinarith [cardLeOne_5 S]
/-- 给出 zMod7 S τ c S.P.N 的上界。 -/
theorem zModBd (τ : WCP.inrE dep → ℝ) (c : ℝ) : zMod7 S τ c S.P.N ≤ 2 * S.X.analyticAtA S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _)) S.ok.r_pos.le) (volumeLeAnalyticAt_2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩
/-- 逐步推得有限类型的基数的比较关系。 -/
theorem depLeCard (τ : WCP.inrE dep → ℝ) (c : ℝ) : |(exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH τ c S.P.N)) - zMod7 S τ c S.P.N| ≤
    20 * Fintype.card (WCP.inrE dep) * S.P.ε * S.X.analyticAtA S.P := by
  have flat := S.ok.hMulBound_9 _ (measurableSetAux_3 τ c S.P.N) fun x hx β =>
    ⟨(singleLeSumMemUnivMem τ c _ x hx β).1, by linarith [(singleLeSumMemUnivMem τ c _ x hx β).2, S.valPos7]⟩
  have pos : 0 ≤ 10 * Fintype.card (WCP.inrE dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (zModBd S τ c) pos).trans_eq (by ring))
/-- 选取 C 使 0 ≤ C。 -/
theorem submodLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SrCan dep) (τ : WCP.inrE dep → ℝ) (c : ℝ), sm3 τ →
    zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
      zMod7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  refine ⟨8 * Fintype.card (WCP.inrE dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7 (by positivity)
    (by linarith [cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S)
    (show 0 ≤ C * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  unfold zMod7
  linarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 以 |C₀| * S.P.ε * S.P.r 为上界。 -/
theorem mulBoundAux_122 (h : S.GeneralPositionA t C₀) : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)
/-- 给出 zMod7 S τ c S.P.N 的上界。 -/
theorem zModLeAnalyticAt (h : S.GeneralPositionA t C₀) {τ : WCP.inrE dep → ℝ} (hτ : sm3 τ) (c : ℝ) :
    zMod7 S τ c S.P.N ≤ logLeRk S τ c * rank (S.oneLeVal t) + 2 * |C₀| * S.P.ε * S.X.analyticAtA S.P := by
  have count := mul_le_mul_of_nonneg_right (volumeLePts (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) (fun β => (hτ.1 β).1) c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).1
    (measureReal_nonneg (μ := volume) (s := CoeffEvalH τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (zModBd S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold zMod7 logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
/-- 选取 C 使 0 ≤ C。 -/
theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SrCan dep) t, S.GeneralPositionA t C₀ →
    ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), sm3 τ → c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
      logLeRk S τ c * rank (S.oneLeVal t) ≤ zMod7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, cardBd2⟩ := submodLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalH τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans (cardBd2 S τ c' hτ)
  have small : C * S.P.ε * S.X.analyticAtA S.P ≤ C * 1 * S.X.analyticAtA S.P := by gcongr; exact oneBound_44 S
  have bound : zMod7 S τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + C) * S.X.analyticAtA S.P := by
    linarith [zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold zMod7 logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
variable (S)
/-- 化简后得到乘方的等价条件。 -/
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WCP.ProjH dep) :
    a ∈ pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WCP.finsuppWt S.p 1 a < S.P.N ∧ WCP.finsuppWt S.p ω a ≤ c := by
  have := castPosOutLt S
  simp only [elimInrE, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity
/-- 求出 rank (S.subDep t b) 的等价表达式。 -/
theorem finrankEq_7 (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [SrCan.subDep, singleEqRk, LinearEquiv.finrank_map_eq]
/-- 证明 S.subDep t b ≤ S.subDep t b'。 -/
theorem leRflSubmodLe (t : WCP.inrE dep → ℕ) {b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvAux)
/-- 给出 S.submodDep_11 z T θ 的上界。 -/
theorem distSubmodLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submodDep_11 z T θ ≤ S.submodDep_11 z T θ' := by
  rw [SrCan.submodDep_11, SrCan.submodDep_11, ← S.h.dist.real21 _ S.cutValuePosLe, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))
/-- 利用外延性证明维数的等式。 -/
theorem finrankEqAevalEq (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (S.submodDep_11 z T θ) : ℝ) = logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [SrCan.submodDep_11, WCP.finrankEqDep, logLeRk]
  simp only [aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ)) (Set.ext fun a => (ptsIff S _ θ a).symm)
/-- 给出 (Fintype.card (toLexA S.p dep S.P.N) : ℝ) 的上界。 -/
theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) ≤
    Module.finrank (midCl S.p) (S.submodDep_12 ω γ) + logLeRk S (fun β => ω β.1.1) γ := by
  have fin := pts_2 (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) fun β => oneLeLam S _
  have total := ptsIff S 0 0
  rw [S.cardEqPts, SrCan.submodDep_12, WCP.finrankEqDep_3, logLeRk, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (ptsIff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [elimInrE]⟩
/-- 分情况证明sm3的等式。 -/
theorem submodGtAevalEq {T : Finset ι} (h : (evalEqZero3 dep T).Nonempty) : sm3 fun β => (eval3 (evalEqZero3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [eval3, hβ]⟩
  by_cases h : β ∈ evalEqZero3 dep T <;> simp [eval3, h]
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M38633 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep)
/-- 证明 S.X.psIdl S.P ≤ S.subAux_73 z T θ 等条件。 -/
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.psIdl S.P ≤ S.subAux_73 z T θ ∧ S.subAux_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 证明 S.X.psIdl S.P ≤ S.subAux_74 ω γ 等条件。 -/
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.psIdl S.P ≤ S.subAux_74 ω γ ∧ S.subAux_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 以 S.existsAlgIndepOnInjective t Z 为上界。 -/
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionA t C₀) (φ : WCP.psIdl (midCl S.p) dep) {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z)
    (hφ : (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeVal t).colImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgIndepOnInjective t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq_proof_type : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.xEqY_25]
    exact S.h.bas.sum_equivFun _
  have signE : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
    refine ProbabilityMono.submodDepLeFinrankBound h ((S.h.dist.ker _ S.cutValuePosLe).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq_proof_type, sub_self]
  have hMvPEqLeTrans : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift Z) := le_trans signE (S.m.mono hZImpl)
  exact ProbabilityMono.scalarColumnImageBound_7 (((ProbabilityMono.finrankBound_4 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hMvPEqLeTrans)
/-- 给出 S.subDep t (U.map (S.h.π S.P.N)) 的上界。 -/
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionA t C₀) {U : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z) (hU : U ≤ ProbabilityMono.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgIndepOnInjective t Z := by
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
/-- 改写后证明有限类型的基数的比较关系。 -/
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submodDep_11 z T (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)) ≤ S.existsAlgIndepOnInjective t (S.subAux_73 z T θ) := by
  rw [submodDep_11, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityMono.submodDepLeFinrankBound_3 h z T θ)
/-- 给出 S.subDep t (S.submodDep_12 ω γ) 的上界。 -/
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subDep t (S.submodDep_12 ω γ) ≤ S.existsAlgIndepOnInjective t (S.subAux_74 ω γ) := by
  rw [submodDep_12, ← S.h.dist.signE _ S.cutValuePosLe _ fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityMono.submodDepLeFinrankBound_2 h ω γ)
/-- 用线性估计证明秩的比较关系。 -/
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : rank (S.subAux_73 z T θ) - rank (S.X.psIdl S.P) ≤ (exCastSubmat (fIff dep) S.κ).real
    (S.P.subringAux_55 (CoeffEvalH (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) :=
  ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
/-- 证明秩的比较关系。 -/
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subAux_74 ω γ) - rank (S.X.psIdl S.P) ≤
    S.X.analyticAtA S.P - (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityMono.subLeAnalyticAt S.X S.P _ γ
end SrCan
/-- 以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, existsAlgIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBd2⟩ := ProbabilityMono.submodLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmodLe S t (ProbabilityMono.distSubmodLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ')) (S.subDep t (S.submodDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submodDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (existsAlgIndepOnInjective S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (cardBd2 S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
/-- 以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, existsAlgIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := disjointUnionA dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mulReal => ?_⟩
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (existsAlgIndepOnInjective S (hε.trans (min_le_left _ _)) t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  linarith
end APF.PPM.WittGeo
end
end

/- P.M25942 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
/-- 逐步推得 val (E ⊓ Z) ≤ val (E ⊓ Y) + val T。 -/
private theorem monoInfLeLe {L : Type*} [CRL L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RLat.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RLat.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RLat.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CRL.padicNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RLat.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith
section measurabilityAux
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 逐步推得左端表达式等于 rank A。 -/
private theorem polynomialEq_46 {g : M.toSMS.saEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) : rank (A.sub3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  have isRelBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := isRelBind.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.sub18 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aId4 _).ge.trans ?_)
    rw [← one]
    refine (Sub.addBd11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mul15] <;>
      refine (Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le ?_)).trans (Sub.subEqBot5 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [sub6 (Polynomial.aeval g f) A, bot, FMS.rank_bot, add_zero]
/-- 逐步推得 A.sub3 (Polynomial.aeval g f) ≤ B。 -/
private theorem polynomialLeB {g : M.toSMS.saEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.sub3 (g ^ i) ≤ B) : A.sub3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mul15]
    exact ((Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le hA)).trans (Sub.subEqBot5 _).le).trans bot_le
end measurabilityAux
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep)
/-- 证明 (S.submodAux_35 : ℝ) < S.P.N + 1。 -/
private theorem submodLtAdd : (S.submodAux_35 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.valPos7.le
/-- 用多项式估计证明 8 ≤ S.P.N。 -/
private theorem posCardLe : 8 ≤ S.P.N := by
  have h₁ := S.factorialBoundValuePosLe
  have h₂ := S.ok.cardDepLe
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := by positivity
  rw [S.ok.variableChangeEq] at h₁
  nlinarith [S.valPos7]
/-- 证明MeasurableSet的比较关系。 -/
private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.srCl ∩ {ω | ∀ β' : WCP.inrE dep, S.P.y ω β' ≤ c}) := by
  have := S.P.msSr (B := WCP.inrE dep)
  refine S.P.msSetSr2.inter ?_
  measurability
/-- 用线性估计证明 0 ≤ (ω β).2 等条件。 -/
private theorem valueNonneg_185 {ω : srA (WCP.inrE dep)} (h : ω ∈ S.P.srCl) (β : WCP.inrE dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [morGt] at h₁
  exact ⟨(h.2 β).1, by simp only [BindD.y]; linarith⟩
/-- 逐步推得有限类型的基数的比较关系。 -/
private theorem fIffLeCard : (exCastSubmat (fIff dep) S.κ).real (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep)) := by
  have hN := S.posCardLe
  have hNBd4 := S.submodLtAdd
  let G : Set (WCP.inrE dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2} ⊆ S.P.subringAux_55 G := fun ω h =>
    ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => by linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩
  have intE : volume.real G = (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hMulBound_9 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [intE] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]
/-- 逐步推得秩的比较关系。 -/
private theorem cellLeCard (β : WCP.inrE dep) :
    rank (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submodAux_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [BindD.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.valueNonneg_185 h.1 β
    have completionE := S.ok.completionE β
    simp only [BindD.y] at h₁
    have hj : (0 : ℝ) < (fIff dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (fIff dep β * (ω β).1 + (ω β).2) / (fIff dep β + 1) + (S.P.A + S.P.Δ) / (fIff dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fIff dep β)) (h₀.trans h₁.le)]
    linarith [S.submodLtAdd, S.valPos7]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.fIffLeCard (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]
/-- 用反证法证明秩的比较关系。 -/
theorem liftLeCard (β : WCP.inrE dep) :
    rank (S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have meet := S.cellLeCard β
  set E := S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35) with hY
  let T : Set (srA (WCP.inrE dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.msSetSr4 (B := WCP.inrE dep)
  have hK : S.X.smMat5 S.P ≤ S.X.C.cell S.P.sr49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCell2 _ _ hV.compl hT]
    refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.sr49 ⊔ Y ⊓ S.X.C.cell S.P.sr49ᶜ :=
    S.X.single26 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have logA : rank (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P)) ≤ rank (E ⊓ Y) + val (S.X.C.cell T) :=
    monoInfLeLe (S.X.C.isComplCell hV) keep
      (S.X.C.cellBd (S.measurableSetBound_6 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.hCellEqReal T hT, S.X.law] at logA
  rw [← S.m.hLiftEq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [powSucc (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    valNonneg5 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.smMat5 S.P)]
/-- 求出 S.mulEq β ^ i 的等价表达式。 -/
private theorem mulEqEqMvPoly (β : WCP.inrE dep) (i : ℕ) :
    S.mulEq β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [mulEq, ← pow_mul, map_pow]
/-- 给出 (S.m.a.G.midFldGt H).sub3 (S.mulEq β ^ i) 的上界。 -/
private theorem mulEqBound (β : WCP.inrE dep) (i : ℕ) {H H' : Set (WCP.inrE dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapA d' β = S.comapA d β + i → (∀ β' ≠ β, S.comapA d' β' = S.comapA d β') → d' ∈ H') :
    (S.m.a.G.midFldGt H).sub3 (S.mulEq β ^ i) ≤ S.m.a.G.midFldGt H' := by
  have mv := S.mvPolyMonom_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mulEqEqMvPoly] at mv
  refine (S.m.a.G.sBdSubIdLe (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sSubLe ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [WittGeo.comapA, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [WittGeo.comapA, Finsupp.single_eq_of_ne hβ]
/-- 逐步推得和的比较关系。 -/
private theorem comapLeLift : S.m.a.G.midFldGt {d | ∀ β', S.comapA d β' ≤ 2 * S.submodAux_35} ≤
    S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2})) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBd ?_ (S.measurableSetBound_6 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.msSr (B := WCP.inrE dep)
    refine S.P.msSetSr2.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']
/-- 逐点验证乘方的比较关系。 -/
private theorem depComap (β : WCP.inrE dep) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddA + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submodAux_35}).sub3
      (idealSpan S.m.a.T (WCP.wittVec2 S.p (midCl S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35)) := by
  have evalEqCard : eval3 {β} = Pi.single β 1 := by
    funext β'
    simp [eval3, Pi.single_apply]
  rw [Sub.mul15, ← evalEqCard]
  refine (Sub.monotoneLLe _ (S.depSubmod_2 hJA _)).trans (S.m.a.G.sBd3 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddA + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.comapA (d + w) β = S.comapA d β + (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
    simp only [WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.comapA d β ≤ S.submodAux_35 from hd]
/-- 逐步推得秩的比较关系。 -/
theorem subLeCard_4 (β : WCP.inrE dep) :
    rank (Sub.sub18 (S.mulEq β ^ S.submodAux_35) ⊥ ⊓ S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submodAux_35 ∧ ∀ β', S.comapA d β' ≤ 2 * S.submodAux_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  obtain ⟨J, hJA, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.mulEq β) f := e
  rw [← polynomialEq_46 hf inf_le_left]
  refine (powSucc (le_inf ?_ ?_)).trans (S.liftLeCard β)
  · refine (polynomialLeB f inf_le_left fun i hi => ?_).trans S.comapLeLift
    refine (Sub.monotoneLLe _ inf_le_right).trans (S.mulEqBound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    refine (Sub.monotoneLLe _ (inf_le_right.trans (S.m.a.G.sSubLe ?_))).trans (S.depComap β hJA)
    exact fun d hd _ => hd.1
/-- 用归纳法证明秩的比较关系。 -/
private theorem subLeCard_5 (T : Finset (WCP.inrE dep)) :
    rank (Sub.sub18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submodAux_35))) ⊥ ⊓
      S.m.a.G.midFldGt {d | (∀ β ∈ T, S.comapA d β ≤ S.submodAux_35) ∧ ∀ β, S.comapA d β ≤ 2 * S.submodAux_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.sub18 (1 : S.m.N.toSMS.saEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aId4 _).ge.trans ((Sub.galConnectionSub _).l_u_le _))
    simp [bot, FMS.rank_bot]
  | insert β T hβ ih =>
    rw [sub6 (S.mulEq β ^ S.submodAux_35), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mulEqEqMvPoly]
    refine add_le_add ((powSucc (le_inf ?_ ?_)).trans ih) ((powSucc (le_inf inf_le_right ?_)).trans (S.subLeCard_4 β))
    · refine (Sub.galConnectionSub _).le_u ?_
      rw [← Sub.mul15]
      exact (Sub.galConnectionSub _).l_le inf_le_left
    · refine (Sub.monotoneLLe _ inf_le_right).trans
        (S.mulEqBound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))
/-- 用线性估计证明秩的比较关系。 -/
theorem kernel : rank (S.cardEqLinMap ⊓ S.m.a.G.midFldGt {d | ∀ β, S.comapA d β ≤ S.submodAux_35}) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe fun d hd _ => ?_)))
    ((S.subLeCard_5 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.submodAux_35]⟩
  · rw [Finset.card_univ]
    ring
end SrCan
end APF.PPM.WittGeo
end
end
