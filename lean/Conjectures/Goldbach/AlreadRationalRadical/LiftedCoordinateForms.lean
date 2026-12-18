import Conjectures.Goldbach.AlreadRationalRadical.LiftedHyperplaneModels
import Conjectures.Goldbach.AlreadRationalRadical.MatrixEquivalenceDeterminants

/-! 以有限支撑向量表示提升后的坐标形式，构造满足取值条件的映射。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M41081 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
/-- 用comp推出LocU -/
theorem LocU.zModGt9 {n:ℕ} {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L')) :
    LocU fun ω (a:Fin 2 × Fin n) => (digitAt p a.2 ∘ ![L, L'] a.1) ω := by
  have bij:Function.Bijective fun (x:Fin 2 → ZMod (p^n)) (a:Fin 2 × Fin n) => digitAt p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (bijGtMod n).comp_left
  exact h.finCasesGt.comp (uniqueSymmApply (Equiv.ofBijective _ bij))
/-- 逐点，把degNeEval化为和 -/
theorem ConjSpace.add107 {R:Type} [CommRing R] (a:Fin 2 → R) (E₁ E₂:MSS → R) :
    degNeEval a ![E₁, E₂] = fun ω => a 0*E₁ ω+a 1*E₂ ω := by
  funext ω
  simp [degNeEval]
namespace LiftingModel
open IsDnsTop ConjSpace
variable [W.IsDense] {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G)
  {ϱ real38:ℝ≥0} {γ γ':ℝ → ℝ≥0} {q q':PPF W (j+1)}
include h hG
/-- 构造AtTopMat所需见证 -/
private theorem Lift.finsuppEqAdd (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') (g:stabPow p j) :
    AtTopMat G g (Finsupp.single 0 (ϱ:ℝ)+Finsupp.single 1 (real38:ℝ)) (APF.RMA.box (q (evenFm (column g 0))) (q' (evenFm (column g 1)))) ∧
    O.embed (APF.RMA.box (q (evenFm (column g 0))) (q' (evenFm (column g 1)))) =
      (APF.RMA.box (O.embed (APF.RMA.box (ϱ • G.up (j+1) (evenFm (column g 0))) (real38 • G.up (j+1) (evenFm (column g 1))))) (APF.RMA.box (O.Z.F γ (reduceP (column g 0))) (O.Z.F γ' (reduceP (column g 1))))) := by
  have mem: ∀ (c:ℝ≥0) i, c • G.up (j+1) (evenFm (column g i)) ∈ sub15 G g := fun c i => ((finsuppGeMod h hG g i).smul c).zModIff
  refine ⟨(hq.finsuppSingle2 h hG g 0).box h hG (hq'.finsuppSingle2 h hG g 1), ?_⟩
  rw [O.huMatEq2 h hG (hq.finsuppSingle2 h hG g 0).zModIff (hq'.finsuppSingle2 h hG g 1).zModIff, hq.smEqMod h hG (zNeZero g 0),
    hq'.smEqMod h hG (zNeZero g 1), O.huMatEq2 h hG (mem ϱ 0) (mem real38 1), O.huMatEq, O.huMatEq,
    O.rk7 h hG (O.sgEvalIff h hG g hq.isBddWt (zNeZero g 0)) (O.sgEvalIff h hG g hq'.isBddWt (zNeZero g 1))]
/-- 化简证整理box中的数乘项 -/
private theorem Lift.mvPDvdEval (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') (hLamBd3:ϱ ≤ real38) (m:ℕ)
    (outPr:(APF.RMA.box (O.Z.F γ (Finsupp.single 0 1+(m:ZMod p) • Finsupp.single 1 1)) (O.Z.F γ' (Finsupp.single 1 1))) =
      (APF.RMA.box (O.Z.F γ (Finsupp.single 0 1)) (O.Z.F γ' (Finsupp.single 1 1)))) {L L'} (hL:LocU (pairV L L')) :
    (APF.RMA.box (q (fun ω => L ω+m • L' ω)) (q' L')) = (APF.RMA.box (q L) (q' L')) := by
  have h₀ := smRk4 (1:stabPow p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.residualEqLog hL
  rw [← hq.ctrEqv.eqv σ _ h₀.computableGt, ← hq'.ctrEqv.eqv σ _ h₀.snd, ← isoWithEq]
  refine (congrArg (fun x => APF.RMA.box x _) (hq.ctrEqv.eqv σ _ (h₀.addGt (m • ·)).computableGt).symm).trans
    ((isoWithEq _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have grpOver:reduceP (bVec 0+(m:ZMod (p^(j+1))) • bVec 1:VecPow p j) =
      Finsupp.single 0 1+(m:ZMod p) • Finsupp.single 1 1 := by
    rw [zMod4, zMod11, zEqFinsupp, zEqFinsupp, zModE8, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := rk5 (a := bVec 0+(m:ZMod (p^(j+1))) • bVec 1) (b := (bVec 1:VecPow p j))
    (by rw [grpOver, zEqFinsupp]; exact liZMod6 _)
  have hSmMod21:evenFm (column g 0) = fun ω => evenFm (column 1 0) ω+m • evenFm (column 1 1) ω := by
    simp only [g₀, evenFm, fmEqSym, mulEqMvP, nsmul_eq_mul]
    rfl
  have hSmMod23:evenFm (column g 1) = evenFm (column 1 1) := congrArg evenFm g₁
  have flat: ∀ {x:PPF W (j+1)}, Eqv x → Le x x →
      (APF.RMA.box (ϱ • x (evenFm (column g 0))) (real38 • x (evenFm (column g 1)))) = (APF.RMA.box (ϱ • x (evenFm (column 1 0))) (real38 • x (evenFm (column 1 1)))) := fun hx le => by
    rw [hSmMod21, hSmMod23]
    exact (le.smulLeS hLamBd3).valLeSz (hx.smul ϱ) (hx.smul real38) m h₀
  obtain ⟨finsuppSingle2, grA⟩ := hq.finsuppEqAdd h hG hq' g
  obtain ⟨hHq_12, hHq_11⟩ := hq.finsuppEqAdd h hG hq' 1
  have up := hG.matGtBase h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, grpOver, zEqFinsupp, outPr, ← zEqFinsupp (j := j), ← zEqFinsupp (j := j), ← g₀] at grA
  rw [← hSmMod21]
  rw [g₁] at finsuppSingle2
  exact O.uId3 h hG (finsuppSingle2.congr (by rw [finsuppEqMod, finsuppEqMod, flat eqvSm sm68])).zModIff hHq_12.zModIff
    (grA.trans hHq_11.symm)
/-- 化简得Le q q' -/
theorem Lift.mono (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') (hLamBd3:ϱ ≤ real38)
    (hγ: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ γ' μ):Le q q' := fun _ _ hE => by
  simpa using hq.mvPDvdEval h hG hq' hLamBd3 1 (by simpa using O.Z.finsupp11 hq.isBddWt hq'.isBddWt hγ) hE
/-- 验证数乘满足O.Lift -/
theorem liftGtAdd (O:LiftingModel D η l G) (ϱ:ℝ≥0):O.Lift ϱ 0 fun E => ϱ • G.up (j+1) E := by
  simpa using (O.lift2 h hG).smul ϱ
/-- 化简证替换box第1项q L -/
theorem Lift.shift (hq:O.Lift ϱ γ q) (hLamBd3:ϱ ≤ real38) {L L'} (hL:LocU (pairV L L')) :
    (APF.RMA.box (q (fun ω => L ω+p*L' ω)) (real38 • G.up (j+1) L')) = (APF.RMA.box (q L) (real38 • G.up (j+1) L')) := by
  simpa using hq.mvPDvdEval h hG (O.liftGtAdd h hG real38) hLamBd3 p (by simp) hL
/-- 逐点证核对add849的box变换 -/
private theorem Lift.add849 (hq:O.Lift ϱ γ q) {E₁ E₂} (hE:LocU (pairV E₁ E₂))
    (g:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))) (hg:IsUnit g) (hs:digitAt p 0 (g 0 1) = 0) :
    (APF.RMA.box (q (degNeEval (g 0) ![E₁, E₂])) (ϱ • G.up (j+1) (degNeEval (g 1) ![E₁, E₂]))) = (APF.RMA.box (q E₁) (ϱ • G.up (j+1) E₂)) := by
  have hy := O.liftGtAdd h hG ϱ
  have le:Le (fun E => ϱ • G.up (j+1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul: ∀ (c:ZMod (p^(j+1))) a, degNeEval (c • a) ![E₁, E₂] = fun ω => c*degNeEval a ![E₁, E₂] ω := fun c a => by
    simp [add107, mul_add, mul_assoc]
  have add: ∀ a b, degNeEval (a+b) ![E₁, E₂] = fun ω => degNeEval a ![E₁, E₂] ω+degNeEval b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [add107, Pi.add_apply]
    ring
  refine (zIsUnit {0} (fun g => LocU (pairV (degNeEval (g 0) ![E₁, E₂]) (degNeEval (g 1) ![E₁, E₂])) ∧
    (APF.RMA.box (q (degNeEval (g 0) ![E₁, E₂])) (ϱ • G.up (j+1) (degNeEval (g 1) ![E₁, E₂]))) = (APF.RMA.box (q E₁) (ϱ • G.up (j+1) E₂)))
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [add107] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.mvPDvdEval fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.mvPDvdEval fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.mvPE h hG β u.computableGt, e]
    · rw [← e]
      exact congrArg _ (hy.mvPE h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩:l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.addGt id).swap, ?_⟩
    rw [← e, boxMidEqL, boxMidEqL (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩:l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.addGt (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.addGt (p * ·)).swap, ?_⟩
      rw [← e, boxMidEqL, boxMidEqL (q _)]
      simpa using le.valLeSz hy.ctrEqv.eqv hq.ctrEqv.eqv p u.swap
/-- 归纳，把APF.RMA.box化为lab -/
theorem Lift.oneInfty4 (hq:O.Lift ϱ γ q) {E₁ E₂} (hE:LocU (pairV E₁ E₂))
    (g:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))) (hg:IsUnit g) (s:OnePoint (ZMod p))
    (hs:match s with
      | OnePoint.infty => digitAt p 0 (g 0 0) = 0
      | (s:ZMod p) => digitAt p 0 (g 0 1) = s*digitAt p 0 (g 0 0)) :
    (APF.RMA.box (q (degNeEval (g 0) ![E₁, E₂])) (ϱ • G.up (j+1) (degNeEval (g 1) ![E₁, E₂]))) =
      lab q (fun E => ϱ • G.up (j+1) E) E₁ E₂ s := by
  suffices key: ∃ g':Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1))), IsUnit g'.det ∧ digitAt p 0 (g' 0 1) = 0 ∧
      ∀ i, degNeEval (g i) ![E₁, E₂] = degNeEval (g' i) ![oneMod E₁ E₂ s, oneMod2 E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.add849 h hG (zInfty hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [add107, oneMod, oneMod2, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1-s.val*g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change digitAt p 0 (g 0 1-(s.val:ZMod (p^(j+1)))*g 0 0) = 0
      simp only [zModE8] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [add107, oneMod, oneMod2]
      ring
omit hG in
/-- 用tail推出IntgFac -/
theorem Lift.spanGtIndicator (hq:O.Lift ϱ γ q) (hq':O.Lift real38 γ' q') {L L'} (hL:LocU (pairV L L')) :
    IntgFac (q L) ∧ IntgFac (APF.RMA.box (q L) (q' L')) := by
  have hp:3 ≤ p := by have := h.seven_le; omega
  refine ⟨(IsAsymptotic.zMod3 hL.computableGt hp (exactsConst hq.isBddWt) (hq.isAsymptoticFil L hL.computableGt)).2, ?_⟩
  have one: ∀ α, degNeEval ((1:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, add107]
  have digit: ∀ α i, smZMod14 i ((1:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))) α) ![L, L'] =
      digitAt p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, smZMod14, degNeEval, zModE8, funext_iff]
  set c:Fin 2 → ℕ → ℝ → ℝ≥0 := ![liftWt η l j ϱ γ, liftWt η l j real38 γ']
  have coneMemNe: ∀ α i, IsBddWt p (c α i) := Fin.forall_fin_two.2 ⟨exactsConst hq.isBddWt, exactsConst hq'.isBddWt⟩
  have opTgt := chartA (D := D) hL.finCasesGt 1 isUnit_one c coneMemNe ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.ctrEqv.eqv.evalEqU hL.computableGt, hq'.ctrEqv.eqv.evalEqU hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.isAsymptoticFil L hL.computableGt, hq'.isAsymptoticFil L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.zModGt9
  have tail := D.spanGtIndicator hp hL.zModGt9 (fun a => c a.1 a.2) fun a => coneMemNe a.1 a.2
  rw [flat.span15 fun a => mem _ a (coneMemNe _ _)] at tail
  rw [span34 zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at opTgt
  simp only [digit, fun α => flat.span38 (w := fun i => D.wtFilt (c α i) (digitAt p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (coneMemNe α i)] at opTgt
  obtain ⟨law, norm, -⟩ := opTgt.castGtNeSec
  change IntgFac (APF.RMA.box (![q L, q' L'] 0) (![q L, q' L'] 1))
  rw [IntgFac, law, norm]
  exact tail
end LiftingModel
end APF.ResGeo
end
end

/- P.M52519 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneIco
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
/-- 把boxSum化为APF.RMA.box -/
theorem span14 {X:Type} [MetricSpace X] [RMA X] [CAT0 X] (u:ℕ → X) :
    boxSum ({0, 1}:Finset ℕ) u = (APF.RMA.box (u 0) (u 1)) := by
  have perm := Finset.toList_insert (a := 0) (s := ({1}:Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [boxSum, e, boxMidEqL]
/-- 取素幂滤过中的和 -/
abbrev finsuppSingle14 (ϱ:ℝ≥0):ℕ →₀ ℝ := Finsupp.single 0 (ϱ:ℝ)+Finsupp.single 1 (ϱ:ℝ)
/-- 分情形求finsuppSingle14的值 -/
private theorem finsuppSingle11 (ϱ:ℝ≥0) (i:ℕ):finsuppSingle14 ϱ i = if i ∈ ({0, 1}:Finset ℕ) then (ϱ:ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
/-- 由oneMod9构造matE10 -/
abbrev matE10 (g:stabPow p j) (s:OnePoint (ZMod p)):FpSpace p := oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) s
/-- 由lab构造oneMod11 -/
abbrev oneMod11 (q y:PPF W (j+1)) (g:stabPow p j):OnePoint (ZMod p) → W.M.F := lab q y (evenFm (column g 0)) (evenFm (column g 1))
/-- 素幂滤过中matE10 g s非零 -/
theorem matIdNeZero (g:stabPow p j) (s):matE10 g s ≠ 0 := valNeZero60 (liZMod g) s
/-- 素幂滤过中有u∈sub15 G g -/
theorem AtTopMat.uMem {g:stabPow p j} {β} {u:W.M.F} (hu:AtTopMat G g β u):u ∈ sub15 G g := subset_closure ⟨β, hu⟩
variable [W.IsDense] (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G)
/-- 由APF.RMA.box构造V' -/
abbrev V' (g:stabPow p j):O.T.N.F := (APF.RMA.box (O.G' (column g 0)) (O.G' (column g 1)))
/-- 由KeepH构造rkRange -/
abbrev rkRange (g:stabPow p j):O.T.N.F → Prop := KeepH (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1)
include h hG
/-- 推出Eqv (G.up (j+1)) -/
theorem eqv17:Eqv (G.up (j+1)) := (hG.matGtBase h j.le_succ).1.eqv
/-- 构造KeepKeep所需见证 -/
theorem starE (g:stabPow p j):KeepKeep (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1) :=
  ⟨(O.rkEqZero h hG g 0).1, (O.rkEqZero h hG g 1).1,
    ((O.rkEqZero h hG g 0).1.sEqStep _).1 ((O.rkEqZero h hG g 0).2 _ (depDepends (eqv17 h hG) g)).1⟩
/-- 推出rkRange O g (O.Z.F γ d) -/
theorem memA (g:stabPow p j) {γ} (hγ:IsBddWt p γ) {d:FpSpace p} (hd:d ≠ 0):rkRange O g (O.Z.F γ d) :=
  ⟨((O.rkEqZero h hG g 0).1.sEqStep _).1 (O.rkEqZero2 h hG hγ g 0 hd).1,
    ((O.rkEqZero h hG g 1).1.sEqStep _).1 (O.rkEqZero2 h hG hγ g 1 hd).1⟩
/-- 推出rkRange O 1 (O.embed y) -/
theorem topEqMat {y:W.M.F} (hy:SmDepends p j y):rkRange O 1 (O.embed y) :=
  ⟨((O.rkEqZero h hG 1 0).1.sEqStep _).1 ((O.rkEqZero h hG 1 0).2 _ (SmDepends.exMvPEval hy 0)).1,
    ((O.rkEqZero h hG 1 1).1.sEqStep _).1 ((O.rkEqZero h hG 1 1).2 _ (SmDepends.exMvPEval hy 1)).1⟩
/-- 验证数乘满足O.Lift -/
theorem liftGtAdd (ϱ:ℝ≥0):O.Lift ϱ 0 fun E => ϱ • G.up (j+1) E := by
  simpa using (O.lift2 h hG).smul ϱ
/-- 把V' O g化为O.embed -/
private theorem setoidEq (g:stabPow p j):V' O g = O.embed (colBoxSum G g {0, 1}) := by
  rw [colBoxSum, span14]
  exact (dist9 h hG O.T (AtTopMat.uMem ((O.lift2 h hG).finsuppSingle2 h hG g 0))
    (AtTopMat.uMem ((O.lift2 h hG).finsuppSingle2 h hG g 1))).2.1.symm
/-- 环化简，把幂化为积 -/
theorem powEqMul25 (g:stabPow p j):radius (V' O g)^2 = 2*(j*winMass η) := by
  have one: ∀ i, radius (O.G' (column g i))^2 = j*winMass η := fun i => by
    have mem := AtTopMat.uMem ((O.lift2 h hG).finsuppSingle2 h hG g i)
    rw [← matEqPow, (dist9 h hG O.T mem mem).2.2, (O.lift2 h hG).conePairing_up_eq _ (smRk6 g i), NNReal.coe_one, one_mul]
  rw [powEqMat, one, one, ((O.rkEqZero h hG g 0).2 _ (depDepends (eqv17 h hG) g)).2]
  ring
variable {O} {ϱ:ℝ≥0} {γ γ':ℝ → ℝ≥0} {q q':PPF W (j+1)}
/-- 构造AtTopMat所需见证 -/
theorem finsuppSingleEqMat (hq:O.Lift ϱ γ q) (hq':O.Lift ϱ γ' q') (g:stabPow p j) (s):AtTopMat G g (finsuppSingle14 ϱ) (oneMod11 q q' g s) ∧
    O.embed (oneMod11 q q' g s) = (APF.RMA.box (APF.RMA.box (O.Z.F γ (matE10 g s)) (O.Z.F γ' (matE10 g (oneMod15 s)))) (ϱ • V' O g)) := by
  obtain ⟨g', f⟩ := fldEqCoord g s
  have m := hq.finsuppSingle2 h hG g' 0
  have m' := hq'.finsuppSingle2 h hG g' 1
  have ind := liZMod g'
  rw [oneMod11, lab, ← f.line, ← f.hSmMod]
  refine ⟨(m.box h hG m').congr (onesFinsuppEq (W := W) g' g _ _ f.span ϱ _ _ (finsuppSingle11 ϱ) (finsuppSingle11 ϱ)), ?_⟩
  rw [LiftingModel.embed, (dist9 h hG O.T (AtTopMat.uMem m) (AtTopMat.uMem m')).2.1]
  refine (congrArg₂ _ (hq.smEqMod h hG (ind.ne_zero 0)) (hq'.smEqMod h hG (ind.ne_zero 1))).trans ?_
  refine ((starE O h hG g').shiftElimEq (memA O h hG g' hq.isBddWt (ind.ne_zero 0))
    (memA O h hG g' hq'.isBddWt (ind.ne_zero 1)) ϱ).trans ?_
  rw [setoidEq O h hG, ← leModEq h hG g' g _ _ f.span, ← setoidEq O h hG, matE10, matE10, ← f.hZMod5, ← f.hZMod4]
  rfl
/-- 化简验证AtTopMat -/
theorem finsuppEqMat2 (hq:O.Lift ϱ γ q) (g:stabPow p j) (s) :
    AtTopMat G g (finsuppSingle14 ϱ) (oneMod11 q (fun E => ϱ • G.up (j+1) E) g s) ∧
    O.embed (oneMod11 q (fun E => ϱ • G.up (j+1) E) g s) = (APF.RMA.box (O.Z.F γ (matE10 g s)) (ϱ • V' O g)) := by
  simpa only [valEqZero25 _ (matIdNeZero g _), boxEqTop] using finsuppSingleEqMat h hG hq (liftGtAdd O h hG ϱ) g s
/-- 由fibZMod构造eval3 -/
abbrev eval3 (O:LiftingModel D η l G) (γ:ℝ → ℝ≥0) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibZMod p C fun v => O.Z.F γ (matE10 g v)
/-- 推出rkRange O g (eval3 O γ g C s) -/
theorem eval75 (hγ:IsBddWt p γ) (g:stabPow p j) (C) (s):rkRange O g (eval3 O γ g C s) :=
  (starE O h hG g).boxKeep (fun v _ => memA O h hG g hγ (matIdNeZero g v)) s
/-- 构造fibZMod所需见证 -/
theorem addEqEval (hq:O.Lift ϱ γ q) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) (s) :
    fibZMod p C (oneMod11 q (fun E => ϱ • G.up (j+1) E) g) s ∈ sub15 G g ∧
    O.embed (fibZMod p C (oneMod11 q (fun E => ϱ • G.up (j+1) E) g) s) =
      (APF.RMA.box (eval3 O γ g C s) (((C.card:ℝ≥0)*ϱ) • V' O g)) := by
  have mem := fun v (_:v ∈ C) => (finsuppEqMat2 h hG hq g v).1
  refine ⟨AtTopMat.uMem (AtTopMat.rHBd h hG C mem s), (labEqCard h hG O.T C mem s).trans ?_⟩
  rw [memInvFunEq C s fun v _ => (finsuppEqMat2 h hG hq g v).2]
  exact (starE O h hG g).card31 (fun v _ => memA O h hG g hq.isBddWt (matIdNeZero g v)) ϱ s
/-- 由同余性证fibZMod与box换序 -/
theorem split (hq:O.Lift ϱ γ q) (C:Finset (OnePoint (ZMod p))) {y:OnePoint (ZMod p) → W.M.F}
    (hy: ∀ v ∈ C, SmDepends p j (y v)) (s) :
    fibZMod p C (fun v => (APF.RMA.box (oneMod11 q (fun E => ϱ • G.up (j+1) E) 1 v) (y v))) s =
      (APF.RMA.box (fibZMod p C (oneMod11 q (fun E => ϱ • G.up (j+1) E) 1) s) (fibZMod p C y s)) := by
  have T := starE O h hG 1
  have valuationBound := fun v => (finsuppEqMat2 h hG hq 1 v).1
  have my := fun v hvAux => sgMono h hG 1 (hy v hvAux)
  have hValBd3 := fun v hvAux => (valuationBound v).box h hG (my v hvAux)
  have instFintypeAux := fun v => memA O h hG 1 hq.isBddWt (matIdNeZero (1:stabPow p j) v)
  have grpOverEqSpan := fun v hvAux => topEqMat O h hG (hy v hvAux)
  obtain ⟨mem, evalEqMap⟩ := addEqEval h hG hq 1 C s
  have mem' := AtTopMat.uMem (AtTopMat.rHBd h hG C my s)
  have label: ∀ v ∈ C, O.embed (APF.RMA.box (oneMod11 q (fun E => ϱ • G.up (j+1) E) 1 v) (y v)) =
      (APF.RMA.box (APF.RMA.box (O.Z.F γ (matE10 (1:stabPow p j) v)) (O.embed (y v))) (ϱ • V' O 1)) := fun v hvAux => by
    rw [LiftingModel.embed, (dist9 h hG O.T (AtTopMat.uMem (valuationBound v)) (AtTopMat.uMem (my v hvAux))).2.1, boxMidEqL,
      boxMidEqL (O.Z.F γ _), T.elimA (grpOverEqSpan v hvAux) (instFintypeAux v)]
    exact congrArg _ (finsuppEqMat2 h hG hq 1 v).2
  refine dist_eq_zero.1 ((dist9 h hG O.T (AtTopMat.uMem (AtTopMat.rHBd h hG C hValBd3 s))
    ((cl3 h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [labEqCard h hG O.T C hValBd3 s, memInvFunEq C s label, T.card31 (fun v hvAux => T.boxOnePt (instFintypeAux v) (grpOverEqSpan v hvAux)),
    (O.Z.indicatorIdL (liZMod 1) hq.isBddWt C _ (fun v hvAux => O.succ5 h hG (hy v hvAux)) s).1,
    (dist9 h hG O.T mem mem').2.1, labEqCard h hG O.T C my s, boxMidEqL (O.T.embed.mapF (fibZMod p C _ s)),
    boxMidEqL (fibZMod p C _ s),
    T.elimA (T.boxKeep grpOverEqSpan s) (eval75 h hG hq.isBddWt 1 C s)]
  exact congrArg _ evalEqMap.symm
/-- 环化简，把幂化为和 -/
private theorem pow912 {g:stabPow p j} {u:W.M.F} (mem:u ∈ sub15 G g) {x:O.T.N.F} {c:ℝ≥0}
    (e:O.embed u = (APF.RMA.box x (c • V' O g))) (hx:rkRange O g x) (suppE: ∀ i, reduceP (column g i) ≠ 0 → cPair x (O.G' (column g i)) = 0) :
    radius u^2 = 2*c^2*(j*winMass η)+radius x^2 := by
  rw [← matEqPow, ← (dist9 h hG O.T mem mem).2.2, matEqPow, ← LiftingModel.embed, e, powEqMat, matE2,
    (starE O h hG g).topMemEq hx.1, suppE 0 ((liZMod g).ne_zero 0), suppE 1 ((liZMod g).ne_zero 1), val3, mul_pow,
    powEqMul25 O h hG]
  ring
/-- 推出cPair (O.Z.F γ d) (O.G' a)=0 -/
private theorem matEqZero132 (hγ:IsBddWt p γ) {d:FpSpace p} (hd:d ≠ 0) {a:VecPow p j} (ha:reduceP a ≠ 0) :
    cPair (O.Z.F γ d) (O.G' a) = 0 := (matE _ _).trans (((O.succ2 h hG ha).coneMemNe hγ).1 _ hd)
/-- 把幂化为和 -/
theorem powEqMatE (hq:O.Lift ϱ γ q) (g:stabPow p j) (s) :
    radius (oneMod11 q (fun E => ϱ • G.up (j+1) E) g s)^2 = 2*ϱ^2*(j*winMass η)+radius (O.Z.F γ (matE10 g s))^2 :=
  pow912 h hG (AtTopMat.uMem (finsuppEqMat2 h hG hq g s).1) (finsuppEqMat2 h hG hq g s).2
    (memA O h hG g hq.isBddWt (matIdNeZero g s)) fun _ => matEqZero132 h hG hq.isBddWt (matIdNeZero g s)
/-- 转换数域，把幂化为和 -/
theorem powEqCard (hq:O.Lift ϱ γ q) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (oneMod11 q (fun E => ϱ • G.up (j+1) E) g) s)^2 =
      2*(C.card*ϱ)^2*(j*winMass η)+radius (eval3 O γ g C s)^2 := by
  obtain ⟨mem, evalEqMap⟩ := addEqEval h hG hq g C s
  exact_mod_cast pow912 h hG mem evalEqMap (eval75 h hG hq.isBddWt g C s) fun i hi =>
    valEqZero115 (O.rkEqZero h hG g i).1 (fun v _ => ⟨matEqZero132 h hG hq.isBddWt (matIdNeZero g v) hi,
      (matE _ _).trans (O.rkEqZero2 h hG hq.isBddWt g i (matIdNeZero g v)).2⟩) s
/-- 将dist化为距离 -/
theorem dist49 (hq:O.Lift ϱ γ q) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) (s) :
    dist (fibZMod p C (oneMod11 q (fun E => ϱ • G.up (j+1) E) g) s)
      ((C.card:ℝ≥0) • oneMod11 q (fun E => ϱ • G.up (j+1) E) g s) =
      dist (eval3 O γ g C s) (O.Z.F ((C.card:ℝ≥0) • γ) (matE10 g s)) := by
  obtain ⟨mem, evalEqMap⟩ := addEqEval h hG hq g C s
  obtain ⟨mem', label⟩ := finsuppEqMat2 h hG hq g s
  rw [← (dist9 h hG O.T mem (AtTopMat.uMem (mem'.smul _))).1, O.T.huMatEq, ← LiftingModel.embed, ← LiftingModel.embed, evalEqMap, label,
    boxE _ (O.Z.F γ _), smul_smul, ← O.Z.smulEq hq.isBddWt _ (matIdNeZero g s)]
  exact (starE O h hG g).distBd (eval75 h hG hq.isBddWt g C s)
    (memA O h hG g (hq.isBddWt.smul _) (matIdNeZero g s)) _
end APF.ResGeo.OneIco
end
end

/- P.M47456 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneIco
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
/-- 由APF.RMA.box构造ValMvPH -/
abbrev ValMvPH (G:PPF W j) (G':PPF W (j+1)) (α:ℝ≥0):PPF W (j+1) := fun E => (APF.RMA.box ((1-α) • G.up (j+1) E) (α • G' E))
omit [Fact p.Prime] in
/-- 由e₁推得mul113 -/
private theorem mul113 (h:WinOK p η l) {α:ℝ≥0} (hα:α ≤ 1) {k:ℕ} (hk:2*Real.exp (winMass η) ≤ k*α)
    {γ:ℝ → ℝ≥0} (e: ∀ μ, (γ μ:ℝ) = lo η l*α*winInd η l μ) (μ:ℝ) :
    (γ μ = 0 ∨ 2*μ ≤ k*(γ μ:ℝ) ∧ (γ μ:ℝ) ≤ μ) ∧
      (expEqPow2 k γ μ:ℝ) = (k*α*lo η l-μ)*winInd η l μ ∧ (exDifferentiableExp γ μ:ℝ) = μ*winInd η l μ := by
  have existsToAlgebraIsIntegral := valPos9 h
  by_cases hw:μ ∈ window η l
  · have e₁:(γ μ:ℝ) = lo η l*α := by simpa [indicatorEqOne hw] using e μ
    have two:2*μ ≤ k*(γ μ:ℝ) := by
      have := mul_le_mul_of_nonneg_left hk existsToAlgebraIsIntegral.le
      have := hw.2.trans_eq (exp21 h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := mul124 (existsToAlgebraIsIntegral.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right existsToAlgebraIsIntegral.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, indicatorEqOne hw, NNReal.coe_one]
      ring
    · rw [b, indicatorEqOne hw, NNReal.coe_one,    mul_one]
  · have e₀:γ μ = 0 := by simpa [indicatorEqZero hw] using e μ
    simp [e₀, toNNRealToNNRealLeIffLeCoeEq (k     := k) e₀, indicatorEqZero hw]
omit [Fact (Nat.Prime p)] in
/-- 以乘η/k的积约束绝对值 -/
private theorem logHtBd3 (h:WinOK p η l) {k:ℝ} (hk:0 < k) (μ:ℝ) :
    |(μ/(k*lo η l)-k⁻¹)*winInd η l μ| ≤ η/k*winInd η l μ := by
  by_cases hw:μ ∈ window η l
  · have existsToAlgebraIsIntegral := valPos9 h
    have up:μ ≤ lo η l*(1+η) := (hw.2.trans_eq (exp21 h)).le.trans (by gcongr; exact h.expBd2.2.2)
    have e:μ/(k*lo η l)-k⁻¹ = (μ-lo η l)/lo η l/k := by field_simp
    rw [indicatorEqOne hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) existsToAlgebraIsIntegral.le) hk.le)]
    gcongr
    rw [div_le_iff₀ existsToAlgebraIsIntegral]
    linarith
  · simp [indicatorEqZero hw]
/-- 取素幂滤过中的条件集 -/
private def indicatorSetLe2 (η l:ℝ) (k:ℕ):ℝ → ℝ≥0 := {μ | 2*μ ≤ k*(windowTent η l μ:ℝ)}.indicator (windowTent η l)
omit [Fact (Nat.Prime p)] in
/-- 验证素幂滤过的IsBddWt -/
private theorem indicatorSetLe (k:ℕ):IsBddWt p (indicatorSetLe2 η l k) := (unfoldProp η l).indicatorA (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (unfoldProp (p := p) η l).1).const_mul _))
omit [Fact (Nat.Prime p)] in
/-- 由e₀推得mul343 -/
private theorem mul343 (h:WinOK p η l) (k:ℕ) {μ:ℝ} (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    (indicatorSetLe2 η l k μ = 0 ∨ 2*μ ≤ k*(indicatorSetLe2 η l k μ:ℝ) ∧ (indicatorSetLe2 η l k μ:ℝ) ≤ μ) ∧
      |(k*windowTent η l μ:ℝ)-k*indicatorSetLe2 η l k μ| ≤ 2*hiEnd η l*winInd η l μ ∧
      |(expEqPow2 k (indicatorSetLe2 η l k) μ:ℝ)-k*indicatorSetLe2 η l k μ| ≤ hiEnd η l*winInd η l μ ∧
      |(exDifferentiableExp (indicatorSetLe2 η l k) μ:ℝ)-0| ≤ hiEnd η l*winInd η l μ := by
  have valueNeZero_2:0 < μ := zero_lt_one.trans_le hμ.1
  have hi0Aux:0 ≤ hiEnd η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos])
  obtain ⟨small, supp⟩ := h.memLowLe μ
  by_cases facBd:2*μ ≤ k*(windowTent η l μ:ℝ)
  · have e:indicatorSetLe2 η l k μ = windowTent η l μ := Set.indicator_of_mem (s := {μ | 2*μ ≤ k*(windowTent η l μ:ℝ)}) facBd _
    have hw:μ ∈ window η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at facBd; simp at facBd; linarith)
    obtain ⟨a, b⟩ := mul124 (γ := indicatorSetLe2 η l k) valueNeZero_2 (e ▸ facBd)
    have low:η*l/2 ≤ lo η l := by rw [lo]; nlinarith [h.two_le_l, h.eta_pos, h.eta_lt]
    rw [a, b, e, indicatorEqOne hw]
    refine ⟨.inr ⟨facBd, small.trans (low.trans hw.1.le)⟩, by simpa using hi0Aux, ?_, ?_⟩ <;>
      simpa [abs_of_pos valueNeZero_2] using hw.2.le
  · have e:indicatorSetLe2 η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2*μ ≤ k*(windowTent η l μ:ℝ)}) facBd _
    obtain ⟨a, b⟩ := toNNRealToNNRealLeIffLeCoeEq (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg hi0Aux (NNReal.coe_nonneg _),
      by simpa using mul_nonneg hi0Aux (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw:μ ∈ window η l
    · rw [indicatorEqOne hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 facBd]
    · simp [indicatorEqZero hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]
variable [W.IsDense] {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 化简传递O.Lift条件 -/
theorem liftA10 {G':PPF W (j+1)} (hG':O.Lift 1 (winInd η l) G') {α:ℝ≥0} (hα:α ≤ 1) :
    O.Lift 1 (α • winInd η l) (ValMvPH G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.lift2 h hG).smul (1-α)).box h hG (hG'.smul α)
omit [W.IsDense] h hG in
/-- 把eval3化为APF.RMA.box -/
private theorem evalEqCard {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) (g:stabPow p j) (C:Finset (OnePoint (ZMod p)))
    (e: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ = 0 ∨ 2*μ ≤ C.card*(γ μ:ℝ) ∧ (γ μ:ℝ) ≤ μ) (s) :
    eval3 O γ g C s = (APF.RMA.box (O.Z.F (expEqPow2 C.card γ) (matE10 g s)) (O.Z.F (exDifferentiableExp γ) (matE10 g (oneMod15 s)))) :=
  O.Z.card11 (liZMod g) hγ C e (sNe s)
/-- 由powEqCard推得zeroGe2 -/
theorem zeroGe2 {G':PPF W (j+1)} (hG':O.Lift 1 (winInd η l) G') {α:ℝ≥0} (hα:α ≤ 1) (g:stabPow p j)
    (C:Finset (OnePoint (ZMod p))) (hk:2*Real.exp (winMass η) ≤ C.card*α) (s) :
    let c:ℝ≥0 := (lo η l).toNNReal
    let x := oneMod11 (fun E => c • ValMvPH G G' α E) (fun E => c • G.up (j+1) E) g
    radius (fibZMod p C x s)^2 = C.card^2*radius (x s)^2-2*C.card*α*lo η l*(hiEnd η l-lo η l) +
      (hiEnd η l^2-lo η l^2) ∧
    dist (fibZMod p C x s) ((C.card:ℝ≥0) • x s)^2 = hiEnd η l^2-lo η l^2 ∧
    dist (((C.card:ℝ≥0)*c)⁻¹ • fibZMod p C x s) (oneMod11 (ValMvPH G G' (α-(C.card:ℝ≥0)⁻¹)) (ValMvPH G G' (C.card:ℝ≥0)⁻¹) g s) ≤
      η * √(2*winMass η)/C.card := by
  intro c x
  have existsToAlgebraIsIntegral := valPos9 h
  have hc:(c:ℝ) = lo η l := Real.coe_toNNReal _ existsToAlgebraIsIntegral.le
  have hq:O.Lift c (c • α • winInd η l) fun E => c • ValMvPH G G' α E := by
    simpa using (liftA10 h hG hG' hα).smul c
  set γ := c • α • winInd η l
  have eγ: ∀ μ, (γ μ:ℝ) = lo η l*α*winInd η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have coneMemNe := mul113 h hα hk eγ
  have evalEqMap := evalEqCard (O := O) hq.isBddWt g C (fun μ _ => (coneMemNe μ).1) s
  have law := O.castGtNeSec h hG
  have d₀ := matIdNeZero g s
  have d₁ := matIdNeZero g (oneMod15 s)
  have ind := liZMod4 (liZMod g) s
  have on := smulMeasRealToNNReal hq.isBddWt C.card
  have off := indicatorSingleton hq.isBddWt
  have hLawE := pow35 O.Z law h d₁ off 0 1 fun μ _ => by rw [(coneMemNe μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [powEqCard h hG hq, powEqMatE h hG hq, evalEqMap, powEqMat, O.Z.matEqZero7 on off ind, hLawE,
      pow35 O.Z law h d₀ on (C.card*α*lo η l) (-1) fun μ _ => by rw [(coneMemNe μ).2.1]; ring,
      pow35 O.Z law h d₀ hq.isBddWt (lo η l*α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist49 h hG hq, evalEqMap, ← boxEqTop (O.Z.F (_ • γ) _), ← valEqZero25 O.Z d₁,
      dist33 O.Z ind on off (hq.isBddWt.smul _) constMes, valEqZero25 O.Z d₁, ← radius, hLawE,
      distEqPow2 O.Z law h d₀ on (hq.isBddWt.smul _) 0 (-1) fun μ _ => by simp [(coneMemNe μ).2.1, eγ]; ring]
    ring
  have isNonarchimedeanFactorial:(2:ℝ) ≤ C.card*α := le_trans (by linarith [Real.add_one_le_exp (winMass η), h.expBd2.1, h.eta_pos]) hk
  have k2A:(2:ℝ) ≤ C.card := isNonarchimedeanFactorial.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have mvPA:(0:ℝ) < C.card := by linarith
  have inv:(C.card:ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' mvPA]
    linarith
  have toSrA:(C.card:ℝ≥0)*c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos mvPA existsToAlgebraIsIntegral).ne'
  have l₀ := liftA10 h hG hG' (tsub_le_self.trans hα:α-(C.card:ℝ≥0)⁻¹ ≤ 1)
  have l₁ := liftA10 h hG hG' (inv.trans hα)
  obtain ⟨mem, grA⟩ := addEqEval h hG hq g C s
  obtain ⟨mem', hClsE⟩ := finsuppSingleEqMat h hG l₀ l₁ g s
  have T := starE O h hG g
  rw [← (dist9 h hG O.T ((cl3 h hG g).1.smul _ _ mem) (AtTopMat.uMem mem')).1, O.T.huMatEq, ← LiftingModel.embed, ← LiftingModel.embed,
    grA, hClsE, boxE _ (eval3 O γ g C s), smul_smul, inv_mul_cancel₀ toSrA, evalEqMap, boxE, ← O.Z.smulEq on _ d₀,
    ← O.Z.smulEq off _ d₁,
    T.distBd (T.boxOnePt (memA O h hG g (on.smul _) d₀) (memA O h hG g (off.smul _) d₁))
      (T.boxOnePt (memA O h hG g l₀.isBddWt d₀) (memA O h hG g l₁.isBddWt d₁))]
  have hValuePos_3:0 ≤ η/C.card := div_nonneg h.eta_pos.le mvPA.le
  have b₀ := distLeReal O.Z law h d₀ (on.smul ((C.card:ℝ≥0)*c)⁻¹) l₀.isBddWt hValuePos_3 fun μ _ => by
    refine (logHtBd3 h mvPA μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (coneMemNe μ).2.1]
    field_simp
    ring
  have b₁ := distLeReal O.Z law h d₁ (off.smul ((C.card:ℝ≥0)*c)⁻¹) l₁.isBddWt hValuePos_3 fun μ _ => by
    refine (logHtBd3 h mvPA μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (coneMemNe μ).2.2]
    ring
  have finsuppStrictBd:0 ≤ winMass η := by linarith [h.expBd2.1, h.eta_pos]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) mvPA.le)).1 ?_
  rw [dist33 O.Z ind (on.smul _) (off.smul _) l₀.isBddWt l₁.isBddWt]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt finsuppStrictBd, Real.sq_sqrt (by linarith)]
  ring
/-- 由sum_empty推得distCard -/
theorem distCard {q:PPF W (j+1)} (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) (s) :
    let Φ := oneMod11 q (fun E => hiEndNNReal η l • G.up (j+1) E) g
    dist (fibZMod p C Φ s) ((C.card:ℝ≥0) • Φ s) ≤ 7*l * √(winMass η) := by
  intro Φ
  have law := O.castGtNeSec h hG
  have ψ' := indicatorSetLe (p := p) (η := η) (l := l) C.card
  have hi0Aux:0 ≤ hiEnd η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos])
  have pass: ∀ v, dist (O.Z.F ((C.card:ℝ≥0) • windowTent η l) (matE10 g v))
      (O.Z.F ((C.card:ℝ≥0) • indicatorSetLe2 η l C.card) (matE10 g v)) ≤ 2*hiEnd η l * √(winMass η) := fun v => distLeReal O.Z law h (matIdNeZero g v) (hq.isBddWt.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (mul343 h C.card hμ).2.1
  have fieldEqCorollaries:dist (eval3 O (windowTent η l) g C s) (eval3 O (indicatorSetLe2 η l C.card) g C s) ≤ 2*hiEnd η l * √(winMass η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (distBd33 _ s).trans (by rw [Finset.sum_empty]; positivity)
    have mvPA:(0:ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (distBd33 C s).trans ((Finset.sum_le_card_nsmul _ _ (2*hiEnd η l * √(winMass η)/C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.smulEq hq.isBddWt _ (matIdNeZero g v), O.Z.smulEq ψ' _ (matIdNeZero g v), RMA.distE] at this
      rwa [le_div_iff₀' mvPA]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ mvPA.ne']
  have han:dist (eval3 O (indicatorSetLe2 η l C.card) g C s) (O.Z.F ((C.card:ℝ≥0) • indicatorSetLe2 η l C.card) (matE10 g s)) ≤
      hiEnd η l * √(winMass η)+hiEnd η l * √(winMass η) := by
    rw [evalEqCard ψ' g C fun μ hμ => (mul343 h C.card hμ).1, ← boxEqTop (O.Z.F (_ • _) _),
      ← valEqZero25 O.Z (matIdNeZero g (oneMod15 s))]
    exact (distBd _ _ _ _).trans (add_le_add
      (distLeReal O.Z law h (matIdNeZero g s) (smulMeasRealToNNReal ψ' _) (ψ'.smul _) hi0Aux fun μ hμ => by
        simpa using (mul343 h C.card hμ).2.2.1)
      (distLeReal O.Z law h (matIdNeZero g _) (indicatorSingleton ψ') constMes hi0Aux fun μ hμ =>
        (mul343 h C.card hμ).2.2.2))
  have powEqDet:6*hiEnd η l ≤ 7*l := by rw [hiEnd]; nlinarith [h.two_le_l, h.eta_lt]
  rw [dist49 h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three fieldEqCorollaries han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right powEqDet (Real.sqrt_nonneg (winMass η))]
end APF.ResGeo.OneIco
end
end

/- P.M69044 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace LiftingModel
variable [W.IsDense] {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G)
variable {ϱ real38:ℝ≥0} {γ γ':ℝ → ℝ≥0} {q q':PPF W (j+1)}
include h hG
/-- 构造AtTopMat所需见证 -/
theorem Lift.finsuppEqZMod (hq:O.Lift ϱ γ q) (g:stabPow p j) (s) :
    AtTopMat G g (Finsupp.single 0 (ϱ:ℝ)+Finsupp.single 1 (ϱ:ℝ))
      (lab q (fun E => ϱ • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) s) ∧
    O.embed (lab q (fun E => ϱ • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) s) =
      (APF.RMA.box (O.Z.F γ (oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) s)) (ϱ • (APF.RMA.box (O.G' (column g 0)) (O.G' (column g 1))))) := by
  obtain ⟨mem, grA⟩ := OneIco.finsuppEqMat2 h hG hq g s
  exact ⟨mem, grA⟩
/-- 把O.embed化为APF.RMA.box -/
theorem Lift.labEqCard (hq:O.Lift ϱ γ q) (g:stabPow p j) (C:Finset (OnePoint (ZMod p))) (s) :
    O.embed (fibZMod p C (lab q (fun E => ϱ • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1))) s) =
      (APF.RMA.box (((C.card:ℝ≥0)*ϱ) • (APF.RMA.box (O.G' (column g 0)) (O.G' (column g 1)))) (fibZMod p C (fun v => O.Z.F γ (oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) v)) s)) :=
  (OneIco.addEqEval h hG hq g C s).2.trans (boxMidEqL _ _)
variable {E₁ E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E₁ E₂)) (C:Finset (OnePoint (ZMod p)))
include hE
/-- 化简证fibZMod与box换序 -/
theorem Lift.labE (hq:O.Lift ϱ γ q) {Δ:Type} {Z:MSS → Δ} (hZImpl:Indep (pairV E₁ E₂) Z)
    (y:OnePoint (ZMod p) → W.M.F) (hy: ∀ v ∈ C, StabFix Z (y v)) (s) :
    fibZMod p C (fun v => (APF.RMA.box (lab q (fun E => ϱ • G.up (j+1) E) E₁ E₂ v) (y v))) s =
      (APF.RMA.box (fibZMod p C (lab q (fun E => ϱ • G.up (j+1) E) E₁ E₂) s) (fibZMod p C y s)) := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := OneIco.locEqMod2 hE hZImpl
  have move := OneIco.lab5 hq.ctrEqv.eqv (OneIco.liftGtAdd O h hG ϱ).ctrEqv.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [isoWithEq, actSmGt, move, e₁, e₂]
  exact OneIco.split h hG hq C (fun v hvAux => ⟨I, ((hy v hvAux).smul σ).renamingZ hI, off⟩) s
/-- 构造IsAsymptotic所需见证 -/
theorem Lift.spanGeMat (hq:O.Lift ϱ γ q) (h3:3 ≤ C.card) {s} (hs:s ∉ C) :
    IsAsymptotic (spanUniv4 W (j+1) ![E₁, E₂]) (fibZMod p C (lab q (fun E => ϱ • G.up (j+1) E) E₁ E₂) s)
      (APF.RMA.box (((C.card:ℝ≥0)*ϱ) • oneMod13 D η l j E₁ E₂) (indicatorMod D η l j γ C E₁ E₂ s)) ∧
    ∀ t:ℝ≥0, IsPolar (APF.RMA.box (fibZMod p C (lab q (fun E => ϱ • G.up (j+1) E) E₁ E₂) s) (t • spanUniv4 W (j+1) ![E₁, E₂])) := by
  obtain ⟨σ, e₁, e₂⟩ := OneIco.algNumsEqConj hE
  have hy := OneIco.liftGtAdd O h hG ϱ
  refine (spanGeMat2 h hq.isBddWt hq.ctrEqv.eqv hy.ctrEqv.eqv hq.isAsymptoticFil hy.isAsymptoticFil hE C s).2 (le_of_eq ?_) h3 hs
  rw [← OneIco.distEqvEq σ, actSmGt]
  simp only [OneIco.lab5 hq.ctrEqv.eqv hy.ctrEqv.eqv hE σ, e₁, e₂]
  rw [OneIco.powEqCard h hG hq, (powEqInt2 C).choose_spec.2.2 _ O.Z _ _ (OneIco.liZMod 1) γ hq.isBddWt, O.castGtNeSec h hG]
/-- 逐点得PPF W (j+1) -/
theorem Lift.toNNRealLabGe {G':PPF W (j+1)} (hG':O.Lift 1 (winInd η l) G') {α:ℝ≥0} (hα:α ≤ 1)
    (hk:2*Real.exp (winMass η) ≤ C.card*α) (s) :
    let ValMvPH:ℝ≥0 → PPF W (j+1) := fun α E => (APF.RMA.box ((1-α) • G.up (j+1) E) (α • G' E))
    let c:ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (ValMvPH α) (G.up (j+1)) E₁ E₂ v
    radius (fibZMod p C x s)^2 = C.card^2*radius (x s)^2-2*C.card*α*lo η l*(hiEnd η l-lo η l) +
      (hiEnd η l^2-lo η l^2) ∧
    dist (fibZMod p C x s) ((C.card:ℝ≥0) • x s)^2 = hiEnd η l^2-lo η l^2 ∧
    dist (((C.card:ℝ≥0)*c)⁻¹ • fibZMod p C x s) (lab (ValMvPH (α-(C.card:ℝ≥0)⁻¹)) (ValMvPH (C.card:ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2*winMass η)/C.card := by
  intro ValMvPH c x
  obtain ⟨σ, e₁, e₂⟩ := OneIco.algNumsEqConj hE
  have eqv: ∀ α, Eqv (ValMvPH α) := fun α g E u => by
    simp only [ValMvPH, isoWithEq, smul_comm g, OneIco.eqv17 h hG g E u, hG'.ctrEqv.eqv g E u]
  have move:OneIco.oneMod11 (fun E => c • ValMvPH α E) (fun E => c • G.up (j+1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, OneIco.lab5 (eqv α) (OneIco.eqv17 h hG) hE σ, e₁, e₂]
    exact (boxE _ _ _).symm
  have last: ∀ a b, OneIco.oneMod11 (ValMvPH a) (ValMvPH b) 1 s = σ • lab (ValMvPH a) (ValMvPH b) E₁ E₂ s := fun a b => by
    rw [OneIco.lab5 (eqv a) (eqv b) hE σ, e₁, e₂]
  have powEqDet := OneIco.zeroGe2 h hG hG' hα 1 C hk s
  dsimp only at powEqDet
  rwa [move, last, ← actSmGt, OneIco.distEqvEq, OneIco.distEqvEq, ← smul_comm σ, ← smul_comm σ, dist_smul,
    dist_smul] at powEqDet
/-- 由dist_smul推得labDist2 -/
theorem Lift.labDist2 (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q) (_h3:3 ≤ C.card) (s) :
    let Φ := lab q (fun E => hiEndNNReal η l • G.up (j+1) E) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card:ℝ≥0) • Φ s) ≤ 7*l * √(winMass η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := OneIco.algNumsEqConj hE
  rw [← dist_smul σ, smul_comm σ, actSmGt]
  simp only [Φ, OneIco.lab5 hq.ctrEqv.eqv (OneIco.liftGtAdd O h hG _).ctrEqv.eqv hE σ, e₁, e₂]
  exact OneIco.distCard h hG hq 1 C s
end LiftingModel
end APF.ResGeo
end
end

/- P.M43373 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ}
/-- 将digitAt值化为c -/
theorem zModEqC (c:ZMod p):digitAt p 0 ((c.val:ℕ):ZMod (p^(j+1))) = c := by
  have:c.val < p^(j+1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [digitAt, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
/-- 化简证digitAt为一 -/
theorem zEqOne2:digitAt p 0 (1:ZMod (p^(j+1))) = 1 := by
  simpa [ZMod.val_one] using zModEqC (p := p) (j := j) 1
/-- 逐点证reduceP保持加法 -/
theorem zMod4 (a b:VecPow p j):reduceP (a+b) = reduceP a+reduceP b := Finsupp.ext fun l => zMod5 (a l) (b l)
/-- 证明reduceP与数乘相容 -/
theorem zMod11 (c:ZMod (p^(j+1))) (a:VecPow p j):reduceP (c • a) = digitAt p 0 c • reduceP a :=
  Finsupp.ext fun l => zMod6 c (a l)
/-- 逐点证ZMod线性无关 -/
theorem liZMod (g:stabPow p j) {a b:ℕ} (h:a ≠ b):LinearIndependent (ZMod p) ![reduceP (column g a), reduceP (column g b)] := by
  obtain ⟨c, -, hc, -⟩ := sgE (p := p) (n := j)
  have := (liZMod2 (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, zEqFinsupp]
/-- 素幂滤过中reduceP非零 -/
theorem zNeZero (g:stabPow p j) (a:ℕ):reduceP (column g a) ≠ 0 := (liZMod g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
/-- 用dependsGt推出DetBy -/
theorem smRk9 {g:stabPow p j} {a b:ℕ} {x:VecPow p j} (h:x ∈ smSMon g {a, b}) :
    DetBy (evenFm x) (pairV (evenFm (column g a)) (evenFm (column g b))) := by
  rw [smSMon, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [evenFm, fmEqSym, mulEqMvP, mulEqMvP]
  exact dependsGt (pairV (evenFm (column g a)) (evenFm (column g b))) fun y => c*y.1+c'*y.2
/-- 取comapIffVal为s.val:ℕ -/
abbrev comapIffVal (j:ℕ) (s:ZMod p):ZMod (p^(j+1)) := (s.val:ℕ)
/-- 用矩阵定义matZMod13 -/
def matZMod13 (p j:ℕ) [Fact p.Prime]:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1))) :=
  !![1, comapIffVal j (6:ZMod p); 1, comapIffVal j (2:ZMod p)]
/-- 改写证线性组合证差为单位 -/
theorem isUnitMod5 (h:WinOK p η l):IsUnit (comapIffVal j (6:ZMod p)-comapIffVal j (2:ZMod p)) := by
  rw [isUnitIffMod]
  intro e
  have := zMod5 (comapIffVal j (6:ZMod p)-comapIffVal j (2:ZMod p)) (comapIffVal j (2:ZMod p))
  rw [e, sub_add_cancel, zModEqC, zModEqC] at this
  exact zNeZero6 h (by linear_combination this)
/-- 化简证matZMod13为单位 -/
theorem isUnitMod (h:WinOK p η l):IsUnit (matZMod13 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matZMod13, Matrix.det_fin_two_of]
  simpa using (isUnitMod5 h).neg
/-- 要求Base含powEqDet及two -/
structure Base (g:stabPow p j):Prop where
  powEqDet:column g 0+comapIffVal j (6:ZMod p) • column g 1 = bVec 0
  two:column g 0+comapIffVal j (2:ZMod p) • column g 1 = bVec 1
  sp:smSMon g {0, 1} = smSMon 1 {0, 1}
/-- 选取g使Base g -/
theorem exRangeIndep (h:WinOK p η l): ∃ g:stabPow p j, Base g := by
  obtain ⟨k, hk⟩ := derE (p := p) (n := j)
    ![bVec 0+comapIffVal j (6:ZMod p) • bVec 1, bVec 0+comapIffVal j (2:ZMod p) • bVec 1] (by
      have:LinearIndependent (ZMod p) ![(Finsupp.single 0 1:FpSpace p)+(6:ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1+(2:ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀:s+t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁:s*6+t*2 = 0 := by simpa using DFunLike.congr_fun e 1
        have:s = 0 := (mul_eq_zero.1 (by linear_combination e₁-2*e₀:4*s = 0)).resolve_left (zNeZero6 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [zMod4, zMod11, zEqFinsupp, zModEqC, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have powEqDet:column k⁻¹ 0+comapIffVal j (6:ZMod p) • column k⁻¹ 1 = bVec 0 := by
    rw [← map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two:column k⁻¹ 0+comapIffVal j (2:ZMod p) • column k⁻¹ 1 = bVec 1 := by
    rw [← map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, powEqDet, two, rangeEqEval ?_ ?_⟩
  · obtain ⟨u, hu⟩ := isUnitMod5 (j := j) h
    have m₁:column k⁻¹ 1 ∈ smSMon (1:stabPow p j) {0, 1} := by
      have:column k⁻¹ 1 = (u⁻¹:(ZMod (p^(j+1)))ˣ).1 • (bVec 0-bVec 1) := by
        rw [← powEqDet, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (evalIffValBd 1 (l := 0) (by simp)) (evalIffValBd 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq powEqDet ▸ sub_mem (evalIffValBd 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show bVec 0 ∈ _ from powEqDet ▸ add_mem (evalIffValBd _ (by simp)) (Submodule.smul_mem _ _ (evalIffValBd _ (by simp))),
      show bVec 1 ∈ _ from two ▸ add_mem (evalIffValBd _ (by simp)) (Submodule.smul_mem _ _ (evalIffValBd _ (by simp)))⟩
namespace Base
variable {g:stabPow p j} (hg:Base g)
include hg
/-- 把smZMod6化为和 -/
theorem smZModId4:smZMod6 p j 0 = fun ω => evenFm (column g 0) ω+comapIffVal j (6:ZMod p)*evenFm (column g 1) ω := by
  rw [smZMod6, ← hg.powEqDet, evenFm, fmEqSym, mulEqMvP]
/-- 把smZMod6化为和 -/
theorem smMod5:smZMod6 p j 1 = fun ω => evenFm (column g 0) ω+comapIffVal j (2:ZMod p)*evenFm (column g 1) ω := by
  rw [smZMod6, ← hg.two, evenFm, fmEqSym, mulEqMvP]
/-- 将degNeEval值化为smZMod6 p j 0 -/
theorem lEqZero:degNeEval (matZMod13 p j 0) ![evenFm (column g 0), evenFm (column g 1)] = smZMod6 p j 0 := by
  rw [hg.smZModId4]; funext ω; simp [degNeEval, matZMod13]
/-- 将degNeEval值化为smZMod6 p j 1 -/
theorem single11:degNeEval (matZMod13 p j 1) ![evenFm (column g 0), evenFm (column g 1)] = smZMod6 p j 1 := by
  rw [hg.smMod5]; funext ω; simp [degNeEval, matZMod13]
/-- 用外延性验证DetBy -/
theorem rootConjecture:DetBy (pairV (evenFm (column g 0)) (evenFm (column g 1))) (smZMod9 p j 0 1) := fun a b e =>
  Prod.ext (smRk9 (g := 1) (hg.sp ▸ evalIffValBd g (by simp)) a b e) (smRk9 (g := 1) (hg.sp ▸ evalIffValBd g (by simp)) a b e)
/-- 按定义求oneMod9的值 -/
theorem zEqFinsupp4:oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) (6:ZMod p) = Finsupp.single 0 1 := by
  rw [← zEqFinsupp (j := j), ← hg.powEqDet, zMod4, zMod11, zModEqC]; rfl
/-- 按定义求oneMod9的值 -/
theorem zEqFinsupp2:oneMod9 p (reduceP (column g 0)) (reduceP (column g 1)) (2:ZMod p) = Finsupp.single 1 1 := by
  rw [← zEqFinsupp (j := j), ← hg.two, zMod4, zMod11, zModEqC]; rfl
end Base
section Shift
variable {Γ Δ Θ:Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
/-- 推出LocU (pairV b (pairV a c)) -/
theorem bijIffInverse {a:MSS → Γ} {b:MSS → Δ} {c:MSS → Θ} (h:LocU (pairV (pairV a b) c)):LocU (pairV b (pairV a c)) :=
  equivOfBijective h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)
/-- 把box的加法改为迭代 -/
theorem add36 [W.IsDense] [AddCommGroup Γ] {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0}
    (hle:Le x fun E => ϱ • entF W E) {L A:MSS → Γ} {Y:MSS → Δ} (h:LocU (pairV (pairV L Y) A)) {y:W.M.F}
    (hN:IsPolar y) (hy:StabFix Y y) :
    (APF.RMA.box (APF.RMA.box y (x fun ω => L ω+A ω)) (ϱ • entF W A)) = (APF.RMA.box (APF.RMA.box y (x L)) (ϱ • entF W A)) := by
  obtain ⟨-, u, i⟩ := indepIff.1 (bijIffInverse h)
  obtain ⟨affA, powMemMem, -⟩ := indepIff.1 u
  have specA:StabFix (pairV L A) (ϱ • entF W A) := ((smMatCl A).1.smul ϱ _ (smMat3 powMemMem.1)).mono (smInj2 L A)
  rw [← (dist3 i hN hy ((hx.evalEqU (indepIff.1 (addGt2 u)).1).mono
      (dependsGt (pairV L A) fun x => x.1+x.2)) specA).2,
    ← (dist3 i hN hy ((hx.evalEqU affA).mono (smInj L A)) specA).2, hle L A u]
end Shift
variable {D:DigMod W} {G:PPF W j}
/-- 要求MvPBall含fix及grA -/
structure MvPBall (O:LiftingModel D η l G) (c:ℝ≥0) (a a':ℝ → ℝ≥0) (u:W.M.F):Prop where
  fix:StabFix (smZMod9 p j 0 1) u
  finsuppSingle2:AtTopMat G 1 (finsuppSingle6 {0, 1} c) u
  grA:O.embed u = (APF.RMA.box (c • (APF.RMA.box (O.G' (bVec 0)) (O.G' (bVec 1)))) (APF.RMA.box (O.Z.F a (Finsupp.single 0 1)) (O.Z.F a' (Finsupp.single 1 1))))
  opTgt:IsAsymptotic (matMod2 W j) u (APF.RMA.box (liftFil D η l j c a (smZMod6 p j 0)) (liftFil D η l j c a' (smZMod6 p j 1)))
  shift: ∃ τ:MixRen, moveVar τ (smZMod6 p j 0) = (fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) ∧
    moveVar τ (smZMod6 p j 1) = (fun ω => smZMod6 p j 1 ω+smZMod6 p j 2 ω) ∧ moveVar τ (smZMod6 p j 2) = smZMod6 p j 2 ∧
    τ • (APF.RMA.box (c • entF W (smZMod6 p j 2)) u) = (APF.RMA.box (c • entF W (smZMod6 p j 2)) u)
/-- 化简验证LocU -/
theorem smZMod19:LocU (pairV (smZMod9 p j 0 1) (smZMod6 p j 2)) :=
  ((generalMod zero_ne_one).evalEqZero (generalMod2 2) (by simp [flatA, iffPr])).valE2
variable [W.IsDense] (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 把APF.RMA.box化为O.embed -/
theorem rk2 (g:stabPow p j) {a b:ℕ} (hab:a ≠ b):(APF.RMA.box (O.G' (column g a)) (O.G' (column g b))) = O.embed (colBoxSum G g {a, b}) := by
  rw [colBoxSum, span14 hab]
  exact (dist9 h hG O.T (xMem3 ((O.lift2 h hG).finsuppSingle2 h hG g a))
    (xMem3 ((O.lift2 h hG).finsuppSingle2 h hG g b))).2.1.symm
variable {O}
/-- 用valStrictBd3推出MvPBall -/
theorem evalEqMap {pr36 pr37:ℝ → ℝ≥0} (hb:PrIndicator p η l pr36 pr37) {S:Set ℝ} (hS:MeasurableSet S) {x:PPF W (j+1)}
    (hx:O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g:stabPow p j} (hg:Base g) :
    MvPBall O (eval8 p l) (S.indicator pr36) (S.indicator pr37) (fibZMod p (oneMod5 p)
      (lab x (fun E => l.toNNReal • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1))) (6:ZMod p)) := by
  have hE := smRk g zero_ne_one
  have ny := eqvSmulGt (O.lift2 h hG).ctrEqv l.toNNReal
  have fix: ∀ v:OnePoint (ZMod p), StabFix (pairV (evenFm (column g 0)) (evenFm (column g 1)))
      (lab x (fun E => l.toNNReal • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) v) := fun v =>
    (smMat18 hx.ctrEqv.eqv ny.eqv (zInfty hE v).1).mono (zInfty hE v).2.1
  refine ⟨((smMat36 _).fib _ _ _ fun v _ => fix v).mono hg.rootConjecture, finsuppSingle5 hg.sp ?_, ?_, ?_, ?_⟩
  · have := AtTopMat.rHBd h hG (oneMod5 p) (fun v _ => (hx.finsuppEqZMod h hG g v).1) (6:ZMod p)
    convert this using 1
    rw [finsuppEqFinsupp zero_ne_one, eval8, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.labEqCard h hG, hb.evalEqMap _ _ _ _ (liZMod g zero_ne_one) S hS, hg.zEqFinsupp4, hg.zEqFinsupp2,
      rk2 O h hG g zero_ne_one, leModEq h hG g 1 _ _ hg.sp, ← rk2 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.spanGeMat h hG hE (oneMod5 p) (card4 h).ge (zNotMem h)).1
    have n₂ := isUnitEqDom D (by linarith [h.seven_le]) hE (isUnitMod h)
      (exactsConst (η := η) (l := l) (j := j) (ϱ := eval8 p l) (hb.hp.indicatorA hS))
      (exactsConst (η := η) (l := l) (j := j) (ϱ := eval8 p l) (hb.hm.indicatorA hS))
    have e := (spanUniv (W := W) (finCasesGt2 hE) _ (isUnitMod h)).1
    rw [spanUniv4, spanUniv4, span6, span6, hg.lEqZero, hg.single11] at e
    rw [hb.indicator2 D h hS _ hE, spanUniv4, span6] at n₁
    rw [hg.lEqZero, hg.single11] at n₂
    simp only [matZMod13, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zEqOne2, zModEqC] at n₂
    rw [matMod2, e]
    exact valStrictBd3 n₁ (leTransEq3 n₂)
  · obtain ⟨-, powMemMem, iA⟩ := indepIff.1 (smZMod19 (p := p) (j := j))
    have i := iA.mono hg.rootConjecture fun _ _ e => e
    have u₃ := indepIff.2 ⟨hE, powMemMem, i⟩
    obtain ⟨eqv51, -, iX⟩ := indepIff.1 (u₃.comp (uniqueSymmApply (Equiv.prodAssoc _ _ _)) :
      LocU (pairV (evenFm (column g 0)) (pairV (evenFm (column g 1)) (smZMod6 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := locE5 eqv51 iX fun z => Equiv.addRight z.2
    have tX: ∀ ω, evenFm (column g 0) (τ.1.symm ω) = evenFm (column g 0) ω+smZMod6 p j 2 ω := congrFun t₁
    have algebraMapTrace: ∀ ω, evenFm (column g 1) (τ.1.symm ω) = evenFm (column g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA:moveVar τ (smZMod6 p j 2) = smZMod6 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tA, ?_⟩
    · rw [hg.smZModId4]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    · rw [hg.smMod5]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    rw [boxMidEqL, eval8, ← card24 powMemMem i.symm _ _ fun v _ => fix v]
    refine (smMatMem {τ}).fib _ _ _ (fun v hvAux _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvAux
    obtain ⟨affA, fL, -⟩ := zInfty hE (s:OnePoint (ZMod p))
    obtain ⟨hIndepIff_7, hIndepIff_10, -⟩ := indepIff.1 affA
    have hEvalEqBy:moveVar τ (oneMod (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p))) =
        fun ω => oneMod (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p)) ω+smZMod6 p j 2 ω := by
      funext ω; simp only [oneMod, Function.comp_apply, tX, algebraMapTrace]; ring
    rw [e, Function.Embedding.coeFn_mk, lab, isoWithEq, isoWithEq, hx.ctrEqv.eqv τ _ hIndepIff_7, ny.eqv τ _ hIndepIff_10, smul_comm, locE τ powMemMem.1,
      tA, hEvalEqBy, show moveVar τ (oneMod2 (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p))) = _ from funext algebraMapTrace,
      boxMidEqL (x _), boxMidEqL (x _)]
    exact add36 hx.ctrEqv.eqv hx.le (indepIff.2 ⟨affA, powMemMem, i.mono fL fun _ _ e => e⟩) (ny.isCentered _ hIndepIff_10)
      (ny.eqv.evalEqU hIndepIff_10)
end APF.ResGeo.LevelLift
end
end

/- P.M45839 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ} {D:DigMod W} {G:PPF W j}
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {u:ℕ → X} {x z:X} {c:ℝ}
/-- 化简得c≤cPair (grpOver u N) z -/
theorem cLeMat (h: ∀ i, c ≤ cPair (u i) z) (N:ℕ):c ≤ cPair (grpOver u N) z := by
  refine le_trans ?_ ((grpOverMem u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N+1)) _ _ fun i _ => h i
omit [CAT0 X] in
/-- 素幂滤过中有c≤cPair x z -/
theorem cLeMat2 (lim:Tendsto u atTop (𝓝 x)) (h: ∀ i, c ≤ cPair (u i) z):c ≤ cPair x z :=
  ge_of_tendsto' ((contGtMat.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone
/-- 由APF.RMA.box构造zModMod -/
def zModMod (O:LiftingModel D η l G) (a b:VecPow p j):O.T.N.F :=
  (APF.RMA.box (hiEndNNReal η l • (APF.RMA.box (O.G' a) (O.G' b))) (O.Z.F (windowTent η l) (reduceP a)))
/-- 由APF.RMA.box构造smZMod27 -/
def smZMod27 (D:DigMod W) (η l:ℝ) (j:ℕ):W.M.F :=
  (APF.RMA.box (liftFil D η l j (hiEndNNReal η l) (windowTent η l) (smZMod6 p j 0)) (liftFil D η l j (hiEndNNReal η l) 0 (smZMod6 p j 1)))
/-- 用cPair控制cPair u u' -/
theorem matBd8 (O:LiftingModel D η l G) (u u':W.M.F):cPair u u' ≤ cPair (O.embed u) (O.embed u') :=
  (L2F.mat18 _ _ _ u u').1
/-- 推出radius (O.embed u)=radius u -/
theorem matIdEq2 (O:LiftingModel D η l G) (u:W.M.F):radius (O.embed u) = radius u := (L2F.mat18 _ _ _ u u).2
variable [W.IsDense] (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 推出CtrEqv (G.up (j+1)) -/
theorem leMod:CtrEqv (G.up (j+1)) := (hG.matGtBase h j.le_succ).1
/-- 把APF.RMA.box化为O.embed -/
theorem smMod2 {a b:ℕ} (hab:a ≠ b) :
    (APF.RMA.box (O.G' (bVec a)) (O.G' (bVec b))) = O.embed (APF.RMA.box (G.up (j+1) (smZMod6 p j a)) (G.up (j+1) (smZMod6 p j b))) :=
  (rk2 O h hG 1 hab).trans (by rw [colBoxSum, span14 hab]; rfl)
/-- 验证素幂滤过的O.Z.SuccCond -/
theorem succ3 {a b:VecPow p j} (ha:reduceP a ≠ 0) (hb:reduceP b ≠ 0):O.Z.SuccCond (APF.RMA.box (O.G' a) (O.G' b)) :=
  O.Z.succH.cone.box _ (O.succ2 h hG ha) _ (O.succ2 h hG hb)
/-- 把幂化为积 -/
theorem powEqMul5 {L:MSS → ZMod (p^(j+1))} (hL:LocU L):radius (G.up (j+1) L)^2 = j*winMass η :=
  hG.powEqRk h (hL.comp (polyMod j.le_succ))
/-- 素幂滤过中cPair为零 -/
theorem matEqZero17 {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L')) :
    cPair (G.up (j+1) L) (G.up (j+1) L') = 0 :=
  let ⟨u, u', i⟩ := indepIff.1 hL
  matEqZero3 i ((leMod h hG).isCentered L u) ((leMod h hG).eqv.evalEqU u) ((leMod h hG).eqv.evalEqU u')
/-- 环化简，把幂化为积 -/
theorem powEqMul11:radius (APF.RMA.box (O.G' (bVec 0)) (O.G' (bVec 1)))^2 = 2*(j*winMass η) := by
  rw [smMod2 O h hG zero_ne_one, matIdEq2, powEqMat, powEqMul5 h hG (generalMod2 0).valE2, powEqMul5 h hG (generalMod2 1).valE2,
    matEqZero17 h hG (generalMod zero_ne_one).valE2]
  ring
/-- 以积分表示半径平方 -/
theorem powEqMes2:radius (zModMod O (bVec 0) (bVec 1))^2 =
    hiEndNNReal η l^2*(2*(j*winMass η)) + ∫ μ, (windowTent η l μ*windowTent η l μ:ℝ) ∂logMes p := by
  rw [zModMod, powEqMat, val3, mul_pow, powEqMul11 O h hG, ← matEqPow (O.Z.F _ _),
    O.Z.matEqInt (unfoldProp η l) (unfoldProp η l) (zNeZero2 0), O.castGtNeSec h hG, mat4,
    ((succ3 O h hG (zNeZero2 0) (zNeZero2 1)).coneMemNe (unfoldProp η l)).1 _ (zNeZero2 0)]
  ring
omit hG in
/-- 以积分表示半径平方 -/
theorem smEqMes:radius (smZMod27 D η l j)^2 =
    hiEndNNReal η l^2*(2*(j*winMass η)) + ∫ μ, (windowTent η l μ*windowTent η l μ:ℝ) ∂logMes p := by
  have zero:IsBddWt p 0 := IsBddWt.const 0
  rw [← matEqPow, smZMod27, liftFil, liftFil, (addEqMat D (exactsConst (unfoldProp η l)) (exactsConst zero)
    (exactsConst (unfoldProp η l)) (exactsConst zero) (generalMod zero_ne_one).valE2).2, ← liftFil, ← liftFil,
    matEqMes h (unfoldProp η l) (unfoldProp η l) (generalMod2 0).valE2, matEqMes h zero zero (generalMod2 1).valE2]
  simp
  ring
omit h hG in
/-- 改写验证AtTopMat -/
theorem finsuppSingle9 (g:stabPow p j) (a:ℕ):AtTopMat G g (Finsupp.single a (-1)) ((matMod evenEmb g a).exAlgClos W) := by
  have := monoPar (G := G) g (Finsupp.single a (-((1:ℝ≥0):ℝ)))
  rwa [finsupp8, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
/-- 核对sgZMod7对smSMon的影响 -/
theorem finsuppSingleEq (i:ℕ):smSMon (sgZMod7 p j i) {0, 1} = smSMon 1 {0, 1} :=
  coePairEq ((rkEqSF i).2.2 0 (by omega) (by omega)) ((rkEqSF i).2.2 1 (by omega) (by omega))
/-- 改写验证AtTopMat -/
theorem finsuppSingle10 (i:ℕ):AtTopMat G (sgZMod7 p j i) (Finsupp.single 0 (-1)+Finsupp.single 1 (-1))
    (smZMod24 W j (2*i+2) (2*i+3)) := by
  rw [← sgZEqMod, matTopEq _ zero_ne_one]
  exact (finsuppSingle9 (G := G) _ 0).box h hG (finsuppSingle9 (G := G) _ 1)
variable {O} {pr36 pr37:ℝ → ℝ≥0} {S:Set ℝ} {u:W.M.F}
/-- 化简传递AtTopMat条件 -/
theorem finsuppSingleEval (hu:AtTopMat G 1 (finsuppSingle6 {0, 1} (eval8 p l)) u) (i:ℕ) :
    AtTopMat G 1 (finsuppSingle6 {0, 1} (hiEndNNReal η l)) (smMat j (eval4 η l) u i) := by
  refine finsuppSingle5 (finsuppSingleEq i) ?_
  have e:finsuppSingle6 {0, 1} (hiEndNNReal η l) = finsuppSingle6 {0, 1} (eval8 p l) +
      (eval4 η l:ℝ) • (Finsupp.single 0 (-1)+Finsupp.single 1 (-1)) := by
    rw [finsuppEqFinsupp zero_ne_one, finsuppEqFinsupp zero_ne_one, vojtaEqAr h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (finsuppSingle5 (finsuppSingleEq i).symm hu).box h hG ((finsuppSingle10 h hG i).smul (eval4 η l))
/-- 用cPair控制幂 -/
theorem finLeInfPlace (hb:PrIndicator p η l pr36 pr37) (hS:MeasurableSet S) (hA:window η l ⊆ S)
    (hu:MvPBall O (eval8 p l) (S.indicator pr36) (S.indicator pr37) u) (i:ℕ) :
    radius (zModMod O (bVec 0) (bVec 1))^2 ≤ cPair (O.embed (smMat j (eval4 η l) u i)) (zModMod O (bVec 0) (bVec 1)) := by
  have hψ := unfoldProp (p := p) η l
  have g₀ := generalMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 g₀.valE2
  have comapBd := succ3 O h hG (zNeZero2 0) (zNeZero2 1)
  set V := (APF.RMA.box (O.G' (bVec 0)) (O.G' (bVec 1))) with hV
  set ψ := O.Z.F (windowTent η l) (reduceP (bVec 0:VecPow p j)) with hEvalEqZero_2
  set n := smZMod24 W j (2*i+2) (2*i+3) with hn
  have n₁: -(2*(j*winMass η)) ≤ cPair (O.embed n) V := by
    rw [hV, smMod2 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (matBd8 O _ _)
    have f₀ := (leMod h hG).eqv.evalEqU u₀
    have f₁ := (leMod h hG).eqv.evalEqU u₁
    have par:_+_ = _ := top4 (W := W) (sr29 (sgMod i) (smMat18 (leMod h hG).eqv (leMod h hG).eqv g₀.valE2))
    rw [sgZEqMod, (sgMod i).top, matE, matE74 g₀.valE2 (f₀.mono (smInj _ _)) (f₁.mono (smInj2 _ _)),
      (entropyindep ind).1, mat27 ind (matH u₀.1) (smMat3 u₀.1) (smMat3 u₁.1) f₁, boxMidEqL,
      mat27 ind.symm (matH u₁.1) (smMat3 u₁.1) (smMat3 u₀.1) f₀, (hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matE]
    linarith
  have n₂: -∫ μ, (windowTent η l μ:ℝ) ∂logMes p ≤ cPair (O.embed n) ψ := by
    have m₀ := (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 0 0).2
    have m₁ := (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 1 0).2
    rw [(rkEqSF i).2.2 0 (by omega) (by omega), O.castGtNeSec h hG] at m₀ m₁
    rw [hn, ← sgZEqMod, matTopEq _ zero_ne_one, LiftingModel.embed,
      (dist9 h hG O.T (xMem3 (finsuppSingle9 (G := G) _ 0)) (xMem3 (finsuppSingle9 (G := G) _ 1))).2.1, matE]
    refine le_trans (le_of_eq ?_) (matBd _ _ _)
    rw [matE, matE ψ, m₀, m₁]
    simp
  have c₁:eval8 p l*(2*(j*winMass η)) ≤ cPair V (O.embed u) := by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    rw [matE2, matEqPow, powEqMul11 O h hG, (comapBd.coneMemNe (hb.hp.indicatorA hS)).1 _ (by simp),
      (comapBd.coneMemNe (hb.hm.indicatorA hS)).1 _ (by simp)]
    simp
  have c₂: ∫ μ, (windowTent η l μ*windowTent η l μ:ℝ) ∂logMes p+eval4 η l * ∫ μ, (windowTent η l μ:ℝ) ∂logMes p ≤ cPair ψ (O.embed u) := by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    have hd:(Finsupp.single 0 1:FpSpace p) ≠ 0 := by simp
    have hθ:IsBddWt p fun _ => eval4 η l := IsBddWt.const _
    have add := matBd (O.Z.F (windowTent η l) (Finsupp.single 0 1)) (O.Z.F (windowTent η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => eval4 η l) (Finsupp.single 0 1))
    rw [← O.Z.add13 hψ hθ hd, O.Z.matEqInt hψ hψ hd, O.Z.matEqInt hψ hθ hd, O.Z.matEqInt hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [matE2, matE, hEvalEqZero_2, (comapBd.coneMemNe hψ).1 _ (zNeZero2 0), zEqFinsupp,
      O.Z.matEqInt hψ (hb.hp.indicatorA hS) hd, O.Z.matEqZero7 hψ (hb.hm.indicatorA hS) (liZMod2 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.castGtNeSec h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1:ℝ) p ∈ ae O.Z.m from O.Z.icoEqZero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicatorEqAdd h hA hμ]
  rw [smMat, LiftingModel.embed, (dist9 h hG O.T (xMem3 (finsuppSingle5 (finsuppSingleEq i).symm hu.finsuppSingle2))
    (xMem3 ((finsuppSingle10 h hG i).smul (eval4 η l)))).2.1, O.T.huMatEq, powEqMes2 O h hG, matE]
  refine le_trans ?_ (matBd _ _ _)
  have b₁ := matBd (O.embed u) (hiEndNNReal η l • V) ψ
  have b₂ := matBd (O.embed n) (hiEndNNReal η l • V) ψ
  rw [matE2] at b₁ b₂
  rw [matE2, zModMod, ← hV, ← hEvalEqZero_2, matE _ (O.embed u), matE _ (O.embed n)]
  rw [matE] at c₁ c₂
  rw [vojtaEqAr h, NNReal.coe_add] at c₁
  have r := (hiEndNNReal η l).coe_nonneg
  have t := (eval4 η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]
/-- 要求sf3含grA及on -/
structure sf3 (O:LiftingModel D η l G) (u Φ:W.M.F):Prop where
  isUnitComap:Φ ∈ prodMapA G 1 {0, 1} (hiEndNNReal η l)
  grA:O.embed Φ = zModMod O (bVec 0) (bVec 1)
  on:RenamingDisjoint (flatA p j 0 1) Φ
  opTgt:IsAsymptotic (matMod2 W j) Φ (smZMod27 D η l j)
  cut:StabFix (smZMod9 p j 0 1) Φ → evRange W (eval4 η l) u = Φ
/-- 线性组合得∃Φ,sf3 O u Φ -/
theorem exLimSig (hb:PrIndicator p η l pr36 pr37) (hS:MeasurableSet S) (hA:window η l ⊆ S)
    (hu:MvPBall O (eval8 p l) (S.indicator pr36) (S.indicator pr37) u): ∃ Φ, sf3 O u Φ := by
  have hp:3 ≤ p := by linarith [h.seven_le]
  have coneMemNe := fun {a} (ha:IsBddWt p a) => exactsConst (η := η) (l := l) (j := j) (ϱ := eval8 p l) ha
  obtain ⟨C, up⟩ := logLeRk3 D hp (coneMemNe (hb.hp.indicatorA hS)) (coneMemNe (hb.hm.indicatorA hS)) (eval4 η l) hu.fix hu.opTgt
    (ξ := smZMod27 D η l j) (by
      rw [smZMod27, liftFil, liftFil]
      congr 1
      · exact spanRangeEq D (exactsConst (unfoldProp η l))
          (fun i => (coneMemNe (hb.hp.indicatorA hS) i).midFldGt measurable_const)
          (fun i hi μ hμ => (hb.aId h hA hi hμ).1.symm) (generalMod2 0).valE2
      · exact spanRangeEq D (exactsConst (IsBddWt.const 0))
          (fun i => (coneMemNe (hb.hm.indicatorA hS) i).midFldGt measurable_const)
          (fun i hi μ hμ => (hb.aId h hA hi hμ).2.symm) (generalMod2 1).valE2)
  set finIdx := zModMod O (bVec 0) (bVec 1)
  set β:ℕ → ℕ → W.M.F := fun m N => grpOver (fun i => smMat j (eval4 η l) u (m+i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have finsuppSingle2: ∀ m N, AtTopMat G 1 (finsuppSingle6 {0, 1} (hiEndNNReal η l)) (β m N) := fun m N =>
    AtTopMat.mvPNeIsHom h hG (fun i => finsuppSingleEval h hG hu.finsuppSingle2 (m+i)) N
  have low: ∀ m N, radius finIdx^2 ≤ cPair (O.embed (β m N)) finIdx := fun m N => by
    rw [hβ, LiftingModel.embed, grpOver4 h hG O.T fun i => xMem3 (finsuppSingleEval h hG hu.finsuppSingle2 (m+i))]
    exact cLeMat (fun i => finLeInfPlace h hG hb hS hA hu (m+i)) N
  have evalMemMul: ∀ m N, dist (O.embed (β m N)) finIdx^2+r m N^2 ≤ C/(N+1) := fun m N => by
    have := r₁ m N
    rw [smEqMes h, ← powEqMes2 O h hG] at this
    rw [intIoi, matIdEq2]
    linarith [low m N]
  have ε:Tendsto (fun N:ℕ => √(C/(N+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hTendstoEqTendstoIffDistTendstoZero: ∀ m, Tendsto (fun N => O.embed (β m N)) atTop (𝓝 finIdx) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul m N])) ε)
  have iso: ∀ {x y}, x ∈ sub15 G 1 → y ∈ sub15 G 1 → dist (O.embed x) (O.embed y) = dist x y := fun hx hy =>
    (dist9 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩: ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hTendstoEqTendstoIffDistTendstoZero 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (xMem3 (finsuppSingle2 0 _))] using this
  have isUnitComap:Φ ∈ prodMapA G 1 {0, 1} (hiEndNNReal η l) := mem_closure_of_tendsto lim (Eventually.of_forall (finsuppSingle2 0))
  have grA:O.embed Φ = finIdx := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hTendstoEqTendstoIffDistTendstoZero 0)
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim': ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← grA, iso (xMem3 (finsuppSingle2 m _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 (hTendstoEqTendstoIffDistTendstoZero m))
  have on:RenamingDisjoint (flatA p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := atTopE (p := p) (j := j) I
    refine (cl2 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (grpOverMem _ N).2.2.2 _ ((cl2 {γ}).1.projSmul (cl2 {γ}).2) fun i _ _ e => ?_
    exact e ▸ boxZeroNeOne hu.fix _ (m+i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, isUnitComap, grA, on, le_antisymm ?_ (distMesNonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂:Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr: ∀ i, evRange W (eval4 η l) u = stabProj (smZMod9 p j 0 1) (smMat j (eval4 η l) u i) := fun i => by
      rw [iocE (sgMod i) hu.fix, sgZEqMod, smMat]
    have cone := smMatCl (X := W.M.F) (smZMod9 p j 0 1)
    have h₁:radius (evRange W (eval4 η l) u)^2 ≤ cPair Φ (evRange W (eval4 η l) u) :=
      cLeMat2 lim fun N => cLeMat (fun i => by rw [pr (0+i)]; exact (projE cone.1 cone.2 _).2.1.ge) N
    have h₂ := (projE cone.1 cone.2 (smMat j (eval4 η l) u 0)).2.2.2.2 Φ fix
    have h₃ := finLeInfPlace h hG hb hS hA hu 0
    rw [← stabProj, ← pr 0] at h₂
    rw [show zModMod O (bVec 0) (bVec 1) = O.embed Φ from grA.symm, matIdEq2,
      (dist9 h hG O.T (xMem3 (finsuppSingleEval h hG hu.finsuppSingle2 0)) (prodMapA.uMem isUnitComap)).2.2] at h₃
    have h₄ := intIoi Φ (evRange W (eval4 η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
end APF.ResGeo.LevelLift
end
end

/- P.M35046 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
variable {p:ℕ} [Fact p.Prime]
section WtModel
/-- 由同余性证ZMod线性无关 -/
theorem liZMod7 {d d':FpSpace p} {φ:FpDual p} (hd:d ≠ 0) (h:φ d = 0) (h':φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht:t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
/-- 化简得NZFS p (Finsupp.lapply a) -/
theorem finsuppLapply2 (a:ℕ):NZFS p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩
variable {M:FMS.{0} (PFC p)} (B:WtModel p M) {γ γ' δ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
  {d d':FpSpace p} {φ φ':FpDual p} (hφ:NZFS p φ) (hφ':NZFS p φ')
include hγ hγ' hφ hφ'
/-- 把box嵌套改为右结合 -/
theorem zMod8 (h₁:φ d ≠ 0) (h₂:φ' d' ≠ 0) (h₃:φ' d = 0) {k k':M.F} (hk:B.SuccCond k)
    (hk':B.SuccCond k') :
    (APF.RMA.box (APF.RMA.box k (B.F γ d)) (APF.RMA.box k' (B.F γ' d'))) = (APF.RMA.box (APF.RMA.box k k') (APF.RMA.box (B.F γ d) (B.F γ' d'))) := by
  have hd:d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.topA hγ hφ h₁
  have o₂ := B.topA hγ' hφ' h₂
  have p₁: ∀ k, B.SuccCond k → RMA.BindD (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.sEqStep k).1 ((hk.coneMemNe hγ).2.2 d φ hφ h₁)
  have p₂: ∀ k, B.SuccCond k → RMA.BindD (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.sEqStep k).1 ((hk.coneMemNe hγ').2.2 d' φ' hφ' h₂)
  have p₃:RMA.BindD (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [RMA.BindD, B.matEqZero7 hγ hγ' (liZMod7 hd h₃ h₂), B.matEqZero13 hγ hγ' hφ' hd h₃, add_zero]
  rw [← RMA.BindD.elimA o₂ (RMA.BindD.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), boxMidEqL _ k',
    ← RMA.BindD.elimA o₁ (p₁ k' hk') (p₁ k hk), boxMidEqL k' k,
    RMA.BindD.elimA o₂ (p₂ _ (B.succH.cone.box _ hk _ hk')) p₃]
/-- 用cPair控制积分 -/
theorem intLeMat (hδ:IsBddWt p δ) (le:δ ≤ γ) (le':δ ≤ γ') (h₁:φ d = 1) (h₂:φ d' = 0) (h₃:φ' d = 0)
    (h₄:φ' d' = 1): ∫ μ, (δ μ*δ μ:ℝ) ∂B.m ≤ cPair (B.F δ d) (APF.RMA.box (B.F γ d') (B.F γ' (d+d'))) := by
  have hd:d ≠ 0 := fun e => by simp [e] at h₁
  have hd':d' ≠ 0 := fun e => by simp [e] at h₄
  have hs:d+d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := liZMod7 hd h₃ (h₄.trans_ne one_ne_zero)
  have carrier22 := liZMod7 (d' := d+d') hd h₃ (by simp [h₃, h₄])
  have hψ:NZFS p (φ'-φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatE ![d', d+d'] ![φ'-φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have hCone := hγ.midFldGt hδ.1
  have hCone_16 := hγ'.midFldGt hδ.1
  have split:(APF.RMA.box (B.F γ d') (B.F γ' (d+d'))) =
      (APF.RMA.box (APF.RMA.box (B.F δ d) (B.F δ d')) (APF.RMA.box (B.F (γ-δ) d') (B.F (γ'-δ) (d+d')))) := by
    rw [← B.add9 hδ li, boxMidEqL _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.add13 hδ hCone hd', B.add13 hδ hCone_16 hs]
    exact elimBoxEq2 flat (mem _ 0 hδ).1 (mem _ 0 hCone).1 (mem _ 1 hδ).1 (mem _ 1 hCone_16).1
  have i₁ := matBd (B.F δ d) (APF.RMA.box (B.F δ d) (B.F δ d')) (APF.RMA.box (B.F (γ-δ) d') (B.F (γ'-δ) (d+d')))
  have i₂ := matBd (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := matBd (B.F δ d) (B.F (γ-δ) d') (B.F (γ'-δ) (d+d'))
  rw [B.matEqInt hδ hδ hd, B.matEqZero7 hδ hδ li] at i₂
  rw [B.matEqZero7 hδ hCone li, B.matEqZero7 hδ hCone_16 carrier22] at i₃
  rw [split]
  linarith
end WtModel
variable {W:ResGG p} {j:ℕ}
/-- 改写求reduceP的值 -/
theorem zEqFinsupp (m:ℕ):reduceP (bVec m:VecPow p j) = Finsupp.single m 1 := by
  rw [reduceP, Finsupp.mapRange_single, zEqOne6]
/-- 证明reduceP保持加法 -/
theorem zMod4 (a b:VecPow p j):reduceP (a+b) = reduceP a+reduceP b := Finsupp.mapRange_add zMod5 a b
/-- 化简证reduceP非零 -/
theorem zNeZero2 (m:ℕ):reduceP (bVec m:VecPow p j) ≠ 0 := by simp [zEqFinsupp]
/-- 验证素幂滤过的SmIndep -/
theorem smModGt5:SmIndep fun m => evenFm (bVec m:VecPow p j) := fun _ _ _ i => smModGt 1 i
/-- 逐点证使column g m与bVec m相等 -/
theorem rk13 {m:ℕ} (hm:m ≠ 0): ∃ g:stabPow p j, column g 0 = bVec 0+bVec m ∧ column g m = bVec m := by
  obtain ⟨g, hg⟩ := derE (p := p) (n := j) ![bVec m, bVec 0+bVec m] (by
    convert liZMod7 (p := p) (d := Finsupp.single m (1:ZMod p))
      (d' := Finsupp.single 0 (1:ZMod p)+Finsupp.single m (1:ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [zMod4, zEqFinsupp]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
/-- 分类，把AddIsFm化为APF.RMA.box -/
theorem finsuppEqMod (g:stabPow p j) {a b:ℕ} (hab:a ≠ b) {s t:ℝ≥0} (hs:s ≠ 0) (ht:t ≠ 0) :
    AddIsFm W evenEmb g (Finsupp.single a (s:ℝ)+Finsupp.single b (t:ℝ)) =
      (APF.RMA.box (s • entF W (evenFm (column g a))) (t • entF W (evenFm (column g b)))) := by
  have level: ∀ (n n':W.M.F) (c:ℝ≥0), subMemL n n' c = c • n := fun n n' c => by
    simp [subMemL, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp:(Finsupp.single a (s:ℝ)+Finsupp.single b (t:ℝ)).support = {a, b} := by
    ext i
    by_cases h:i = a <;> by_cases h':i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [AddIsFm, supp, span14 hab, (smRk2 g a).top, (smRk2 g b).top]
  simp [hab, hab.symm, level]
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j} {O:LiftingModel D η l G} (h:WinOK p η l)
  (hG:IsGoodRule D η l j G) {c ϱ:ℝ≥0} {β:ℝ → ℝ≥0} {x:PPF W (j+1)} (hx:O.Lift ϱ β x) {m:ℕ} (hm:m ≠ 0)
omit [W.IsDense] in
/-- 改写验证Eqv -/
theorem zModGt34 (c:ℝ≥0):Eqv fun E:MSS → ZMod (p^(j+1)) => c • entF W E := fun g E hE => by
  rw [smul_comm, locE g hE.1]
include h hG
/-- 改写验证AtTopMat -/
theorem finsuppGeMod2 (g:stabPow p j) (i:ℕ) (c:ℝ≥0):AtTopMat G g (Finsupp.single i c) (c • entF W (evenFm (column g i))) :=
  finsuppSingle4 h hG g i (zModGt34 c) (sm68.smul c) fun L hL => by
    rw [mat4, (hG.matGtBase h j.le_succ).2.2.2.2.1 L hL]
include hx hm
/-- 用exAddLeAddGt推出AtTopMat -/
theorem finsuppSingle13 (hc:c ≠ 0) (le:c ≤ ϱ) :
    AtTopMat G 1 (Finsupp.single m (ϱ:ℝ)+Finsupp.single 0 (c:ℝ)) (smEqv c x (evenFm (bVec 0)) (evenFm (bVec m))) := by
  obtain ⟨g, g₀, g₁⟩ := rk13 (p := p) (j := j) hm
  have hLamBd3:ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := AtTopMat.box h hG (hx.finsuppSingle2 h hG g m) (finsuppGeMod2 h hG g 0 c)
  rw [g₀, g₁, evenFm, evenFm, fmEqSym] at this
  refine AtTopMat.congr this ?_
  rw [finsuppEqMod g hm hLamBd3 hc, finsuppEqMod 1 hm hLamBd3 hc, g₀, g₁, evenFm, evenFm, fmEqSym, boxMidEqL, boxMidEqL (ϱ • _)]
  exact Le.exAddLeAddGt (zModGt34 c) (sm68.smul c) le _ _ (smModGt5.evalEqZero hm.symm)
/-- 把O.embed化为APF.RMA.box -/
theorem smEqFinsupp (le:c ≤ ϱ):O.embed (smEqv c x (evenFm (bVec 0)) (evenFm (bVec m))) =
    (APF.RMA.box (APF.RMA.box (APF.RMA.box (ϱ • O.G' (bVec m)) (c • O.G' (bVec 0))) (APF.RMA.box (O.Z.F β (Finsupp.single m 1)) (O.Z.F (fun _ => c) (Finsupp.single 0 1+Finsupp.single m 1)))) (O.embed (c • offDigits D η l j (evenFm (bVec 0+bVec m))))) := by
  obtain ⟨g, g₀, g₁⟩ := rk13 (p := p) (j := j) hm
  have pair := smModGt5 (p := p) (j := j).evalEqZero hm.symm
  have relEqOfReal_3:LocU (ResGeo.pairV (evenFm (bVec m:VecPow p j)) (evenFm (bVec 0+bVec m:VecPow p j))) := by
    rw [evenFm, evenFm, fmEqSym]
    exact addGt12 pair
  have hS := submHASubm relEqOfReal_3
  have grpOver:reduceP (bVec 0+bVec m:VecPow p j) = Finsupp.single 0 1+Finsupp.single m 1 := by
    rw [zMod4, zEqFinsupp, zEqFinsupp]
  have hZModNeGrpOver:reduceP (bVec 0+bVec m:VecPow p j) ≠ 0 := fun e => by simpa [grpOver, hm.symm] using DFunLike.congr_fun e 0
  have natEqQ := (O.lift5 h hG).smul c
  have hPowLeG := fun c => (O.lift2 h hG).smul c
  simp only [mul_one] at natEqQ hPowLeG
  have split:smEqv c x (evenFm (bVec 0)) (evenFm (bVec m)) = (APF.RMA.box (APF.RMA.box (x (evenFm (bVec m))) (c • lowExt G (evenFm (bVec 0+bVec m)))) (c • offDigits D η l j (evenFm (bVec 0+bVec m)))) := by
    rw [← (dist3 (indep6 relEqOfReal_3) (hx.ctrEqv.isCentered _ (smSmHA relEqOfReal_3)) (hx.ctrEqv.eqv.evalEqU (smSmHA relEqOfReal_3))
      (natEqQ.ctrEqv.eqv.evalEqU hS) ((smMatCl _).1.smul c _ ((IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).eqv.evalEqU hS))).2, ← boxE, hG.indIndepEq h hS,
      evenFm, evenFm, evenFm, fmEqSym]
    rfl
  have u₁ := hx.finsuppSingle2 h hG g m
  have lamSm := natEqQ.finsuppSingle2 h hG g 0
  have u₃ := finsuppGeMod2 h hG g 0 c
  have v₁ := (hPowLeG ϱ).finsuppSingle2 h hG g m
  have v₂ := (hPowLeG c).finsuppSingle2 h hG g 0
  have w₁ := (hPowLeG ϱ).finsuppSingle2 h hG 1 m
  have w₂ := (hPowLeG c).finsuppSingle2 h hG 1 0
  have C0 := (smEqMat h hG g 0).2
  rw [g₀] at lamSm u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add: ∀ᶠ d in atTop, cPair (coordSum G d) (APF.RMA.box (APF.RMA.box (x (evenFm (bVec m))) (c • lowExt G (evenFm (bVec 0+bVec m)))) (c • offDigits D η l j (evenFm (bVec 0+bVec m)))) = cPair (coordSum G d) (APF.RMA.box (x (evenFm (bVec m))) (c • lowExt G (evenFm (bVec 0+bVec m)))) +
        cPair (coordSum G d) (c • offDigits D η l j (evenFm (bVec 0+bVec m))) := by
    filter_upwards [AtTopMat.box h hG u₁ lamSm, AtTopMat.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [oneEqRenaming h hG] at e₃
    rw [← split, e₁.2, matE2, e₃, mul_zero, add_zero, ← e₂.2, evenFm, evenFm, evenFm, fmEqSym]
    rfl
  have hSmSF8:(APF.RMA.box (ϱ • O.G' (bVec m)) (c • O.G' (bVec 0+bVec m))) = (APF.RMA.box (ϱ • O.G' (bVec m)) (c • O.G' (bVec 0))) := by
    have e := (hPowLeG c).mono h hG (hPowLeG ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← fmEqSym, boxMidEqL, boxMidEqL (c • _)] at e
    simp only [← O.T.huMatEq]
    rw [← (dist9 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (dist9 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have comapBd: ∀ (c:ℝ≥0) (a:VecPow p j), reduceP a ≠ 0 → O.Z.SuccCond (c • O.G' a) := fun c a ha =>
    O.Z.succH.cone.smul c _ (O.succ2 h hG ha)
  have const:c • (1:ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, LiftingModel.embed, (O.T.dist27 add).2, (dist9 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, lamSm⟩)).2.1,
    ← LiftingModel.embed, ← LiftingModel.embed, hx.smEqMod h hG (zNeZero2 m), natEqQ.smEqMod h hG hZModNeGrpOver, grpOver, zEqFinsupp, const,
    zMod8 O.Z hx.isBddWt (IsBddWt.const c) (finsuppLapply2 m) (finsuppLapply2 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (comapBd _ _ (zNeZero2 m)) (comapBd _ _ hZModNeGrpOver), hSmSF8]
omit hx hm in
/-- 把幂化为积 -/
theorem powEqMul14 (m:ℕ):radius (O.G' (bVec m))^2 = j*winMass η := by
  rw [LiftingModel.G', LiftingModel.embed, FMS.LaxHom.mapF, (L2F.mat18 _ _ _ _ 0).2]
  exact hG.powEqRk h ((smZMod15 (zNeZero2 m)).comp (polyMod j.le_succ))
/-- 用cPair控制积分 -/
theorem finLeInfPlace (le:c ≤ ϱ):c*c*(j*winMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ*((fun _ => c) ⊓ β) μ:ℝ) ∂O.Z.m ≤
    cPair (O.embed (smEqv c x (evenFm (bVec 0)) (evenFm (bVec m))))
      (APF.RMA.box (c • O.G' (bVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1))) := by
  have hδ:IsBddWt p ((fun _ => c) ⊓ β) := (IsBddWt.const c).min hx.isBddWt.1
  have pair := smModGt5 (p := p) (j := j).evalEqZero hm.symm
  have relEqOfReal_3:LocU (ResGeo.pairV (evenFm (bVec 0:VecPow p j)) (evenFm (bVec 0+bVec m:VecPow p j))) := by
    rw [evenFm, evenFm, fmEqSym]
    exact addGt2 pair
  have real41 := (O.lift2 h hG).ctrEqv
  have isCartanEqC:StabFix (evenFm (bVec 0+bVec m:VecPow p j)) (c • offDigits D η l j (evenFm (bVec 0+bVec m))) :=
    (smMatCl _).1.smul c _ ((IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).eqv.evalEqU (submHASubm relEqOfReal_3))
  have k₀ := O.succ2 h hG (zNeZero2 0)
  have k₁ := O.succ2 h hG (zNeZero2 m)
  have cone := O.Z.succH.cone
  have ne: ∀ m, (Finsupp.single m 1:FpSpace p) ≠ 0 := fun m => by simp
  have ne':(Finsupp.single 0 1+Finsupp.single m 1:FpSpace p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁:0 ≤ cPair (O.G' (bVec 0)) (O.G' (bVec m)) :=
    (matEqZero3 (indep6 pair) (real41.isCentered _ (smSmHA pair)) (real41.eqv.evalEqU (smSmHA pair))
      (real41.eqv.evalEqU (submHASubm pair))).ge.trans (L2F.mat18 _ _ _ _ _).1
  have a₂:0 ≤ cPair (O.G' (bVec 0)) (O.embed (c • offDigits D η l j (evenFm (bVec 0+bVec m)))) :=
    (matEqZero3 (indep6 relEqOfReal_3) (real41.isCentered _ (smSmHA relEqOfReal_3)) (real41.eqv.evalEqU (smSmHA relEqOfReal_3)) isCartanEqC).ge.trans
      (L2F.mat18 _ _ _ _ _).1
  have a₃ := matBd (O.G' (bVec 0)) (ϱ • O.G' (bVec m)) (c • O.G' (bVec 0))
  have a₄ := matBd (O.G' (bVec 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1+Finsupp.single m 1))
  rw [matE2, matE2, matEqPow, powEqMul14 h hG] at a₃
  rw [(k₀.coneMemNe hx.isBddWt).1 _ (ne m), (k₀.coneMemNe (IsBddWt.const c)).1 _ ne'] at a₄
  have b₁ := (WtModel.SuccCond.coneMemNe (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := intLeMat O.Z hx.isBddWt (IsBddWt.const c) (finsuppLapply2 0) (finsuppLapply2 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.aId h hG hδ (isCartanEqC.mono (Z' := smSz (coordIndices _ evenEmb _)) fun _ _ e =>
    dependsIm evenEmb (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three: ∀ z k b w:O.T.N.F, cPair z k+cPair z b+cPair z w ≤ cPair z (APF.RMA.box (APF.RMA.box k b) w) := fun z k b w =>
    (add_le_add (matBd z k b) le_rfl).trans (matBd z _ w)
  rw [smEqFinsupp h hG hx hm le]
  refine le_trans ?_ (matBd _ _ _)
  rw [matE2, matE _ (O.G' _), matE _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [matE] at b₁
    linarith
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M46008 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ} {D:DigMod W} {G:PPF W j}
section WtModel
variable {M:FMS.{0} (PFC p)} {B:WtModel p M} {γ:ℝ → ℝ≥0} {y y':M.F} {d d':FpSpace p}
/-- 化简得NZFS p (Finsupp.lapply i) -/
theorem finsuppLapply2 (i:ℕ):NZFS p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
/-- 验证素幂滤过的RMA.BindD -/
theorem finsuppLapply4 (hγ:IsBddWt p γ) (hy:B.SuccCond y) {i:ℕ} (hd:d i ≠ 0) :
    RMA.BindD (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  evalIffSmul2 (B.topA hγ (finsuppLapply2 i) hd) ((hy.coneMemNe hγ).2.2 d _ (finsuppLapply2 i) hd)
/-- 改写证核对dNeIffEq的box变换 -/
theorem dNeIffEq (hγ:IsBddWt p γ) (hy:B.SuccCond y) (hy':B.SuccCond y') (hd:d ≠ 0) :
    (APF.RMA.box (APF.RMA.box y (B.F γ d)) y') = (APF.RMA.box (APF.RMA.box y y') (B.F γ d)) := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [boxMidEqL _ y', boxMidEqL y y', RMA.BindD.elimA (B.topA hγ (finsuppLapply2 i) hi) (finsuppLapply4 hγ hy' hi)
    (finsuppLapply4 hγ hy hi)]
/-- 把box嵌套改为右结合 -/
theorem indNeZeroEq (hγ:IsBddWt p γ) (hy:B.SuccCond y) (hy':B.SuccCond y')
    (ind:LinearIndependent (ZMod p) ![d, d']) {i:ℕ} (hd:d i ≠ 0) (hd':d' i = 0) :
    (APF.RMA.box (APF.RMA.box y (B.F γ d)) (APF.RMA.box y' (B.F γ d'))) = (APF.RMA.box (APF.RMA.box y y') (APF.RMA.box (B.F γ d) (B.F γ d'))) := by
  have ne:d' ≠ 0 := ind.ne_zero 1
  have topA := B.topA hγ (finsuppLapply2 i) hd
  have par:RMA.BindD (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [RMA.BindD, matE, B.matEqZero7 hγ hγ ind, B.matEqZero13 hγ hγ (finsuppLapply2 i) ne hd', add_zero]
  rw [boxMidEqL, ← RMA.BindD.elimA topA (RMA.BindD.box topA (finsuppLapply4 hγ hy' hd) par) (finsuppLapply4 hγ hy hd),
    dNeIffEq hγ hy' hy ne, boxMidEqL y' y, boxMidEqL (B.F γ d),
    RMA.BindD.elimA topA (finsuppLapply4 hγ (B.succH.cone.box _ hy _ hy') hd) par]
end WtModel
omit [Fact p.Prime] in
/-- 用congrFun推出outsidePartL -/
theorem disjointRight {γ:MixRen} {I J:Finset MAI} (hγ:Renaming γ.1 I) (hd:Disjoint J I) {a b:MSS}
    (h:outsidePartL J a b):outsidePartL J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn:n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)
variable [W.IsDense] {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
omit h hG in
/-- 化简得IsPolar Φ -/
theorem sf3.top2 (hΦ:sf3 O u Φ):IsPolar Φ := by
  obtain ⟨Ξ, hyA2, R⟩ := exSmMod W j 2
  have p₁ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (unfoldProp (p := p) η l)
  have p₂ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (IsBddWt.const (p := p) 0)
  have g₀ := generalMod (p := p) (j := j) zero_ne_one
  have opTgt:IsAsymptotic Ξ Φ (smZMod27 D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.renamingZ (smMat18 (spanRange5 p₁).eqv (spanRange5 p₂).eqv g₀.valE2))).trans hΦ.opTgt
  simpa using opTgt.top2 R.topA ((evalIffSmul R.topA).box _ (R.smZMod35 D p₁ two_pos) _ (R.smZMod35 D p₂ one_lt_two))
    (matH12 (spanRange5 p₁) (spanRange5 p₂) g₀.valE2) R.inv 0
include h hG
/-- 将smul值化为O.G' (g.1 a) -/
theorem eqvSubfldEq (g:stabPow p j) {a:VecPow p j} (ha:reduceP a ≠ 0):O.T.b.smul g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.stepEq, sgEqMod, (leMod h hG).eqv _ _ (smZMod15 ha), locEqMod]
/-- 验证数乘满足stabRenaming -/
theorem sf3.move (hΦ:sf3 O u Φ) (g:stabPow p j):stabRenaming _ evenEmb g • Φ ∈ prodMapA G g {0, 1} (hiEndNNReal η l) ∧
    O.embed (stabRenaming _ evenEmb g • Φ) = zModMod O (column g 0) (column g 1) ∧ (matZMod2 g 0 1).sr3 (stabRenaming _ evenEmb g • Φ) := by
  refine ⟨by simpa using prodMapA.move h hG hΦ.isUnitComap g, ?_, by simpa [InrD.sr3, matZMod2] using hΦ.on⟩
  rw [LiftingModel.embed, ← sgEqMod, ← O.T.stepEq, ← LiftingModel.embed, hΦ.grA, zModMod, zModMod, ← eqvSubfldEq h hG g (zNeZero2 0),
    ← eqvSubfldEq h hG g (zNeZero2 1), ← O.actEqMove h hG (unfoldProp η l) g (zNeZero2 0)]
  simp only [Action.smul, FMS.coneE, FMS.cone2]
/-- G.up属于sub15 G g -/
theorem smModMem (O:LiftingModel D η l G) (g:stabPow p j) (a:ℕ):G.up (j+1) (evenFm (column g a)) ∈ sub15 G g :=
  xMem3 ((O.lift2 h hG).finsuppSingle2 h hG g a)
/-- 把APF.RMA.box化为O.embed -/
theorem rkEqMod (g:stabPow p j) (a b c d:ℕ):(APF.RMA.box (APF.RMA.box (O.G' (column g a)) (O.G' (column g b))) (APF.RMA.box (O.G' (column g c)) (O.G' (column g d)))) =
    O.embed (APF.RMA.box (APF.RMA.box (G.up (j+1) (evenFm (column g a))) (G.up (j+1) (evenFm (column g b)))) (APF.RMA.box (G.up (j+1) (evenFm (column g c))) (G.up (j+1) (evenFm (column g d))))) := by
  have mem := smModMem h hG O g
  have cone := (cl3 h hG g).1
  rw [LiftingModel.embed, (dist9 h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (dist9 h hG O.T (mem a) (mem b)).2.1, (dist9 h hG O.T (mem c) (mem d)).2.1]
/-- 核对zModMod对box的影响 -/
theorem add83 (i:ℕ) :
    (APF.RMA.box (zModMod O (bVec 0+bVec (2*i+2)) (bVec 1+bVec (2*i+3))) (zModMod O (bVec (2*i+2)) (bVec (2*i+3)))) =
      (APF.RMA.box (zModMod O (bVec 0) (bVec 1)) (zModMod O (bVec (2*i+2)) (bVec (2*i+3)))) := by
  have hψ := unfoldProp (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := rkEqSF3 (p := p) (j := j) i
  have b₃ := b₂ (2*i+2) (by omega) (by omega)
  have b₄ := b₂ (2*i+3) (by omega) (by omega)
  have comapBd: ∀ {a b:VecPow p j}, reduceP a ≠ 0 → reduceP b ≠ 0 → O.Z.SuccCond (hiEndNNReal η l • (APF.RMA.box (O.G' a) (O.G' b))) :=
    fun ha hb => O.Z.succH.cone.smul _ _ (succ3 O h hG ha hb)
  have ind := liZMod (sgZMod12 p j i) (a := 0) (b := 2*i+2) (by omega)
  have algebraicIndependentNeZero:LinearIndependent (ZMod p) ![reduceP (bVec 0:VecPow p j), reduceP (bVec (2*i+2):VecPow p j)] :=
    liZMod 1 (by omega)
  have V := rkEqMod (O := O) h hG (sgZMod12 p j i) 0 1 (2*i+2) (2*i+3)
  have V' := rkEqMod (O := O) h hG 1 0 1 (2*i+2) (2*i+3)
  have flat := (hG.matGtBase h j.le_succ).2.1
  have e := single21 (leMod h hG) (leMod h hG) (leMod h hG).eqv (leMod h hG).eqv flat flat _ _
    ((generalMod zero_ne_one).evalEqZero (generalMod (a := 2*i+2) (b := 2*i+3) (by omega)) (disjoint3 (by omega))).valE2
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, evenFm, evenFm, fmEqSym, fmEqSym] at V
  rw [zModMod, zModMod, zModMod, indNeZeroEq hψ (comapBd (b₀ ▸ zNeZero _ 0) (b₁ ▸ zNeZero _ 1))
      (comapBd (zNeZero2 _) (zNeZero2 _)) ind (i := 0) (by simp [zMod4, zEqFinsupp]) (by simp [zEqFinsupp]),
    indNeZeroEq hψ (comapBd (zNeZero2 _) (zNeZero2 _)) (comapBd (zNeZero2 _) (zNeZero2 _)) algebraicIndependentNeZero (i := 0)
      (by simp [zEqFinsupp]) (by simp [zEqFinsupp]), zMod4, O.Z.add9 hψ algebraicIndependentNeZero, ← boxE, ← boxE, V]
  exact congrArg₂ (fun x y => (APF.RMA.box (hiEndNNReal η l • x) y)) ((congrArg O.embed e).trans V'.symm) rfl
/-- 整数运算证替换box第1项Φ -/
theorem sf3.flat (hΦ:sf3 O u Φ) (i:ℕ):(APF.RMA.box (stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)) =
    (APF.RMA.box Φ (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)) := by
  obtain ⟨a₀, a₁, -⟩ := rkEqSF (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := rkEqSF3 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := rkEqSF2 (p := p) (j := j) i
  have b₃ := b₂ (2*i+2) (by omega) (by omega)
  have b₄ := b₂ (2*i+3) (by omega) (by omega)
  have e₀:column (sgZMod7 p j i*sgZMod13 p j i) 0 = bVec 0+bVec (2*i+2) := by rw [rkIdId, c₀, ← a₀]
  have e₁:column (sgZMod7 p j i*sgZMod13 p j i) 1 = bVec 1+bVec (2*i+3) := by rw [rkIdId, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (sgZMod7 p j i*sgZMod13 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (sgZMod13 p j i)
  have disjointSpan:Disjoint ({0, 1}:Finset ℕ) {2*i+2, 2*i+3} := by simp
  have m₃ := prodMapA.eval2 (coePairEq (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := prodMapA.eval2 (coePairEq (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hMaxEqLeTrans := prodMapA.eval2 (coePairEq (g' := 1) c₀ c₁) m₂
  have sp:smSMon (sgZMod12 p j i) ({0, 1} ∪ {2*i+2, 2*i+3}) = smSMon 1 ({0, 1} ∪ {2*i+2, 2*i+3}) := by
    have one := fun l (hl:l ∈ ({0, 1} ∪ {2*i+2, 2*i+3}:Finset ℕ)) => evalIffValBd (1:stabPow p j) hl
    have canonicalHeights_5 := fun l (hl:l ∈ ({0, 1} ∪ {2*i+2, 2*i+3}:Finset ℕ)) => evalIffValBd (sgZMod12 p j i) hl
    refine rangeEqEval ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one canonicalHeights_5 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at canonicalHeights_5
      exact ⟨⟨(Submodule.add_mem_iff_left _ canonicalHeights_5.2.1).1 canonicalHeights_5.1.1,
        (Submodule.add_mem_iff_left _ canonicalHeights_5.2.2).1 canonicalHeights_5.1.2⟩, canonicalHeights_5.2⟩
  rw [← dist_eq_zero, ← (dist9 h hG O.T (prodMapA.uMem (prodMapA.eval2 sp (prodMapA.box h hG disjointSpan m₃ m₄)))
      (prodMapA.uMem (prodMapA.box h hG disjointSpan hΦ.isUnitComap hMaxEqLeTrans))).1, (dist9 h hG O.T (prodMapA.uMem m₃) (prodMapA.uMem m₄)).2.1,
    (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (prodMapA.uMem hMaxEqLeTrans)).2.1, dist_eq_zero]
  change (APF.RMA.box (O.embed _) (O.embed _)) = (APF.RMA.box (O.embed _) (O.embed _))
  rw [g₁, g₂, hΦ.grA, e₀, e₁, c₀, c₁, add83 h hG]
/-- 推出StabFix (smZMod9 p j 0 1) Φ -/
theorem sf3.evalEqU (hΦ:sf3 O u Φ):StabFix (smZMod9 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, signE⟩ := atTopE (p := p) (j := j) I
  replace signE := signE i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := rkEqSF (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := rkEqSF2 (p := p) (j := j) i
  have minSqrt := generalMod (p := p) (j := j) (a := 2*i+2) (b := 2*i+3) (by omega)
  have keep: ∀ {Γ:Type} {Z:MSS → Γ}, moveVar γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.zId2 hI signE.symm minSqrt.mvPEqZero)
  have evalEqFderiv := sgBdEq (g := sgZMod13 p j i) (by omega) c₂ c₃ c₄
  have cov' := sgBdEq (g := sgZMod7 p j i*sgZMod13 p j i) (m := 2*i+2) (m' := 2*i+3) (by omega)
    (by rw [rkIdId, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [rkIdId, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [rkIdId, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := smRk5 (sgZMod13 p j i) zero_ne_one
  have is' := smRk5 (sgZMod7 p j i*sgZMod13 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [rkIdId, rkIdId, c₀, c₁, ← column, ← column, a₀, a₁, evenFm, evenFm, fmEqSym, fmEqSym] at is'
  have on:RenamingDisjoint (flatA p j (2*i+2) (2*i+3)) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ) :=
    srIff.1 ((InrD.srIff2 (is.symm.trans minSqrt.is) evalEqFderiv _).1 (hΦ.move h hG _).2.2)
  have fixed:γ • stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ = stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ :=
    yId8 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ disjointRight hI signE (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [isoWithEq] at e
  rw [fixed, on γ I hI signE, hΦ.flat h hG i] at e
  have off := hΦ.on.exMvPEval (W := W) (disjoint3 (a := 2*i+2) (b := 2*i+3) (by omega))
  rw [← dist_eq_zero, ← (dist21 (hΦ.top2.g _) (srIff.2 on) (iffInvOneOneSmul.2 (off.g hI signE)) (iffInvOneOneSmul.2 off)).1,
    boxMidEqL, ← e, boxMidEqL, dist_self]
end APF.ResGeo.LevelLift
end
end

/- P.M63296 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ} {D:DigMod W} {G:PPF W j}
/-- 选取g使moveVar g E=E' -/
theorem algNumsEqConj {Γ:Type} [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E'): ∃ g:MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 双向比较传递IsAsymptotic条件 -/
theorem leComm (g:MixRen) {Ξ x y:W.M.F} (h:IsAsymptotic Ξ x y):IsAsymptotic (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((distMesBd2 fun t => by rw [← smul_comm, ← isoWithEq, ← isoWithEq, dist_smul]).trans_eq h)
    (distMesNonneg _ _ _)
variable [W.IsDense] {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
include h hG
/-- 核对inlBd2的box变换 -/
theorem sf3.inlBd2 (hΦ:sf3 O u Φ):(APF.RMA.box Φ (hiEndNNReal η l • G.up (j+1) (smZMod6 p j 2))) =
    (APF.RMA.box (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ) (hiEndNNReal η l • G.up (j+1) (smZMod6 p j 1))) := by
  have s₀:column (finsuppCongr p j 1 2) 0 = bVec 0 := equivE 1 2 0
  have s₁:column (finsuppCongr p j 1 2) 1 = bVec 2 := equivE 1 2 1
  obtain ⟨m, grA, -⟩ := hΦ.move h hG (finsuppCongr p j 1 2)
  have m' := prodMapA.uMem (prodMapA.eval2 (coePairEq (g' := 1) s₀ s₁) m)
  have cone := (cl3 h hG (1:stabPow p j)).1
  have mG := fun a => cone.smul (hiEndNNReal η l) _ (smModMem h hG O 1 a)
  have cover2 := fun a => O.Z.succH.cone.smul (hiEndNNReal η l) _ (O.succ2 h hG (zNeZero2 a))
  have kV := fun a b => O.Z.succH.cone.smul (hiEndNNReal η l) _ (succ3 O h hG (zNeZero2 a) (zNeZero2 b))
  have V: ∀ a b c, (APF.RMA.box (APF.RMA.box (O.G' (bVec a)) (O.G' (bVec b))) (O.G' (bVec c))) =
      O.embed (APF.RMA.box (APF.RMA.box (G.up (j+1) (smZMod6 p j a)) (G.up (j+1) (smZMod6 p j b))) (G.up (j+1) (smZMod6 p j c))) := fun a b c => by
    have mem := smModMem h hG O 1
    exact ((dist9 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (fun x => APF.RMA.box x _) (dist9 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := indepIff.1 (smZMod19.comp (uniqueSymmApply (Equiv.prodAssoc _ _ _)) :
    LocU (pairV (smZMod6 p j 0) (smZMod9 p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (dist3 ind (y := y) (y' := y') ((leMod h hG).isCentered _ u₀) ((leMod h hG).eqv.evalEqU u₀) hy hy').2
  have f₁ := ((leMod h hG).eqv.evalEqU (generalMod2 1).valE2).mono (smInj _ (smZMod6 p j 2))
  have f₂ := ((leMod h hG).eqv.evalEqU (generalMod2 2).valE2).mono (smInj2 (smZMod6 p j 1) _)
  refine dist_eq_zero.1 ((dist9 h hG O.T (cone.box _ (prodMapA.uMem hΦ.isUnitComap) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (mG 2)).2.1, (dist9 h hG O.T m' (mG 1)).2.1, O.T.huMatEq, O.T.huMatEq,
    dist_eq_zero]
  change (APF.RMA.box (O.embed _) (_ • O.G' (bVec 2))) = (APF.RMA.box (O.embed _) (_ • O.G' (bVec 1)))
  rw [hΦ.grA, grA, s₀, s₁, zModMod, zModMod, dNeIffEq (unfoldProp η l) (kV 0 1) (cover2 2) (zNeZero2 0),
    dNeIffEq (unfoldProp η l) (kV 0 2) (cover2 1) (zNeZero2 0), ← boxE, ← boxE, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, boxMidEqL (G.up _ (smZMod6 p j 1))]
/-- 把Φ化为APF.RMA.box -/
theorem sf3.split (hΦ:sf3 O u Φ):Φ = (APF.RMA.box (hiEndNNReal η l • G.up (j+1) (smZMod6 p j 1)) (stabProj (smZMod6 p j 0) Φ)) := by
  have fix := hΦ.evalEqU h hG
  have real41 := eqvSmulGt (leMod h hG) (hiEndNNReal η l)
  have t₀:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) = smZMod6 p j 0 := (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 0))
  have t₁:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 1) = smZMod6 p j 2 := (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 1))
  have fix':StabFix (smZMod9 p j 0 2) (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ) := by
    rw [smZMod9, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (stabProj (smZMod9 p j 0 1)) (hΦ.inlBd2 h hG)
  have cone := smMatCl (X := W.M.F) (smZMod9 p j 0 1)
  rw [boxMidEqL, boxMidEqL (_ • Φ), projMatEq (indepIff.1 smZMod19).2.2.symm (fun _ _ e => e)
      (real41.isCentered _ (generalMod2 2).valE2) (real41.eqv.evalEqU (generalMod2 2).valE2) fix, stabProj, projEqX (cone.1.projSmul cone.2) fix,
    projMonoEq (Z := smZMod9 p j 0 1) (Z' := smZMod9 p j 1 0) (dependsGt _ Prod.swap) (dependsGt _ Prod.swap),
    distUEq (indepIff.1 (bijIffInverse smZMod19)).2.2 (smInj _ _) (real41.isCentered _ (generalMod2 1).valE2)
      (real41.eqv.evalEqU (generalMod2 1).valE2) fix'] at e
  have keep := loc3 (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) Φ
  have f₀:StabFix (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ) := (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e
/-- 用top2推出O.Lift -/
theorem sf3.lift (hΦ:sf3 O u Φ) {a a':ℝ → ℝ≥0} (hu:MvPBall O (eval8 p l) a a' u) :
    O.Lift (hiEndNNReal η l) (windowTent η l) (locA3 (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := stabProj (smZMod6 p j 0) Φ
  have hψ := unfoldProp (p := p) η l
  have g₀ := generalMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 g₀.valE2
  have f₀:StabFix (smZMod6 p j 0) q₀ := (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  obtain ⟨eqv, hEqv_8⟩ := eqvEqY u₀ f₀
  set q := locA3 (smZMod6 p j 0) q₀
  have real41 := eqvSmulGt (leMod h hG) (hiEndNNReal η l)
  have n₀:IsPolar q₀ := by
    rw [matIffPolyIff, ← (polyIffMat ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀).1, ← split, ← matIffPolyIff]
    exact hΦ.top2
  have eqvRefl:CtrEqv q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := algNumsEqConj u₀ hL
    rw [← eqv g _ u₀, hEqv_8]
    exact n₀.g g⟩
  have comapBd := O.succ2 h hG (zNeZero2 (p := p) (j := j) 0)
  have hMatEqMul2: ∀ L, LocU L → cPair (q L) (G.up (j+1) L) = hiEndNNReal η l*(j*winMass η) := fun L hL => by
    obtain ⟨g, rfl⟩ := algNumsEqConj u₀ hL
    rw [← eqv g _ u₀, ← (leMod h hG).eqv g _ u₀, mat11, hEqv_8,
      ← mat27 ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀ ((leMod h hG).eqv.evalEqU u₀), ← split]
    refine (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (smModMem h hG O 1 0)).2.2.symm.trans ?_
    have topA := O.Z.topA hψ (finsuppLapply2 0) (d := reduceP (bVec 0:VecPow p j)) (by simp [zEqFinsupp])
    change cPair (O.embed Φ) (O.G' (bVec 0)) = _
    rw [hΦ.grA, zModMod, matE, RMA.BindD.matBd topA
        (finsuppLapply4 hψ (O.Z.succH.cone.smul _ _ (succ3 O h hG (zNeZero2 0) (zNeZero2 1)))
          (by simp [zEqFinsupp])) (finsuppLapply4 hψ comapBd (by simp [zEqFinsupp])), (comapBd.coneMemNe hψ).1 _ (zNeZero2 0),
      matE2, boxMidEqL, mat31, matIdEq2, powEqMul5 h hG u₀,
      show cPair (O.G' (bVec 0)) (O.G' (bVec 1)) = _ from (dist9 h hG O.T (smModMem h hG O 1 0) (smModMem h hG O 1 1)).2.2]
    simp [show cPair (G.up (j+1) (evenFm (column 1 0))) (G.up (j+1) (evenFm (column 1 1))) = 0 from matEqZero17 h hG g₀.valE2]
  have le:Le q fun E => hiEndNNReal η l • entF W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, lamSm, i₂⟩ := indepIff.1 (smZMod19 (p := p) (j := j))
    have plus:SmSz (APF.RMA.box (eval8 p l • entF W (smZMod6 p j 2)) u) := StabFix.impMono (Z := pairV (smZMod9 p j 0 1) (smZMod6 p j 2))
      ((smMatCl _).1.box _ (((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)) _
        (hu.fix.mono (smInj _ _))) smZMod19.1
    have e := monoRightEq τ plus (eval4 η l)
    rw [fixed, lamSmE lamSm i₂.symm hu.fix (vojtaEqAr h ▸ le_add_self), vojtaEqAr h, add_tsub_cancel_right,
      hΦ.cut (hΦ.evalEqU h hG), split, ← hEqv_8, isoWithEq, isoWithEq, smul_comm, smul_comm τ, locE τ lamSm.1, eqv τ _ u₀,
      (leMod h hG).eqv τ _ u₁, t₀, t₁, t₂, boxMidEqL, boxMidEqL (_ • entF W _)] at e
    have u₃:LocU (pairV (pairV (smZMod6 p j 1) fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (smZMod6 p j 2)) :=
      equivOfBijective smZMod19 (f := fun x => ((x.1.2, x.1.1+x.2), x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2-x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have submoduleEqM := (indepIff.1 (indepIff.1 u₃).1).2.1
    have sh := add36 real41.eqv ((hG.matGtBase h j.le_succ).2.2.1.smul (hiEndNNReal η l)) u₃ (eqvRefl.isCentered _ submoduleEqM) (eqv.evalEqU submoduleEqM)
    obtain ⟨-, hIndepIffMod, i₁⟩ := indepIff.1 (bijIffInverse (smZMod19 (p := p) (j := j)))
    have submoduleZMod_2:StabFix (smZMod9 p j 0 2) (hiEndNNReal η l • entF W (smZMod6 p j 2)) :=
      ((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)
    have algMap5:StabFix (smZMod9 p j 0 2) (q (smZMod6 p j 0)) := (eqv.evalEqU u₀).mono (smInj _ _)
    have hEqvE:StabFix (smZMod9 p j 0 2) (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) :=
      (eqv.evalEqU submoduleEqM).mono (dependsGt (smZMod9 p j 0 2) fun x => x.1+x.2)
    have cancel := fun {y y'} => fun hy hy' => dist3 i₁ (y := y) (y' := y') (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) hy hy'
    have base:(APF.RMA.box (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (hiEndNNReal η l • entF W (smZMod6 p j 2))) =
        (APF.RMA.box (q (smZMod6 p j 0)) (hiEndNNReal η l • entF W (smZMod6 p j 2))) := by
      rw [← dist_eq_zero, ← (cancel ((smMatCl _).1.box _ hEqvE _ submoduleZMod_2) ((smMatCl _).1.box _ algMap5 _ submoduleZMod_2)).1,
        (cancel hEqvE submoduleZMod_2).2, (cancel algMap5 submoduleZMod_2).2, ← e, dist_eq_zero, boxMidEqL _ (q _), boxMidEqL _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := algNumsEqConj hIndepIffMod hE
    obtain rfl:moveVar g (smZMod6 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl:moveVar g (smZMod6 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [isoWithEq] at this
    rwa [eqv g _ submoduleEqM, eqv g _ u₀, smul_comm, locE g lamSm.1] at this
  refine ⟨hψ, eqvRefl, le, hMatEqMul2, ?_, fun L hL => ?_⟩
  · have mvP5:q₀ ∈ sub15 G 1 := hEqv_8 ▸ xMem3 (finsuppSingle4 h hG 1 0 eqv le hMatEqMul2)
    have mG := (cl3 h hG (1:stabPow p j)).1.smul (hiEndNNReal η l) _ (smModMem h hG O 1 1)
    have e:O.embed Φ = (APF.RMA.box (hiEndNNReal η l • O.G' (bVec 1)) (O.embed q₀)) := by
      rw [← O.T.huMatEq, split]
      exact (dist9 h hG O.T mG mvP5).2.1
    obtain ⟨topA, comapBdL⟩ := O.rkEqZero h hG 1 1
    have off: ∀ {y:W.M.F}, StabFix (smZMod6 p j 0) y → (matMod evenEmb (1:stabPow p j) 1).saMvP W y := fun hy => by
      rw [matMod, map_one]
      exact iffInvOneOneSmul.2 (((generalMod2 0).renamingZ hy).exMvPEval (by simp [iffPr]))
    have par := fun {y} hy => (evalIffSmul2 (x := y) topA hy).stepH (hiEndNNReal η l)
    have k₀ := (evalIffSmul topA).smul (hiEndNNReal η l) _ (comapBdL _ (off ((leMod h hG).eqv.evalEqU u₀))).1
    have k₁ := (O.rkEqZero2 h hG hψ 1 1 (zNeZero2 (j := j) 0)).1
    have cover2 := fun a => O.Z.succH.cone.smul (hiEndNNReal η l) _ (O.succ2 h hG (zNeZero2 a))
    rw [hΦ.grA, zModMod, boxE, ← dNeIffEq hψ (cover2 0) (cover2 1) (zNeZero2 0), boxMidEqL _ (O.embed q₀)] at e
    rw [hEqv_8, ← zEqFinsupp (j := j), ← dist_eq_zero, ← RMA.BindD.distBd (valEqZero12 topA (hiEndNNReal η l))
      (par (comapBdL _ (off f₀)).1) (par ((evalIffSmul topA).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := algNumsEqConj u₀ hL
    have p₁ := spanRange5 (D := D) (j := j+1) (exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) hψ)
    have p₂ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (IsBddWt.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqvMat _ g _ u₀, liftFil, ← p₁.eqv g _ u₀, hEqv_8]
    refine leComm g (le_antisymm (le_trans (distMesBd2 fun t => ?_) hΦ.opTgt.le) (distMesNonneg _ _ _))
    have hp:3 ≤ p := by linarith [h.seven_le]
    have x₀ := (smMatCl _).1.smul t _ (matCondMat (W := W) u₀).2
    have x₁ := (smMatCl _).1.smul t _ (matCondMat (W := W) u₁).2
    have pr: ∀ {x y:W.M.F}, IsPolar x → StabFix (smZMod6 p j 1) x → IsPolar (APF.RMA.box x (t • truncSum W (j+1) (smZMod6 p j 1))) → StabFix (smZMod6 p j 0) y →
        stabProj (smZMod6 p j 0) (APF.RMA.box (APF.RMA.box x y) (t • matMod2 W j)) = (APF.RMA.box y (t • truncSum W (j+1) (smZMod6 p j 0))) := fun casesZero fx hPow28 xEqZero => by
      have closeA := (smMatCl _).1.box _ xEqZero _ x₀
      rw [matMod2, boxMidEqL (truncSum W _ _), boxE,
        (dist2 ind.symm casesZero ((matCondMat u₁).1.smul t) hPow28 fx x₁ xEqZero x₀).2.2,
        projMatEq ind.symm (fun _ _ e => e) hPow28 ((smMatCl _).1.box _ fx _ x₁) closeA, stabProj,
        projEqX ((smMatCl _).1.projSmul (smMatCl _).2) closeA]
    have hPowLeG := ((O.lift2 h hG).smul (hiEndNNReal η l)).isAsymptoticFil _ u₁
    rw [← pr (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) ((hPowLeG.zMod3 u₁ hp (exactsConst ((IsBddWt.const 0).smul _))).1 t) f₀,
      ← pr ((spanRange5 p₂).isCentered _ u₁) ((spanRange5 (D := D) p₂).eqv.evalEqU u₁)
        (((leTransEq _ _).zMod3 u₁ hp p₂).1 t) (p₁.eqv.evalEqU u₀), ← split, boxMidEqL (digitFil D _ _ (smZMod6 p j 1))]
    exact ((lipschitzProj ((smMatCl (smZMod6 p j 0)).1.projSmul (smMatCl _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end APF.ResGeo.LevelLift
end
end

/- P.M09112 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ}
/-- 分情形求liftWt的值 -/
theorem mul128 {γ:ℝ → ℝ≥0} (hγ: ∀ μ ∉ window η l, γ μ = 0) (ϱ:ℝ≥0) (i:ℕ) (μ:ℝ) :
    liftWt η l j ϱ γ i μ = if i < j then ϱ*winInd η l μ else if i = j then γ μ else 0 := by
  have off:γ*(1-winInd η l) = 0 := funext fun μ => by
    by_cases h:μ ∈ window η l <;> simp [winInd, h, hγ]
  have on:γ*winInd η l = γ := funext fun μ => by
    by_cases h:μ ∈ window η l <;> simp [winInd, h, hγ]
  rw [liftWt, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
/-- 逐点，将交写作liftWt值 -/
theorem infMulGt {γ:ℝ → ℝ≥0} (hγ: ∀ μ ∉ window η l, γ μ = 0) {c ϱ:ℝ≥0} (le:c ≤ ϱ) :
    (fun _ _ => c) ⊓ liftWt η l j ϱ γ = liftWt η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, mul128 hγ, mul128 fun μ hμ => by simp [hγ μ hμ]]
  by_cases h:μ ∈ window η l <;> split_ifs <;> simp [winInd, h, le]
omit [Fact p.Prime] in
/-- 证明γ μ:ℝ可积 -/
theorem intgGt3 {m:Measure ℝ} [IsFiniteMeasure m] (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {γ:ℝ → ℝ≥0}
    (hγ:IsBddWt p γ):Integrable (fun μ => (γ μ:ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p:ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
omit [Fact (Nat.Prime p)] in
/-- 分类时用l^2/ρ控制对数积分 -/
theorem toNNRealLePow_2 (h:WinOK p η l) {ρ:ℝ≥0} (hρ:1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) μ:ℝ)-(l.toNNReal • winInd η l) μ)^2 ∂logMes p ≤ l^2/ρ := by
  refine le_trans (le_of_eq ?_) (h.maxLePow (ρ := ρ) hρ)
  rw [← integral_indicator (s := window η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl:(l.toNNReal:ℝ) = l := Real.coe_toNNReal l (by linarith [h.two_le_l])
  by_cases hμ:μ ∈ window η l
  · simp only [winInd, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ*windowTent η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have:windowTent η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e))
    simp [winInd, hμ, this]
variable [W.IsDense] {D:DigMod W} {G:PPF W j} {O:LiftingModel D η l G} (h:WinOK p η l)
  (hG:IsGoodRule D η l j G) {c ϱ:ℝ≥0} {β β':ℝ → ℝ≥0} {x x':PPF W (j+1)} (hx:O.Lift ϱ β x)
include h hG hx
/-- 以积分表示距离平方 -/
theorem distEqInt2 (hx':O.Lift ϱ β' x') {L} (hL:LocU L) :
    dist (x L) (x' L)^2 = ∫ μ, ((β μ:ℝ)-β' μ)^2 ∂logMes p := by
  have int: ∀ {γ γ':ℝ → ℝ≥0}, IsBddWt p γ → IsBddWt p γ' → Integrable (fun μ => (γ μ*γ' μ:ℝ)) (logMes p) :=
    fun hγ hγ' => O.castGtNeSec h hG ▸ intgGt3 O.Z.icoEqZero (hγ.mul hγ')
  have sq: ∀ μ, ((β μ:ℝ)-β' μ)^2 = (β μ*β μ+β' μ*β' μ)-2*(β μ*β' μ) := fun μ => by ring
  simp only [sq]
  rw [intIoi, ← matEqPow, ← matEqPow, hx.lowE h hG hx hL, hx'.lowE h hG hx' hL, hx.lowE h hG hx' hL,
    integral_sub ((int hx.isBddWt hx.isBddWt).fun_add (int hx'.isBddWt hx'.isBddWt)) ((int hx.isBddWt hx'.isBddWt).const_mul 2),
    integral_add (int hx.isBddWt hx.isBddWt) (int hx'.isBddWt hx'.isBddWt), integral_const_mul]
  ring
/-- 构造O.Lift所需见证 -/
theorem liftGt2 (hc:c ≠ 0) (le:c ≤ ϱ) (hβ: ∀ μ, β μ ≤ ϱ) (supp: ∀ μ ∉ window η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (shiftProj W c x) := by
  have hp:3 ≤ p := le_trans (by norm_num) h.seven_le
  have hδ:IsBddWt p ((fun _ => c) ⊓ β) := (IsBddWt.const c).min hx.isBddWt.1
  have hL:LocU (evenFm (bVec 0:VecPow p j)) := smZMod15 (zNeZero2 0)
  have eqv := eqv6 hx.ctrEqv.eqv c
  set Q := shiftProj W c x (evenFm (bVec 0)) with hQ
  set finIdx := (APF.RMA.box (c • O.G' (bVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1))) with hAevalIffEval
  have suppE:cPair (O.G' (bVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.succ2 h hG (zNeZero2 0)).coneMemNe hδ).1 _ (by simp)
  have hFinIdx3:radius finIdx^2 =
      c*c*(j*winMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ*((fun _ => c) ⊓ β) μ:ℝ) ∂O.Z.m := by
    rw [powEqMat, mat4, suppE, val3, mul_pow, powEqMul14 h hG, ← matEqPow, O.Z.matEqInt hδ hδ (by simp)]
    ring
  have up := logLeRk3 D c (exactsConst hx.isBddWt) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [mul128 supp]
      by_cases hμ:μ ∈ window η l <;> split_ifs <;> simp [winInd, hμ, hβ]) hx.ctrEqv.eqv hx.isAsymptoticFil smModGt5
  rw [infMulGt supp le, ← hQ, ← liftFil, ← matEqPow (liftFil ..), matEqMes h hδ hδ hL, ← O.castGtNeSec h hG, ← hFinIdx3] at up
  have lim := (smModGt5 (p := p) (j := j)).tendstoGtEqv hx.ctrEqv.eqv c
  have mem: ∀ i, smEqv c x (evenFm (bVec 0)) (evenFm (bVec (i+1))) ∈ sub15 G 1 := fun i =>
    subset_closure ⟨_, finsuppSingle13 h hG hx i.succ_ne_zero hc le⟩
  have cone := cl3 h hG (1:stabPow p j)
  have hCone4 := fun N => (grpOverMem _ N).2.2.2 _ (cone.1.projSmul cone.2) fun i _ => mem i
  have real82:Q ∈ sub15 G 1 := cone.2.mem_of_tendsto lim (.of_forall hCone4)
  have low:radius finIdx^2 ≤ cPair (O.embed Q) finIdx := by
    have lim':Tendsto (fun N => O.embed (grpOver (fun i => smEqv c x (evenFm (bVec 0)) (evenFm (bVec (i+1)))) N)) atTop
        (𝓝 (O.embed Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (dist9 h hG O.T (hCone4 N) real82).1.symm)
    refine ge_of_tendsto' ((contGtMat.tendsto (O.embed Q, finIdx)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, LiftingModel.embed, grpOver4 h hG O.T mem]
    refine le_trans ?_ ((grpOverMem _ N).1 finIdx)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N+1)) _ _ fun i _ =>
      hFinIdx3.trans_le (finLeInfPlace h hG hx i.succ_ne_zero le)
  have hMat15:radius (O.embed Q) = radius Q := (L2F.mat18 _ _ _ Q 0).2
  have grA:O.embed Q = finIdx := xEqY
    ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [hMat15]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have distLeMul2:IsAsymptotic (truncSum W (j+1) (evenFm (bVec 0))) Q (liftFil D η l j c ((fun _ => c) ⊓ β) (evenFm (bVec 0))) := by
    rw [← hMat15, grA, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have opTgt: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (shiftProj W c x L) (liftFil D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := algNumsEqConj hL hL'
    rw [← eqvMat _ g _ hL, ← eqv g _ hL, liftFil, ← (spanRange5 (exactsConst hδ)).eqv g _ hL, IsAsymptotic, smulRootEq]
    exact distLeMul2
  have hPowLeG := O.lift2 h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, liftLeCard hx.ctrEqv.eqv c, fun L hL' => ?_, grA, opTgt⟩
  · simpa using ((opTgt L hL').zMod3 hL' hp (exactsConst hδ)).1 0
  · obtain ⟨g, rfl⟩ := algNumsEqConj hL hL'
    rw [← eqv g _ hL, ← hPowLeG.ctrEqv.eqv g _ hL, mat11]
    refine (dist9 h hG O.T real82 (subset_closure ⟨_, hPowLeG.finsuppSingle2 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← LiftingModel.embed, grA, matE]
    exact (mat121 (O.G' (bVec 0)) _ c).trans (by rw [suppE, powEqMul14 h hG, add_zero])
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M52542 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j} [W.IsDense]
/-- 线性组合传递O.Lift条件 -/
theorem LiftingModel.liftGt (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {q:PPF W (j+1)}
    (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q) {ρ:ℝ≥0} (hρ:1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) (shiftProj W l.toNNReal fun E => ρ • q E) := by
  have hl:0 < l := by linarith [h.two_le_l]
  have le:l ≤ hiEnd η l := by rw [hiEnd]; nlinarith [h.eta_pos]
  refine IsDnsEqv2.liftGt2 h hG (hq.smul ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.memLowLe μ).1, h.eta_lt])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e)), smul_eq_mul, mul_zero]
/-- 选取G控制幂 -/
theorem LiftingModel.distLePow6 (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {q:PPF W (j+1)}
    (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q): ∃ G', O.Lift 1 (winInd η l) G' ∧ ∀ ρ:ℝ≥0, 1 ≤ ρ → ∀ L, LocU L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L)^2 ≤ l^2/ρ := by
  have hl:l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.two_le_l])).ne'
  have one_le: ∀ n:ℕ, (1:ℝ≥0) ≤ n+1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := LiftingModel.exLift2 h hG (fun n => O.liftGt h hG hq (one_le n)) ((indicatorBase2 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => IsDnsEqv2.toNNRealLePow_2 h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l^2)))
  have lift := hq'.smul l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, IsDnsEqv2.distEqInt2 h hG (O.liftGt h hG hq hρ) hq' hL]
  exact IsDnsEqv2.toNNRealLePow_2 h hρ
/-- 反证得IsGoodRule D η l (j+1) G' -/
theorem LiftingModel.Lift.algebE {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G) {G':PPF W (j+1)}
    (hG':O.Lift 1 (winInd η l) G'):IsGoodRule D η l (j+1) G' := by
  refine ⟨hG'.ctrEqv, fun β E hE => hG'.mvPE h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.eqvReflLeSucc h hG'.ctrEqv (by simpa using hG'.le)
      ((O.lift2 h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.lift5 h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.isAsymptoticFil E hE using 1
    refine IsDnsEqv2.spanE fun i hi => congrArg (D.wtFilt · _) (funext fun μ => ?_)
    rw [IsDnsEqv2.mul128 (γ := winInd η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.eNNRealLeMetric h hG hE, h.indicatorBase.1]
    push_cast
    ring
end APF.ResGeo
end
end

/- P.M76836 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j} [W.IsDense]
/-- 选取q满足O.Lift -/
theorem LiftingModel.liftEqLab (O:LiftingModel D η l G) (h:WinOK p η l) (hG:IsGoodRule D η l j G) {S:Set ℝ} (hS:MeasurableSet S)
    (hA:window η l ⊆ S) {x:PPF W (j+1)} (hx:O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (hiEndNNReal η l) (windowTent η l) q ∧ ∀ E₁ E₂, LocU (pairV E₁ E₂) →
      evRange W (eval4 η l) (fibZMod p (oneMod5 p) (lab x (fun E => l.toNNReal • G.up (j+1) E) E₁ E₂) (6:ZMod p)) =
        lab q (fun E => hiEndNNReal η l • G.up (j+1) E) E₁ E₂ (6:ZMod p) := by
  obtain ⟨pr36, pr37, hb⟩ := LevelLift.exIndicator h
  obtain ⟨g, hg⟩ := LevelLift.exRangeIndep (j := j) h
  have hu := LevelLift.evalEqMap h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := LevelLift.exLimSig h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have dist12 := LevelLift.smRk g zero_ne_one
  have base := hq.oneInfty4 h hG dist12 _ (LevelLift.isUnitMod h) (6:ZMod p)
    ((LevelLift.zModEqC 6).trans ((mul_one _).symm.trans (congrArg _ LevelLift.zEqOne2.symm)))
  have fix:StabFix (LevelLift.smZMod6 p j 0) (stabProj (LevelLift.smZMod6 p j 0) Φ) := (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [hg.lEqZero, hg.single11, (eqvEqY (LevelLift.generalMod2 0).valE2 fix).2, boxMidEqL, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := LevelLift.algNumsEqConj dist12 hE
  obtain rfl:moveVar σ (evenFm (column g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl:moveVar σ (evenFm (column g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move: ∀ {x:PPF W (j+1)} (c:ℝ≥0), Eqv x → ∀ s:OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) s =
        lab x (fun E => c • G.up (j+1) E) (moveVar σ (evenFm (column g 0))) (moveVar σ (evenFm (column g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := indepIff.1 (zInfty dist12 s).1
    rw [lab, isoWithEq, hx σ _ u, (LevelLift.eqvSmulGt (LevelLift.leMod h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.ctrEqv.eqv, ← (hΦ.cut (hΦ.evalEqU h hG)).trans base,
    monoRightEq σ (hu.fix.impMono (LevelLift.generalMod zero_ne_one).valE2.1), actSmGt]
  simp only [move _ hx.ctrEqv.eqv]
end APF.ResGeo
end
end

/- P.M71507 -/
section
open scoped NNReal
noncomputable section
namespace APF.ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {η l:ℝ}
/-- 要求存在O满足有界条件 -/
def IsGoodStep (D:DigMod W) (η l:ℝ) {j:ℕ} (G:PPF W j) (G' q:PPF W (j+1)):Prop :=
  ∃ O:LiftingModel D η l G, O.Lift 1 (winInd η l) G' ∧ O.Lift (hiEndNNReal η l) (windowTent η l) q ∧ ∀ ρ:ℝ≥0, 1 ≤ ρ → ∀ L, LocU L →
    dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L)^2 ≤ l^2/ρ
variable [W.IsDense]
/-- 选取G满足IsGoodRule -/
theorem rkEqSpan (h:WinOK p η l) {j:ℕ} {G:PPF W j} (hG:IsGoodRule D η l j G) :
    ∃ G' q, IsGoodRule D η l (j+1) G' ∧ IsGoodStep D η l G G' q := by
  obtain ⟨O⟩ := massMod h hG
  have hf:O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • lowExt G E := by
    have := (O.lift5 h hG).smul l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.liftEqLab h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.distLePow6 h hG hq
  exact ⟨G', q, hG'.algebE h hG, O, hG', hq, hρ⟩
/-- GoodTower含G及q -/
structure GoodTower (D:DigMod W) (η l:ℝ) where
  G: ∀ j, PPF W j
  q: ∀ j, PPF W (j+1)
  zero:G 0 = fun _ => 0
  good: ∀ j, IsGoodRule D η l j (G j)
  step: ∀ j, IsGoodStep D η l (G j) (G (j+1)) (q j)
/-- 按定义证GoodTower非空 -/
theorem strictEqUniv (h:WinOK p η l):Nonempty (GoodTower D η l) := by
  choose casesZero q hg hs using fun (j:ℕ) (G:{G:PPF W j // IsGoodRule D η l j G}) => rkEqSpan h G.2
  let S: ∀ j, {G:PPF W j // IsGoodRule D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, algeb2 h⟩ (fun j G => ⟨casesZero j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩
end APF.ResGeo
end
end
