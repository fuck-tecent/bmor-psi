import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients
import Conjectures.Goldbach.AlreadRationalRadical.ReductionDistanceEstimates

/-! 将单项式指数按素数幂分解，把维特坐标的权写成各方向次数的加权和。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType101 {T:Sort*} (_:T) := T

/- P.M73837 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 比较logLeRk2在k和k'处 -/
theorem prodLeDeg {s:Sc} (h:1 ≤ s.algMap n C₀) {k k':ℕ} (hk:k ≤ k'):s.logLeRk2 n C₀ k ≤ s.logLeRk2 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
omit [CAT0 X] in
/-- 推出radius x≤radius y+dist x y -/
theorem distBd15 (x y:X):radius x ≤ radius y+dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
/-- 用和控制半径 -/
theorem spanLeCard (x y:X):radius (APF.RMA.box x y) ≤ radius x+radius y := by simpa [radius] using distBd x y 0 0
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
end APF.ResGeo.MvPCases
end
end

/- P.M64302 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.MvPCases
end APF.ResGeo.MvPCases
open APF
open APF.ResGeo
open APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
section
namespace APF.ResGeo.MvPCases.toAffPt2
end APF.ResGeo.MvPCases.toAffPt2
open APF.ResGeo.MvPCases.toAffPt2
variable {s:Sc} (h:Arithmetic.Reg.toAffPt2 s)
include h
/-- 将lamE值化为s.lam -/
theorem Arithmetic.Reg.toAffPt2.lamE:(s.lamE:ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 推出0<(Arithmetic.Reg.srMem s)≤1 -/
theorem Arithmetic.Reg.toAffPt2.arPos:0 < (Arithmetic.Reg.srMem s) ∧ (Arithmetic.Reg.srMem s) ≤ 1 := ⟨h.valPos4 2, h.powLeLeOneInvPosLe (Nat.zero_le 2)⟩
/-- 用srMem控制winMass -/
theorem Arithmetic.Reg.toAffPt2.expBd2:winMass (Arithmetic.Reg.srMem s) ≤ (Arithmetic.Reg.srMem s) := by
  obtain ⟨h₀, h₁⟩ := h.arPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end
/-- 用幂控制400*Real.log q -/
def Arithmetic.Reg.MatDer (s:Sc) (q:ℕ):Prop := 400*Real.log q ≤ (Arithmetic.Reg.sumEv s)^2
/-- 化简证整数运算证明coordBd -/
theorem Arithmetic.Reg.coordBd (n:ℕ) (h₀:10 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.Reg.arSubIff n (C₀ := C₀) (by omega),
    Arithmetic.Reg.oneBd31 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
/-- 化简证转换数域证明oneBd15 -/
theorem Arithmetic.Reg.oneBd15 (n:ℕ)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p}
    (T:TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic.Reg.subIff6,
    Arithmetic.Reg.powBdA19 n 0 0 (Arithmetic.Reg.xLeSr2 (n:ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj':(j:ℝ) ≤ n := by exact_mod_cast hj
  calc (j:ℝ)*winMass (Arithmetic.Reg.srMem s) ≤ j*(Arithmetic.Reg.erA s) 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n*(Arithmetic.Reg.erA s) 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Arithmetic.Reg.erA] using hn
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
/-- 选取C满足LocU -/
theorem Arithmetic.Reg.dLeIsRat (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:3*c+10 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 3*c+11 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {q:ℕ} [NeZero q] (W:MSS → ZMod q) (u:A.M.F) (R D:ℝ),
    LocU W → Arithmetic.Reg.MatDer s q → IsRat d u R D → R ≤ s.lam^c → D ≤ s.J →
    ∃ v, IsRat d v (R+s.lam*(Arithmetic.Reg.sumEv s)^2+1) (D+s.lam^C') ∧ radius v ≤ radius u+s.lam*(Arithmetic.Reg.sumEv s)/20+2 ∧
      EvalGtNcard (s.tiA 1) fun p:sm12 C₀ s.J => dist (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)) ≤ 2) := by
  obtain ⟨C₁, hAr2, hF⟩ := Arithmetic.Reg.isRatBd2 hA 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, prodMulDistribHprod⟩ := Arithmetic.Reg.isRatBd hA h₀ (c+2) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C₁+C₂+2, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6,
    hF,
    prodMulDistribHprod,
    Arithmetic.Reg.lamBd 1 (C₁+1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  clear hAddLeAr hAr2 hArBd
  have hH:400*H W ≤ (Arithmetic.Reg.sumEv s)^2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c+2 by omega), show 0 < s.lam*(Arithmetic.Reg.sumEv s)^2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁+1 < C₁+C₂+2 by omega) (show C₂ < C₁+C₂+2 by omega)]
  · have hFW:radius (entF A.toGsGeo W) ≤ (Arithmetic.Reg.sumEv s)/20 :=
      abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq:radius (s.lamE • F) ≤ s.lam*((Arithmetic.Reg.sumEv s)/20+s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v (APF.RMA.box u (s.lamE • F)), spanLeCard u (s.lamE • F), hs.oneBd14 (c+2), hs.lamEqOne]
  · have hred:dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)))
      (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)), hs.oneBd14 (c+2)]
end
end
end
end

/- P.M45267 -/
section
open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace APF.PPM.CeilOneCast
open BinFm FMS RMA APF.ResGeo APF.ResGeo.SubChooseEq
section Limits
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由单调性得A≤x₀.step a -/
theorem aLeStep {A:M.Sub Unit} {x:ℕ → M.F} {x₀:M.F} (hx:Tendsto x atTop (𝓝 x₀)) {ε:ℕ → ℝ}
    (hε:Tendsto ε atTop (𝓝 0)) {a:ℝ} (h: ∀ᶠ n in atTop, RLat.rel A ((x n).step a) ≤ ε n):A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => RLat.aLeB ?_
  obtain ⟨r, hr, rfl⟩: ∃ r > 0, c = a-r := ⟨a-c, sub_pos.2 hc, by ring⟩
  have lim:Tendsto (fun n => ε n+dist (x n) x₀^2/r^2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r^2))
  refine ge_of_tendsto lim (h.mono fun n hn => (RLat.relBd2 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (L2F.relLeDist (x n) x₀ a hr)
/-- 逐点证极限为零 -/
theorem tendstoGtDist7 {z:M.F} (hz: ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R:ℕ => dist (roundedTruncation R z) z) atTop (𝓝 0) := by
  refine (L2F.tendstoGtDist2 z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine L2F.ext (funext fun a => ?_)
  rw [(rangeStep R z).1 a, step15, L2F.stepE, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]
/-- 整数运算证极限为零 -/
theorem tendstoGtIcc (G:SASupp2 M) :
    Tendsto (fun R:ℕ => FMS.rkLeMinpoly (1-G.degMinpoly (Set.Icc (-R:ℤ) R))) atTop (𝓝 0) := by
  have lim:Tendsto (fun R:ℕ => Finset.Icc (-R:ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendstoGtTop14.comp lim).congr fun R => ?_
  refine congrArg (fun e => FMS.rkLeMinpoly (1-e)) (G.fEqG fun i => ?_)
  rw [sum139, G.mul88]
  simp only [Finset.mem_Icc, Set.mem_Icc]
/-- 用FMS.rkLeMinpoly控制RLat.rel -/
theorem relLeSub {u e:M.toSMS.saEnd} {P B:M.Sub Unit} (h: ∀ v ∈ analyticAtE P, e.1 v = v → u.1 v ∈ analyticAtE B) :
    RLat.rel (P.sub3 u:M.Sub Unit) B ≤ FMS.rkLeMinpoly (1-e) := by
  have le:(P ⊓ SMS.Sub.sub18 (1-e) ⊥).sub3 u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have:(1-e).1 (x ()) = 0 := congrFun (SMS.Sub.subIff3.1 hx.2) ()
    exact hALe le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := relLeCard u inf_le_left le
  rw [FMS.rank_bot, sub6 (1-e) P] at this
  linarith [powSucc (smsSubLe (1-e) P), stabEq (1-e)]
end Limits
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)}
/-- 将oneMod8值化为a -/
@[simp] theorem sfEqA (a b c:M.F):oneMod8 a b c ((0:PFC p):OnePoint (PFC p)) = a := by simp [oneMod8]
/-- 将oneMod8值化为b -/
@[simp] theorem sfEqB (a b c:M.F):oneMod8 a b c ((1:PFC p):OnePoint (PFC p)) = b := by simp [oneMod8]
/-- 推出oneMod8 a b c OnePoint.infty=c -/
@[simp] theorem oneEqC (a b c:M.F):oneMod8 a b c OnePoint.infty = c := by simp [oneMod8]
/-- 化简证属于oneMod3 p的判据 -/
theorem sfIff5 {v:OnePoint (PFC p)} :
    v ∈ oneMod3 p ↔ v = (0:PFC p) ∨ v = (1:PFC p) ∨ v = OnePoint.infty := by simp [oneMod3]
/-- 把有限和化为和 -/
theorem sumEqInc (f:OnePoint (PFC p) → ℝ) :
    ∑ v ∈ oneMod3 p, f v = f (0:PFC p)+f (1:PFC p)+f OnePoint.infty := by
  classical
  rw [oneMod3, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
/-- 分类求frobLim的值 -/
theorem sfOnePtEq (T:ComplIsRev M) (t:PFC p) :
    frobLim p (oneMod3 p) (oneMod8 T.x₀ T.x₁ T.x') t = T.valLePow3.saturatedFil.fiber (t, 1) := by
  refine singleLeZeroLeEq p _ _ _ T.valLePow3 ![(0:PFC p), OnePoint.infty, (1:PFC p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [sfIff5]
    tauto
  · fin_cases v <;> simp [Data.degNeEval, ComplIsRev.valLePow3, ComplIsRev.rangeBd, homCoords]
  · fin_cases v <;> simp [ComplIsRev.valLePow3]
/-- 把距离界分成两段 -/
theorem distBd141 (a b c a' b' c':M.F) (s:OnePoint (PFC p)) :
    dist (frobLim p (oneMod3 p) (oneMod8 a b c) s) (frobLim p (oneMod3 p) (oneMod8 a' b' c') s) ≤
      dist a a'+dist b b'+dist c c' := by
  simpa [sumEqInc] using distBd8 p (oneMod3 p) (oneMod8 a b c) (oneMod8 a' b' c') s
/-- 分情形估计阶梯值的上界 -/
theorem stepBd16 {a b c a' b' c':M.F} {α β γ:ℝ} (ha: ∀ r, a.step r ≤ a'.step (r-α))
    (hb: ∀ r, b.step r ≤ b'.step (r-β)) (hc: ∀ r, c.step r ≤ c'.step (r-γ)) (s:OnePoint (PFC p)) (r:ℝ) :
    (frobLim p (oneMod3 p) (oneMod8 a b c) s).step r ≤ (frobLim p (oneMod3 p) (oneMod8 a' b' c') s).step (r-(α+β+γ)) := by
  classical
  let k:OnePoint (PFC p) → ℝ := fun v => if v = (0:PFC p) then α else if v = (1:PFC p) then β else γ
  have sum: ∑ v ∈ oneMod3 p, k v = α+β+γ := by simp [sumEqInc, k]
  rw [← L2F.natAbsEqStep, ← sum, ← natAbs7]
  refine stepBd9 p _ _ _ s (fun v hvAux => ?_) r
  rcases sfIff5.1 hvAux with rfl | rfl | rfl <;> simpa [k]
/-- 证明frobLim与数乘相容 -/
theorem powEqSF (a b c:M.F) (e:ℕ) (t:PFC p) :
    frobLim p (oneMod3 p) (oneMod8 ((p:ℝ≥0)^e • a) ((p:ℝ≥0)^e • b) ((p:ℝ≥0)^e • c)) t =
      (p:ℝ≥0)^e • frobLim p (oneMod3 p) (oneMod8 a b c) (t^p^e:PFC p) := by
  classical
  have nodes:({((0:ZMod p):OnePoint (ZMod p)), ((1:ZMod p):OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (ptEmb p) = oneMod3 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zEqOnePt, eval34, onePtE4, oneMod3]
  have h := pow16 p (oneMod8 a b c) ((Frobenius.ofPerfectRing (PFC p) p).up e t)
    {((0:ZMod p):OnePoint (ZMod p)), ((1:ZMod p):OnePoint (ZMod p)), OnePoint.infty} e
  rw [pNeDeg, Frobenius.sId7, nodes, PerfectInf2.valEqOnePt] at h
  rw [← h]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  rcases sfIff5.1 hvAux with rfl | rfl | rfl <;> simp
variable (G:SASupp2 M) {b:M.F} (int: ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int
/-- 由natAbsEqSub推得tendstoGtLab3 -/
theorem tendstoGtLab3 (t:PFC p) :
    Tendsto (fun R => (lab G b R).valLePow3.saturatedFil.fiber (t, 1)) atTop (𝓝 (frobLim p (oneMod3 p) (oneMod8 (mvP3 G) b (natAbs2 G)) t)) := by
  have lim := ((tendstoGtDist7 (z := mvP3 G) fun a => by rw [mvP53, mvP53, Int.ceil_intCast]).add
    (tendstoGtDist7 int)).add (tendstoGtDist7 (z := natAbs2 G) fun a => by rw [natAbsEqSub, natAbsEqSub, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← sfOnePtEq]
  exact distBd141 ..
/-- 将frobLim值化为saStep u b -/
theorem mvP81 (low: ∀ n, AntiH (fun l:ℤ => b.step l) n (G.instMulIdCard (stab2 (PFC p) (-1) (-1) n))) {t:PFC p}
    (h₀:t ≠ 0) (h₁:t ≠ 1) {u:M.toSMS.saEndˣ} (hu:u.1 = G.instMulIdCard fun H => t⁻¹^H) :
    frobLim p (oneMod3 p) (oneMod8 (mvP3 G) b (natAbs2 G)) t = saStep u b := by
  have natAbsIsNonarchimedean: ∀ l:ℤ, (b.step l).sub3 u.1 ≤ (frobLim p (oneMod3 p) (oneMod8 (mvP3 G) b (natAbs2 G)) t).step l := fun l => by
    refine aLeStep (tendstoGtLab3 G int t) (tendstoGtIcc G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact relLeSub fun v hb hvAux => hu ▸ powLab G low hvAux hR hb h₀ h₁
  refine (L2F.xEqY5 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [stepE6, int]
    exact (natAbsIsNonarchimedean _).trans (L2F.anti _ (Int.le_ceil a))
  · rw [sum12, sumEqInc, sfEqA, sfEqB, oneEqC, add_right_comm, mvPEqZero20, zero_add]
    rw [saStep, FMS.mapF, L2F.msSndEq]
end APF.PPM.CeilOneCast
end
end

/- P.M54925 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo APF.BinFm
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {N:MatMod M} {y:M.F}
/-- 由frobLim构造ceilA -/
def ceilA (N:MatMod M) (y:M.F) (s:OnePoint (PFC p)):M.F := frobLim p (oneMod3 p) (oneMod8 N.up y N.degEv) s
variable (evalIdEqZero2: ∀ a, N.up.rankMes {a} = 0) (fix:ceilA N y (1:PFC p) = y)
include evalIdEqZero2 fix
/-- 用stepBd2推出LocSm2 -/
theorem stepBd2 (j i:ℕ) :
    LocSm2 (N.instMulIdCard fun a => stab2 (PFC p) (-1) (-1) i (coeffMs p j a)) y y (i/(p:ℝ)^j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.exStepStab (Fact.out:p.Prime).ne_zero j
  have compl := fun a => FMS.isComplStep N.topA (evalIdEqZero2 a)
  have nonnegativeLtOne: ∀ l:ℤ, G.valStrictBd2 l = N.degEv.step (-(l/(p:ℝ)^j)) := fun l => by
    refine FMS.aEqB4 ((lt l).trans_le (iSup₂_le fun b hb => N.degEv.anti (le_of_lt hb))) ?_
    linarith [FMS.add64 (compl (l/(p:ℝ)^j)), FMS.add64 (ge l ▸ G.isComplMap l)]
  let S:SubChooseEq.SrCan M := ⟨N.up, N.degEv, y, G, 1/p^j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [nonnegativeLtOne, mul_one_div]⟩
  have fixed: ∀ e, S.DistH (1, 1) ((p:ℝ≥0)^e) := fun e T => by
    have h := CeilOneCast.distBd141 T.x₀ T.x₁ T.x' ((p:ℝ≥0)^e • N.up) ((p:ℝ≥0)^e • y) ((p:ℝ≥0)^e • N.degEv)
      (1:PFC p)
    rwa [CeilOneCast.sfOnePtEq, CeilOneCast.powEqSF, one_pow, show frobLim p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.stepBd2 p rfl evalIdEqZero2 (v := (1, 1)) (by simp) fixed i β
/-- 用stepBd2推出SuccH -/
private theorem sfGe (D:ℕ) {t:(PFC p)ˣ} (ht:t ≠ 1) :
    SuccH ((p:ℝ≥0)^D • ceilA N y ((t:PFC p)^p^D:PFC p)) (sgSub (N.tor p D t)⁻¹ • (p:ℝ≥0)^D • y) 2 := by
  have hp := (Fact.out:p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.exStepStab hp D
  have hΛ:(p:ℝ≥0)^D ≠ 0 := by positivity
  have pos:(0:ℝ) < p^D := by positivity
  have step: ∀ (z:M.F) a, ((p:ℝ≥0)^D • z).step a = z.step (a/p^D) := fun z a => by
    rw [L2F.stepBd hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti: ∀ (z:M.F) {a a':ℝ}, a ≤ a' → z.step (a'/p^D) ≤ z.step (a/p^D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil: ∀ a:ℝ, (⌈a-1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a-1)]
  set b:M.F := ((p:ℝ≥0)^D • y).discretize 1 0 one_pos
  have hStep10: ∀ a, b.step a = y.step (⌈a⌉ / p^D) := fun a => by simp [b, step]
  have low: ∀ n, SubChooseEq.AntiH (fun l:ℤ => b.step l) n (G.instMulIdCard (stab2 (PFC p) (-1) (-1) n)) := fun n l => by
    simp only [hStep10, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact stepBd2 evalIdEqZero2 fix D n _
  have fib:frobLim p (oneMod3 p) (oneMod8 (CeilOneCast.mvP3 G) b (CeilOneCast.natAbs2 G)) (t:PFC p) = saStep (N.tor p D t)⁻¹ b :=
    CeilOneCast.mvP81 G (fun a => by rw [hStep10, hStep10, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.torEqPow, fn, Units.val_inv_eq_inv_val])
  rw [ceilA, ← CeilOneCast.powEqSF]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (CeilOneCast.stepBd16 (a' := CeilOneCast.mvP3 G) (b' := b) (c' := CeilOneCast.natAbs2 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, CeilOneCast.mvP53, ge]
      exact anti _ (ceil r)
    · rw [step, hStep10]
      exact anti _ (ceil r)
    · rw [step, CeilOneCast.natAbsEqSub, lt, sub_zero]
      refine le_iSup₂_of_le (r/p^D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, stepE6, sgEqStep, hStep10, step]
      exact SMS.Sub.monotoneLLe _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((CeilOneCast.stepBd16 (a := CeilOneCast.mvP3 G) (b := b) (c := CeilOneCast.natAbs2 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a-1)).trans (L2F.anti _ (by linarith)))
    · rw [fib, stepE6, sgEqStep, hStep10, step]
      exact SMS.Sub.monotoneLLe _ (anti _ (ceil a))
    · rw [step, CeilOneCast.mvP53, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, hStep10, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, CeilOneCast.natAbsEqSub, lt]
      refine iSup₂_le fun c hc => N.degEv.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]
/-- 用reflA推出SuccH -/
theorem sfTor (D:ℕ) (t:(PFC p)ˣ) :
    SuccH (ceilA N y ((t:PFC p)^p^D:PFC p)) (sgSub (N.tor p D t)⁻¹ • y) (3/(p:ℝ)^D) := by
  have hp := (Fact.out:p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact SuccH.reflA y (by positivity)
  have hΛ:(p:ℝ≥0)^D ≠ 0 := by positivity
  have pos:(0:ℝ) < p^D := by positivity
  have up: ∀ a:ℝ, a*p^D/((p:ℝ≥0)^D:ℝ≥0) = a := fun a => by push_cast; field_simp
  have down: ∀ a:ℝ, a-3/(p:ℝ)^D ≤ (a*p^D-2)/((p:ℝ≥0)^D:ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := sfGe evalIdEqZero2 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a*p^D)
    rw [sgEqStep, L2F.stepBd hΛ, L2F.stepBd hΛ, up] at this
    exact this.trans (SMS.Sub.monotoneLLe _ (y.anti (down a)))
  · have := h₂ (a*p^D)
    rw [sgEqStep, L2F.stepBd hΛ, L2F.stepBd hΛ, up] at this
    exact this.trans (L2F.anti _ (down a))
end APF.PPM
end
end

/- P.M87647 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.CombToNNRealThry
open RMA ResGeo Function
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ} (𝒥:ResGeo.ExpSr W n η Λ)
  {σ:Type} [Fintype σ] [DecidableEq σ] {α γ:σ} {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω δ => E δ ω)
include hE
/-- 归纳时用RMA.cPair控制和 -/
theorem matBd169 {ι:Type} (S:Finset ι) (b:σ × Λ × Fin n → ℝ≥0) (P:ι → σ × Λ × Fin n → ℝ≥0) (h:W.M.F) :
    RMA.cPair h (𝒥.comb E b) + ∑ x ∈ S, RMA.cPair h (𝒥.comb E (P x)) ≤
      RMA.cPair h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.add7 E (P x) _ hE]
    linarith [matBd h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]
/-- 逐项时用RMA.cPair控制积 -/
theorem cardLeMat10 (hNeA:α ≠ γ) {b:σ × Λ × Fin n → ℝ≥0} (hb: ∀ l m, completionE α γ b l m = 0)
    (w:σ × Λ × Fin n → ℝ≥0) (T:Finset (ZMod p)) (s:ZMod p) :
    T.card*natDeg η b w ≤ RMA.cPair (expMemC T (fun v => 𝒥.comb (evNIdl E α γ v) w) s) (𝒥.comb (evNIdl E α γ s) b) := by
  have const: ∀ t, 𝒥.comb (evNIdl E α γ t) b = 𝒥.comb E b := fun t =>
    comb7 hE hNeA 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (matBd62 T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, matE95 𝒥 (zInfty hE hNeA v), sumCommEq]
/-- 由completion2推得sumEqCard -/
theorem sumEqCard (hNeA:α ≠ γ) (hK:𝒥.SmMod2) (hη:0 < η) (existsCongr:η < 1/4) {L:ℝ}
    (hl: ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L) {b w:σ × Λ × Fin n → ℝ≥0} (hb: ∀ l m, completionE α γ b l m = 0)
    {c:Fin n → ℝ≥0} (hc: ∀ j, c j ≤ 1)
    (hw:w = b + ∑ x:Λ × Fin n, c x.2 • (lo η x.1).toNNReal • exMatTr α γ x.1 x.2)
    {T:Finset (ZMod p)} (hT:2*T.card+8 ≤ p) (s:ZMod p) :
    let h := expMemC T (fun v => 𝒥.comb (evNIdl E α γ v) w) s
    T.card*natDeg η w w-(∑ j, c j:ℝ)*((1+η) * ∑ x ∈ Λ, lo η x^2*winMass η) -
      Λ.card*n*(2*(T.card*(2+2*n)*L^2+RMA.radius h*L)/p) ≤
      RMA.cPair h (𝒥.comb (evNIdl E α γ s) w) := by
  intro h
  set P := fun x:Λ × Fin n => c x.2 • (lo η x.1).toNNReal • exMatTr α γ x.1 x.2
  have parts: ∀ x, T.card*natDeg η (P x) w-c x.2*((1+η)*(lo η x.1^2*winMass η)) -
      2*(T.card*(2+2*n)*L^2+RMA.radius h*L)/p ≤ RMA.cPair h (𝒥.comb (evNIdl E α γ s) (P x)) := by
    intro x
    have split:P x+(b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have sumSm2: ∀ l m, completionE α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2:ℝ)*((lo η y.1).toNNReal*if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [completion2, hb, completion5, P, completion6, completionIdL hNeA, zero_add]
    have := toNNRealComb 𝒥 hE hNeA hK hη existsCongr x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [sumSm2]; positivity)
      (by
        rw [sumSm2]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) => parts x
  have norm:natDeg η w w = natDeg η b w + ∑ x, natDeg η (P x) w := by
    nth_rw 1 [hw]
    rw [add136, sum171]
  have deg: ∑ x:Λ × Fin n, (c x.2:ℝ)*((1+η)*(lo η x.1^2*winMass η)) =
      (∑ j, c j:ℝ)*((1+η) * ∑ x ∈ Λ, lo η x^2*winMass η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have hcoordEach := matBd169 𝒥 (zInfty hE hNeA s) Finset.univ b P h
  rw [← hw] at hcoordEach
  have := cardLeMat10 𝒥 hE hNeA hb w T s
  rw [norm, mul_add]
  linarith
/-- 逐项时用和式控制半径 -/
theorem combLeCard (hη:0 < η) (existsCongr:η < 1/4) {L:ℝ} (hl: ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L)
    (a:σ × Fin n → ℝ≥0):RMA.radius (𝒥.comb E (cardBd η Λ a)) ≤ n*((∑ q, a q:ℝ)*(Λ.card*L)) := by
  refine (combLeSum 𝒥 hE (valNonneg31 hη existsCongr) (oneBd72 hη existsCongr) _).trans ?_
  gcongr
  have cardLI: ∑ l:Λ, lo η l ≤ Λ.card*L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (mulLeNonnegLeftLe hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cardLI (by positivity))
  simp only [Fintype.sum_prod_type, cardBd, NNReal.coe_mul, toNNRealId13 existsCongr fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
omit hE
/-- 改写得0≤Λ.card*L -/
theorem cardNonneg (hη:0 < η) (existsCongr:η < 1/4) {L:ℝ} (hl: ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L) :
    0 ≤ Λ.card*L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (valPos9 existsCongr (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (mulLeNonnegLeftLe hη (hl x hx).1).trans (hl x hx).2
/-- 以乘2的积约束乘m的积 -/
theorem numNonneg {n k m p:ℕ} {S H L:ℝ} (hS:0 ≤ S) (hLogLeL:0 ≤ m*L) (hH:H ≤ k*(n*(S*(m*L)))) :
    m*n*(2*(k*(2+2*n)*L^2+H*L)/p) ≤
      2*n*k*(2+2*n+n*S)*(m+1)^2*L^2/p := by
  have hm:(0:ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2*n*(k*(2+2*n)*m*L^2+H*(m*L)) := by ring
    _ ≤ 2*n*(k*(2+2*n)*m*L^2+k*(n*(S*(m*L)))*(m*L)) := by gcongr
    _ = 2*n*k*((2+2*n)*m+n*S*m^2)*L^2 := by ring
    _ ≤ 2*n*k*((2+2*n)*(m+1)^2+n*S*(m+1)^2)*L^2 := by
      gcongr <;> nlinarith
    _ = _ := by ring
end APF.Ultralimits.CombToNNRealThry
end
end

/- P.M41727 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
/-- 规定sm6的归纳类型 -/
inductive sm6 (α:Type)
  | atom (a:α)
  | sup (x y:sm6 α)
  | inf (x y:sm6 α)
namespace sm6
variable {α β γ:Type}
/-- 为sm6 α给出Max -/
instance:Max (sm6 α) := ⟨sup⟩
/-- 为sm6 α给出Min -/
instance:Min (sm6 α) := ⟨inf⟩
/-- 逐分支定义eval -/
def eval {L:Type*} [Lattice L] (f:α → L):sm6 α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
/-- 逐分支定义accCard -/
def accCard (f:α → sm6 β):sm6 α → sm6 β
  | atom a => f a
  | sup x y => sup (x.accCard f) (y.accCard f)
  | inf x y => inf (x.accCard f) (y.accCard f)
/-- 将atom (f a)代入x.accCard -/
def map (f:α → β) (x:sm6 α):sm6 β := x.accCard fun a => atom (f a)
/-- 逐分支定义ForAllA -/
def ForAllA (q:α → Prop):sm6 α → Prop
  | atom a => q a
  | sup x y => x.ForAllA q ∧ y.ForAllA q
  | inf x y => x.ForAllA q ∧ y.ForAllA q
/-- 取sm45为l.foldr sup x₀ -/
def sm45 (x₀:sm6 α) (l:List (sm6 α)):sm6 α := l.foldr sup x₀
/-- 取sm118为l.foldr inf x₀ -/
def sm118 (x₀:sm6 α) (l:List (sm6 α)):sm6 α := l.foldr inf x₀
section ihA4
variable {L:Type*} [Lattice L] (f:α → L)
/-- 按定义得(atom a).eval f=f a -/
@[simp] theorem atomE (a:α):(atom a).eval f = f a := rfl
/-- 按定义，把求值化为并 -/
@[simp] theorem eval23 (x y:sm6 α):(x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
/-- 按定义，把求值化为交 -/
@[simp] theorem eval20 (x y:sm6 α):(x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
/-- 按定义得(atom a).ForAllA q↔q a -/
@[simp] theorem atomIff (q:α → Prop) (a:α):(atom a).ForAllA q ↔ q a := Iff.rfl
/-- 按定义得(atom a).accCard g=g a -/
@[simp] theorem atomE2 (g:α → sm6 β) (a:α):(atom a).accCard g = g a := rfl
/-- 按定义，把accCard化为并 -/
@[simp] theorem accCard3 (g:α → sm6 β) (x y:sm6 α):(x ⊔ y).accCard g = x.accCard g ⊔ y.accCard g := rfl
/-- 按定义，把accCard化为交 -/
@[simp] theorem accCardE2 (g:α → sm6 β) (x y:sm6 α):(x ⊓ y).accCard g = x.accCard g ⊓ y.accCard g := rfl
/-- 归纳，将求值写作x.eval值 -/
theorem evalId8 (h:β → L) (g:α → sm6 β) (x:sm6 α):(x.accCard g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
/-- 推出(x.map g).eval h=x.eval (h∘g) -/
theorem eval17 (h:β → L) (g:α → β) (x:sm6 α):(x.map g).eval h = x.eval (h ∘ g) := evalId8 h _ x
/-- 归纳，将accCard写作x.accCard值 -/
theorem accCardE (g:α → sm6 β) (h:β → sm6 γ) (x:sm6 α):(x.accCard g).accCard h = x.accCard fun a => (g a).accCard h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
/-- 对x归纳得x.ForAllA q' -/
theorem ForAllA.mono {q q':α → Prop} (h: ∀ a, q a → q' a) {x:sm6 α} (hx:x.ForAllA q):x.ForAllA q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
/-- 对x归纳得(x.accCard g).ForAllA q' -/
theorem ForAllA.accCard {q:α → Prop} {q':β → Prop} {g:α → sm6 β} (h: ∀ a, q a → (g a).ForAllA q') {x:sm6 α}
    (hx:x.ForAllA q):(x.accCard g).ForAllA q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
/-- 用x₀.ForAllA刻画ForAllA -/
theorem forAllD (q:α → Prop) (x₀:sm6 α) (l:List (sm6 α)):(sm45 x₀ l).ForAllA q ↔ x₀.ForAllA q ∧ ∀ x ∈ l, x.ForAllA q := by
  induction l with
  | nil => simp [sm45]
  | cons y l ih => simp only [sm45, List.foldr_cons, ForAllA, List.forall_mem_cons] at ih ⊢; tauto
/-- 用x₀.ForAllA刻画ForAllA -/
theorem smIffAll (q:α → Prop) (x₀:sm6 α) (l:List (sm6 α)):(sm118 x₀ l).ForAllA q ↔ x₀.ForAllA q ∧ ∀ x ∈ l, x.ForAllA q := by
  induction l with
  | nil => simp [sm118]
  | cons y l ih => simp only [sm118, List.foldr_cons, ForAllA, List.forall_mem_cons] at ih ⊢; tauto
/-- 用x₀.eval刻画求值 -/
theorem smIffEval {x₀:sm6 α} {l:List (sm6 α)} {b:L} :
    (sm45 x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [sm45]
  | cons y l ih => simp only [sm45, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
/-- 对l归纳证b的等价判据 -/
theorem smIffEval2 {x₀:sm6 α} {l:List (sm6 α)} {b:L} :
    b ≤ (sm118 x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [sm118]
  | cons y l ih => simp only [sm118, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
/-- 对l归纳，把accCard化为sm45 -/
theorem smId34 (g:α → sm6 β) (x₀:sm6 α) (l:List (sm6 α)) :
    (sm45 x₀ l).accCard g = sm45 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
end ihA4
end sm6
/-- 取Pt为Fin 7→A -/
abbrev Pt (A:Type) := Fin 7 → A
/-- UFRep含A及ε -/
structure UFRep where
  A:ℝ
  ε:ℝ
  cartanMatrixPosDef:0 < A
  ε_pos:0 < ε
namespace UFRep
variable (s:UFRep) (n:ℕ) {V:Type} [Zero V]
/-- 取N为s.ε/s.A -/
def N:ℝ := s.ε/s.A
/-- 一般位置中s.N为正 -/
theorem valPos7:0 < s.N := div_pos s.ε_pos s.cartanMatrixPosDef
end UFRep
end APF.PPM
end
end

/- P.M57832 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 用向量定义sig -/
def sig {A:Type} [CommRing A] (v:Fin 3) (e:ℕ) (z:Fin 3 → A):Pt A :=
  ![![z 1^e*z 2, z 0, z 1^e*z 2-z 0] v, ![z 0, z 1^e*z 2, z 0] v, 0, 0, z 1, z 2, z 1]
end APF.PPM
end
end

/- P.M52671 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
/-- 逐分支定义saMvP2 -/
def saMvP2 {α:Type}:sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => saMvP2 x+saMvP2 y
  | .inf x y => saMvP2 x+saMvP2 y
/-- x.map f换成x不改变saMvP2 -/
theorem atomSupEq {α β:Type} (f:α → β) (x:sm6 α):saMvP2 (x.map f) = saMvP2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'
variable {L L':Type} [CRL L] [CRL L'] {O M:L} {f:L → L'} {c e:ℝ} {α:Type} {s:α → L} {b:α → L'}
/-- 对x归纳得1≤saMvP2 x -/
theorem oneBd17 (x:sm6 α):1 ≤ saMvP2 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)
end APF.PPM.WittGeo
end
end

/- P.M56484 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 用对数定义intHt -/
def intHt (x:ℤ):ℝ := Real.log (max 1 |(x:ℝ)|)
/-- 规定IhCases的归纳类型 -/
inductive IhCases (ι V:Type)
  | t (z:V) (T:Finset ι) (θ:ℝ)
  | c (ω:ι → ℝ≥0) (γ:ℝ)
namespace IhCases
variable {ι V:Type}
/-- 逐分支定义SrLam -/
def SrLam (k:ℕ):IhCases ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1/2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
/-- 逐分支定义saA -/
def saA (A:Set V):IhCases ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end IhCases
section
variable {ι V:Type} [Fintype ι] [DecidableEq ι] (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) (N:ℝ) (y:V → ι → ℤ)
end
/-- MatAct含ϖ及g -/
structure MatAct (ι V:Type) where
  ϖ:ι
  g:ℝ
  P:sm6 (IhCases ι V)
/-- SmRules含z及T -/
structure SmRules (ι V:Type) where
  z:V
  T:Finset ι
  θ:ℝ
  ω:ι → ℝ≥0
  γ:ℝ
  pl:List (MatAct ι V)
/-- 定义S -/
def SmRules.S {ι V:Type} (r:SmRules ι V):sm6 (IhCases ι V) := .atom (.t r.z r.T r.θ)
/-- 定义K -/
def SmRules.K {ι V:Type} (o:V) (r:SmRules ι V):sm6 (IhCases ι V) :=
  .sm45 (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g+r.θ)))
/-- FinRules含ι及V -/
structure FinRules:Type 1 where
  ι:Type
  V:Type
  [fin:Fintype ι]
  [dec:DecidableEq ι]
  k:ℕ
  n:ℕ
  dep:ι → ℕ
  τ:ι → ℝ≥0
  o:V
  small:Set V
  rules:List (SmRules ι V)
/-- 定义gi294x63x0 -/
instance gi294x63x0:projectionType101 @FinRules.fin := @FinRules.fin
/-- 定义gi294x63x1 -/
instance gi294x63x1:projectionType101 @FinRules.dec := @FinRules.dec
namespace FinRules
variable (T:FinRules)
/-- 要求ArBd含基数及ne -/
structure ArBd:Prop where
  card:Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne:Nonempty T.ι
  dep: ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau: ∀ l, 2/(T.k:ℝ) ≤ T.τ l ∧ (T.τ l:ℝ) ≤ 2-1/T.k
  zero:T.o ∈ T.small
  size:(T.rules.map fun r => PPM.WittGeo.saMvP2 (r.K T.o)).sum ≤ T.k
  rule: ∀ r ∈ T.rules, r.S.ForAllA (IhCases.SrLam T.k) ∧ (r.K T.o).ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
end FinRules
section
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] {ι κ φ:Type} (n k:ℕ)
/-- 用映射定义sm15 -/
def sm15 (r:Pt p κ (psIdl K fun _:ι => n)):Submodule K (psIdl K fun _:ι => n) :=
  (smDep3 p (fun _:κ => n) K 1 1 ⊓ smDep p (fun _:κ => n) K 1 k).map (ev K (fun _:κ => n) r).toLinearMap
/-- 逐分支定义null -/
def null (r:Pt p κ (psIdl K fun _:ι => n)) (τ:ι → ℝ) (γ:ℕ → ℝ) (U:ℕ → φ → psIdl K fun _:ι => n) :
    ℕ → Submodule K (psIdl K fun _:ι => n)
  | 0 => ⊥
  | j+1 => null r τ γ U j ⊔ smDep p _ K 1 k ⊓ smDep p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ sm15 p K n k r ⊔ null r τ γ U j)*smDep p _ K 1 k
end
/-- 验证积满足F.totalDegree -/
def CharZeroH {ι:Type} (k Q:ℕ) (J:ℝ) (F:MvPolynomial ι ℤ):Prop := F.totalDegree ≤ k ∧ ∀ a, Q*intHt (F.coeff a) ≤ J
/-- 要求存在p满足各项条件 -/
def IntegerPrimeVanishingCriterion (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q:ℕ):Prop :=
  ∀ (J:ℝ) (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (g:ℕ → φ → ℕ) (τ:ι → ℝ)
    (γ:ℕ → ℝ) (M:ℤ), J₀ ≤ J → (∀ l, intHt (z l) ≤ τ l*J ∧ τ l ≤ 1/4) →
    (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intHt (eval z (u j f)) ≤ J/4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j+1/k ≤ ∑ f, g j f*(intHt (eval z (u j f))/J)) →
    M ≠ 0 → intHt M ≤ k*J →
    ∃ (p:ℕ) (_:Fact p.Prime), ¬ (p:ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))^g j f) s,
        ev (ResGeo.PFC p) (fun _:ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0
end Arithmetic
end
end
end

/- P.M38138 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
section tightA
variable {ι:Type} (dep:ι → ℕ)
/-- 取InrD为PPM.WCP.inrE dep -/
abbrev InrD:Type := PPM.WCP.inrE dep
/-- 取submatId为β.1.1 -/
def InrD.submatId {dep:ι → ℕ} (β:InrD dep):ι := β.1.1
/-- 取matDep为β.1.2 -/
def InrD.matDep {dep:ι → ℕ} (β:InrD dep):ℕ := β.1.2
/-- 取mat2为InrD dep×Bool -/
abbrev mat2:Type := InrD dep × Bool
/-- 逐分支定义rkE -/
def rkE {A M:Type} [SMul A M] [Add M] (y:ι → A) (E:mat2 dep → M):mat2 dep → M
  | (β, false) => E (β, false)+y (InrD.submatId β) • E (β, true)
  | (β, true) => E (β, true)
/-- 按条件分段定义wt -/
def wt {n:ℕ} (s t:InrD dep → ℝ≥0):mat2 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2:ℕ) = InrD.matDep q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
open Classical in
/-- 用基数定义sgEval -/
def sgEval [Fintype ι] (T:Finset ι):ℕ := (Finset.univ.filter fun β:InrD dep => InrD.submatId β ∈ T).card
/-- DepTight含y及s -/
structure DepTight (V:Type) where
  y:V
  s:InrD dep → ℝ≥0
  t:InrD dep → ℝ≥0
  β:ℝ
variable {dep}
/-- 以f x.y为首项构造map -/
def DepTight.map {V V':Type} (f:V → V') (x:DepTight dep V):DepTight dep V' := ⟨f x.y, x.s, x.t, x.β⟩
/-- 用阶梯值定义prodGt2 -/
def prodGt2 [Fintype ι] [DecidableEq ι] {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p}
    {n:ℕ} (ζ:Ultralimits.BotCases W n) (E:mat2 dep → ResGeo.MSS → ZMod (p^n)) (σ:ℝ)
    (x:DepTight dep (ι → ZMod (p^n))):W.M.Sub Unit :=
  (ζ (rkE dep x.y E) (wt dep x.s x.t)).step (x.β*σ)
/-- 逐分支定义ptA -/
def ptA {V V':Type} (f:V → V'):IhCases ι V → IhCases ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
namespace UFRep
variable (dep) (s:UFRep) [Fintype ι] [DecidableEq ι] {V:Type} [Zero V]
/-- 以0为首项构造intE -/
def intE (β:InrD dep) (α:ℝ):DepTight dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
/-- 以0为首项构造evRange -/
def evRange (ω:ι → ℝ≥0) (γ:ℝ):DepTight dep V := ⟨0, 0, fun β => ω (InrD.submatId β), γ*s.N⟩
/-- 以z为首项构造opTgt -/
def opTgt (z:V) (T:Finset ι) (θ:ℝ):DepTight dep V :=
  ⟨z, fun β => if InrD.submatId β ∈ T then 1 else 0, 0, sgEval dep T*s.A-θ*s.N⟩
/-- 用交定义dep7 -/
def dep7 (β:InrD dep):sm6 (DepTight dep V) := .atom (intE dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
/-- 逐分支定义M -/
def M:sm6 (DepTight dep V) :=
  match (Finset.univ:Finset (InrD dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .sm118 (dep7 dep s β) (l.map (dep7 dep s))
/-- 用交定义psIdl -/
def psIdl:sm6 (DepTight dep V) :=
  M dep s ⊓ .sm45 (.atom (evRange dep s 1 1)) ((Finset.univ:Finset (InrD dep)).toList.map fun β =>
    .atom (intE dep β (s.A+s.ε*s.N)))
/-- 逐分支定义S -/
def S:IhCases ι V → sm6 (DepTight dep V)
  | .t z T θ => (M dep s ⊓ .atom (opTgt dep s z T θ)) ⊔ psIdl dep s
  | .c ω γ => (M dep s ⊓ .atom (evRange dep s ω γ)) ⊔ psIdl dep s
end UFRep
end tightA
section Mod
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime] [NeZero p]
  {W:ResGeo.ResGG p} {n:ℕ}
/-- 用求值定义sub4 -/
def sub4 (s:UFRep) (ζ:Ultralimits.BotCases W n) (E:mat2 dep → ResGeo.MSS → ZMod (p^n)) (σ:ℝ)
    {V:Type} (y:V → ι → ℤ) (x:sm6 (IhCases ι V)):W.M.Sub Unit :=
  (x.accCard fun a => UFRep.S dep s (ptA (fun v l => ((y v l:ℤ):ZMod (p^n))) a)).eval
    (prodGt2 ζ E σ)
end Mod
end Arithmetic.G
end
end

/- P.M09776 -/
section
namespace ExpBd
open MvPolynomial
/-- 用Real.exp A控制绝对值 -/
theorem expBd17 {x:ℤ} {A:ℝ} (h:Arithmetic.intHt x ≤ A): |(x:ℝ)| ≤ Real.exp A :=
  (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
end ExpBd
end

/- P.M14468 -/
section
namespace ExpBd.DepZM
open Arithmetic
/-- 线性组合得a≤(t-1/R)*J -/
theorem aLeMul5 {a τ t e R J:ℝ} (hJA:0 ≤ J) (ha:a ≤ τ*J)
    (ht:τ+e ≤ t) (he:1/R ≤ e) :
    a ≤ (t-1/R)*J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) hJA)
/-- 线性组合得a≤(t-1/R)*J -/
theorem aLeMul2 {a t R J:ℝ} (ht:t = 1) (hJA:0 ≤ J) (ha:a ≤ J/4)
    (hR:24 ≤ R) :
    a ≤ (t-1/R)*J := by
  subst ht
  have h1:1/R ≤ 3/4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hJA]
/-- 线性组合得2*a≤(t-1/R)*J -/
theorem mulBd173 {a t R J:ℝ} (ht:t = 1) (hJA:0 ≤ J)
    (ha:a ≤ J/4) (hR:24 ≤ R) :
    2*a ≤ (t-1/R)*J := by
  subst ht
  have h1:1/R ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hJA]
/-- 化简得Q*Arithmetic.intHt 0≤J -/
theorem arLeJ {Q J:ℝ} (hJA:0 ≤ J):Q*Arithmetic.intHt 0 ≤ J := by
  rwa [show Arithmetic.intHt 0 = 0 by simp [Arithmetic.intHt], mul_zero]
/-- 多项式估算得Q*a≤J -/
theorem mulLeJ6 {a L Q R J e:ℝ} (hQ:0 ≤ Q) (ha:a ≤ L) (hL:L+2 ≤ e*R)
    (he:e ≤ 1/12) (hR:0 < R) (hJA:(Q+1)*R ≤ J):Q*a ≤ J := by
  have h1:L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]
/-- 线性组合得Q*a≤J -/
theorem mulLeJ2 {a L Q Q' R J e:ℝ} (hQ:0 ≤ Q) (ha:a ≤ J/Q'+L)
    (hQ':(Q+1)*R ≤ Q') (hR:24 ≤ R) (hL:L+2 ≤ e*R) (he:e ≤ 1/12)
    (hJA:(Q+1)*R ≤ J):Q*a ≤ J := by
  have hIdealEqPosOfNeZero:0 < R := by linarith
  have hJ0Aux:0 ≤ J := by nlinarith
  have hLtOfLtOfLe12:0 < Q' := by nlinarith
  have h1:Q*(J/Q') ≤ J/R := by
    rw [mul_div_assoc', div_le_div_iff₀ hLtOfLtOfLe12 hIdealEqPosOfNeZero]
    nlinarith [mul_le_mul_of_nonneg_left hQ' hJ0Aux]
  have h2:J/R ≤ J/24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3:L ≤ R/12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]
/-- 用积控制Arithmetic.intHt -/
theorem arLeLog6 (k:ℕ) {a B:ℕ} (h:a ≤ B) :
    Arithmetic.intHt (a:ℤ) ≤ (k+1:ℝ)*Real.log ((B+2)*(k+1)) := by
  have hALeB:(a:ℝ) ≤ B := by exact_mod_cast h
  have h1:(1:ℝ) ≤ ((B:ℝ)+2)*(k+1) := by
    nlinarith [(B.cast_nonneg:(0:ℝ) ≤ B), (k.cast_nonneg:(0:ℝ) ≤ k)]
  have hmax:max 1 |((a:ℤ):ℝ)| ≤ ((B:ℝ)+2)*(k+1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg:(0:ℝ) ≤ k)]
  have h2:Arithmetic.intHt (a:ℤ) ≤ Real.log (((B:ℝ)+2)*(k+1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg:(0:ℝ) ≤ k)]
end ExpBd.DepZM
end

/- P.M01690 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 取depA为n -/
abbrev depA (d n:ℕ):Fin d → ℕ := fun _ => n
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (m:ℕ)
/-- 用向量定义sigA -/
def sigA (v:Fin 3) (e:ℕ):Pt p (Fin 2) (psIdl K (depA 3 (m+1))) :=
  ![sig v e (aevalId p (depA 3 (m+1)) K) 0, sig v e (aevalId p (depA 3 (m+1)) K) 1]
/-- 以(1为首项构造succPos -/
def succPos:inrE (depA 3 (m+1)) := ⟨(1, 0), Nat.succ_pos m⟩
/-- 构造子模sm101 -/
def sm101 (s:ℝ):Submodule K (psIdl K (depA 3 (m+1))) := restrictSupport K {a | s ≤ (a (succPos m):ℝ)/(p:ℝ)^m}
/-- 用下确界定义sm122 -/
def sm122 (v:Fin 3) (e:ℕ) (g:ℝ):Submodule K (psIdl K (depA 2 (m+1))) :=
  ⨅ I:ProjH (depA 2 (m+1)), (sm101 p K m (g-(e+m+1)*idlEqP p 1 I)).comap
    ((ev K _ (sigA p K m v e)).toLinearMap ∘ₗ D p K I)
/-- 用交定义sm14 -/
def sm14 (r:ℕ) (l T s:ℝ):Submodule K (psIdl K (depA 2 (m+1))) :=
  (⨅ i:Fin 2, smDep p _ K (valLtOne2 {i}) (T*(l+s))) ⊓
    ⨅ (v:Fin 3) (e:ℕ) (_:1 ≤ e) (_:e ≤ r), sm122 p K m v e (T*((e-1)*l-s*e))
/-- 取所给向量张成的子模 -/
def sm123 (r:ℕ) (l T s δ:ℝ):Submodule K (psIdl K (depA 2 (m+1))) :=
  Submodule.span K {x | ∃ P ∈ sm14 p K m r l T s, ∃ A ∈ smDep p _ K 1 δ, x = P*A}
variable {p K m} {r:ℕ} {l T T' s s' δ δ':ℝ} {P P':psIdl K (depA 2 (m+1))}
/-- 化简证属于sm122的判据 -/
theorem smIffSig {v:Fin 3} {e:ℕ} {g:ℝ}:P ∈ sm122 p K m v e g ↔
    ∀ I, ev K _ (sigA p K m v e) (D p K I P) ∈ sm101 p K m (g-(e+m+1)*idlEqP p 1 I) := by
  simp [sm122, Submodule.mem_iInf]
/-- 化简证属于sm14的判据 -/
theorem pMemSm:P ∈ sm14 p K m r l T s ↔ (∀ i:Fin 2, P ∈ smDep p _ K (valLtOne2 {i}) (T*(l+s))) ∧
    ∀ (v:Fin 3) (e:ℕ), 1 ≤ e → e ≤ r → P ∈ sm122 p K m v e (T*((e-1)*l-s*e)) := by
  simp [sm14, Submodule.mem_iInf]
omit [Fact p.Prime] in
/-- 按定义证属于sm101的判据 -/
private theorem smIffSupp {Q:psIdl K (depA 3 (m+1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m):ℝ)/(p:ℝ)^m := Iff.rfl
omit [Fact p.Prime] in
/-- 推出Q∈sm101 p K m s' -/
private theorem qMemSm {Q:psIdl K (depA 3 (m+1))} (h:Q ∈ sm101 p K m s) (hs:s' ≤ s) :
    Q ∈ sm101 p K m s' :=
  smIffSupp.2 fun a ha => hs.trans (smIffSupp.1 h a ha)
/-- 逐项证D p K I P属于sm122 -/
theorem smMem31 {v:Fin 3} {e:ℕ} {g:ℝ} (h:P ∈ sm122 p K m v e g) (I:ProjH (depA 2 (m+1))) :
    D p K I P ∈ sm122 p K m v e (g-(e+m+1)*idlEqP p 1 I) := by
  refine smIffSig.2 fun J => ?_
  rw [← mul_apply_eq_comp, mulEqDep, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (qMemSm (smIffSig.1 h L) (le_of_eq ?_))
  have htwAux:domDeg p L = domDeg p J+domDeg p I := by simpa using hL
  have hdegAux:idlEqP p 1 L = idlEqP p 1 J+idlEqP p 1 I := by
    simp only [depE, htwAux, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hdegAux]; ring
end APF.PPM.WCP
end
end

/- P.M34780 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {m:ℕ}
/-- 用向量定义mat227 -/
def mat227 (A:Type) [CommRing A]:Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]
/-- 用向量定义fldE -/
def fldE (A:Type) [CommRing A]:Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]
/-- 用外延性得mat227 A v*fldE A v=1 -/
theorem matEqOne39 (A:Type) [CommRing A] (v:Fin 3):mat227 A v*fldE A v = 1 := by
  fin_cases v
  · simp [mat227, fldE]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mat227, fldE]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mat227, fldE]
/-- 逐点，把WVD.arActA化为向量 -/
theorem arEqSub {S:Type} [CommRing S] [Algebra K S] (v:Fin 3) (a b:WittVector p S) :
    WVD.arActA (mat227 (WittVector p K) v) ![a, b] = ![![a, b, a-b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [mat227, WVD.arActA, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
/-- 逐点，把映射化为WVD.arActA -/
theorem sigEqAct {S:Type} [CommRing S] [Algebra K S] (φ:psIdl K (depA 3 (m+1)) →+* S) (v:Fin 3) (e:ℕ) :
    Pt.map φ (sigA p K m v e) = WVD.arActA (mat227 (WittVector p K) v)
      ![Pt.map φ (aevalId p _ K) 1^e*Pt.map φ (aevalId p _ K) 2, Pt.map φ (aevalId p _ K) 0] := by
  rw [arEqSub]
  funext i
  fin_cases v <;> fin_cases i <;> simp [sigA, sig, Pt.map]
/-- 清分母，将idlEqP化为商 -/
theorem sum14 {d:ℕ} (I:ProjH (depA d (m+1))):idlEqP p 1 I = (wt p I:ℝ)/(p:ℝ)^m := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  simp only [idlEqP, wt, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp
end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M95527 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
namespace LtA
variable {r:ℕ}
end LtA
/-- 要求存在h满足有界条件 -/
def IsDomIsUnit (s l m κ:ℕ):Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [Infinite K] [CharP K p] (r:ℕ), r < p → κ < p →
    ∃ (h:MvPolynomial (Fin 2) K) (δ:ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ sm123 p K m r l (8*(m+1)^2:ℕ) s δ
section Field
variable {F:Type} [Field F] [NumberField F]
end Field
end Arithmetic.modularCard
end
end
end

/- P.M59609 -/
section
section
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
variable {F:Type} [Field F] [NumberField F]
/-- 二元型值中有0≤intHt x -/
theorem valNonneg15 (x:ℤ):0 ≤ intHt x := Real.log_nonneg (le_max_left _ _)
end Arithmetic.modularCard
end
end
end

/- P.M98778 -/
section
section
namespace Arithmetic
open modularCard
/-- 验证二元型值的IsDomIsUnit -/
def MvPMonic (s:ℕ) (memSupportIffCoeffSum kf:ℕ → ℕ):Prop := ∀ l, IsDomIsUnit s l (memSupportIffCoeffSum l) (kf l)
/-- 构造mono的见证 -/
theorem IntegerPrimeVanishingCriterion.mono {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁:ℕ}
    (h:IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q) (hJA:J₀ ≤ J₁) (hQ:Q ≤ Q₁):IntegerPrimeVanishingCriterion ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6Aux
  have castNonnegDivNonneg: ∀ {f:MvPolynomial ι ℤ}, CharZeroH k Q₁ J f → CharZeroH k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (valNonneg15 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJA).trans h1) h2 (fun i => ⟨castNonnegDivNonneg (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨castNonnegDivNonneg ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6Aux
end Arithmetic
end
end

/- P.M18430 -/
section
namespace Arithmetic.WittVan
/-- 用积定义fac5 -/
def fac5 (r m N:ℕ):ℕ := (r*(m+1)+2)*N*(r*m).factorial*(N+1)^(r*m)
/-- 用积定义arIneq -/
def arIneq (d n M:ℕ):ℕ := (n-1).factorial*(2*n*d*M+1)^n
end Arithmetic.WittVan
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求Q=0 -/
def PrIsCl3 (d:ℕ):Prop :=
  ∀ (n M p:ℕ) [Fact p.Prime], arIneq d n M < p → ∀ (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (θ:ℝ)
    (Q:psIdl K (depA d n)), 0 < θ → Q ∈ smDep p _ K 1 (M*θ) →
    (∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arIneq d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0
/-- 要求Q属于smDep4 -/
def PrIsCl (B:ℕ → ℕ → ℕ → ℕ):Prop :=
  ∀ (d n M:ℕ) (p:ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ)
      (Ξ:ι → MvPolynomial (Fin d) ℤ) (e₀:ℕ) (T:Finset ι) (N θ θ':ℝ) (Q:psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀*N ≤ M*θ → Q ∈ smDep p dep K 1 N →
      (∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ'+θ)) →
      ∀ z:Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 要求存在h满足有界条件 -/
def FacMvP (p:ℕ) [Fact p.Prime] (K:Type) [Field K]:Prop :=
  ∀ (r m N:ℕ) (Q:psIdl K (depA r (m+1))) (γ:ℝ), 1 ≤ N → fac5 r m N < p → Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ N →
    ∃ (h:MvPolynomial (Fin r) K) (δ:ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ fac5 r m N ∧
      grpOver p _ K h ∈ idealDep p (2*(r*m)+1+r) Q
/-- 要求FacMvP p K -/
def MvPIsHom:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p], FacMvP p K
end Arithmetic.WittVan
end
end

/- P.M00775 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求u∈S -/
def ElimInrH {r n:ℕ} (S:Set (inrE (depA r n))):Prop :=
  ∀ v ∈ S, ∀ u:inrE (depA r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S
/-- 要求存在R满足各项条件 -/
def SuppCond {K:Type} [Field K] {r n:ℕ} (J:Ideal (psIdl K (depA r n))) (S:Set (inrE (depA r n))):Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S
/-- 要求D p K I F∈q -/
def Ar40 (p:ℕ) [Fact p.Prime] {K:Type} [Field K] {r n:ℕ} (q:Ideal (psIdl K (depA r n))) (θ:ℝ)
    (F:psIdl K (depA r n)):Prop := ∀ I, idlEqP p 1 I ≤ θ → D p K I F ∈ q
/-- 要求D p K I F∈supported K S -/
def PrSupported:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r n:ℕ) (S:Set (inrE (depA r n))), ElimInrH S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S
/-- 要求存在τ满足各项条件 -/
def PrMvP13:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r n:ℕ) (S:Set (inrE (depA r n))), ElimInrH S →
    ∃ τ:psIdl K (depA r n) →ₐ[K] MvPolynomial {v // v ∉ S} (psIdl K (depA r n)),
      RenamingIm (fun v => p^v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q
/-- 要求存在ρ满足各项条件 -/
def PrInf4:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [Infinite K] (r m:ℕ) (S:Set (inrE (depA r (m+1))))
    (Q:psIdl K (depA r (m+1))) (c:ℝ) (γ δ e:ℕ), ElimInrH S → Q ∈ smDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ+1 ≤ e*δ →
    SuppCond (idealDep p c Q) S → ∃ (ρ:ℕ) (R:psIdl K (depA r (m+1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ idealDep p (c+δ) Q^ρ ∧ R ∈ smDep p _ K 1 (γ*Sᶜ.ncard.factorial*e^Sᶜ.ncard*ρ:ℕ)
/-- 要求Ar40 p q (ρ*δ) R -/
def PrIdeal:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r n:ℕ) (q:Ideal (psIdl K (depA r n))) (Q R:psIdl K (depA r n))
    (c δ:ℝ) (ρ:ℕ), 0 < ρ → idealDep p (c+δ) Q ≤ q → R ∈ idealDep p c Q^ρ → Ar40 p q (ρ*δ) R
/-- 要求限制支撑项的权重上界 -/
def IsDomMvP:Prop :=
  ∀ (σ A:Type) [CommRing A] [IsDomain A] (w:σ → ℝ) (F G:MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F*G).support, weight w c ≤ weight w a+weight w b) ∧
      ∃ c ∈ (F*G).support, weight w a+weight w b ≤ weight w c
/-- 要求存在F满足各项条件 -/
def PrIdeal2:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r n:ℕ) (q:Ideal (psIdl K (depA r n))) (R:psIdl K (depA r n)) (θ:ℝ),
    q.IsPrime → R ≠ 0 → R ∈ smDep p _ K 1 (p*θ) → Ar40 p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, Ar40 p q (idlEqP p 1 a/p) F
/-- 要求存在v满足各项条件 -/
def PrIsCl4:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (r n:ℕ) (F:psIdl K (depA r n)),
    Irreducible F → ∃ v:inrE (depA r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0
/-- 验证idealDep满足SuppCond -/
def PrIsCl5:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (r m:ℕ)
    (S:Set (inrE (depA r (m+1)))) (y:inrE (depA r (m+1))) (Q:psIdl K (depA r (m+1))) (c:ℝ) (γ δ e:ℕ),
    ElimInrH S → y.1.2 ≠ 0 → Q ∈ smDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ+1 ≤ e*δ →
    Sᶜ.ncard.factorial*e^(Sᶜ.ncard+1) ≤ p → SuppCond (idealDep p c Q) S → SuppCond (idealDep p (c+2*δ) Q) (S \ {y})
/-- 要求存在ρ满足各项条件 -/
def PrIsCl2:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (r m:ℕ) (Q:psIdl K (depA r (m+1)))
    (γ δ e:ℕ), Q ≠ 0 → Q ∈ smDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ+1 ≤ e*δ → (r*m).factorial*e^(r*m) ≤ p →
    ∃ (ρ:ℕ) (R:psIdl K (depA r (m+1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ idealDep p ((2*(r*m)+1)*δ) Q^ρ ∧ R ∈ smDep p _ K 1 (γ*(r*m).factorial*e^(r*m)*ρ:ℕ)
/-- 要求存在I满足有界条件 -/
def PrP26:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (r m:ℕ) (G:psIdl K (depA r (m+1))) (γ:ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ smDep2 p _ K 1 γ →
    ∃ (I:ProjH (depA r (m+1))) (h:MvPolynomial (Fin r) K) (δ:ℕ), idlEqP p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ:ℝ) ≤ γ ∧ grpOver p _ K h = D p K I G
/-- 要求R=0 -/
def PrP64:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m B:ℕ) (θ:ℝ) (R:psIdl K (depA 1 (m+1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ smDep p _ K 1 (B*θ) →
    (∀ ω:Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → R = 0
/-- 以(l为首项构造elimInr7 -/
def elimInr7 {d n:ℕ} (l:Fin d) (v:inrE (depA 1 n)):inrE (depA d n) := ⟨(l, v.1.2), v.2⟩
/-- 要求存在c满足各项条件 -/
def PrSupp:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (d n:ℕ) (l:Fin d) (b:ProjH (depA d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c:psIdl K (depA d n) →ₗ[K] psIdl K (depA 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b+Finsupp.mapDomain (elimInr7 l) I)) ∧
      ∀ (Q:psIdl K (depA d n)) (z:ℤ), c (algIndepEqZero _ K (wittVec2 p K (Pi.single l z)) Q) = algIndepEqZero _ K (wittVec2 p K fun _ => z) (c Q)
/-- 要求FacMvP p K -/
def PrIsCl9:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [IsAlgClosed K] [CharP K p], FacMvP p K
/-- 要求InfMvP2→PrMvP13→PrInf4 -/
def Ar67:Prop := InfMvP2 → PrMvP13 → PrInf4
/-- 要求IsDomMvP→PrIdeal2 -/
def Ar96:Prop := IsDomMvP → PrIdeal2
/-- 验证导数理想的PrIsCl5 -/
def Ar87:Prop := PrSupported → MvPSupported → MvPIrr → IsDomMvP → PrInf4 →
  PrIdeal → PrIdeal2 → PrIsCl4 → PrIsCl5
/-- 要求PrInf4→PrIsCl5→PrIsCl2 -/
def Ar84:Prop := PrInf4 → PrIsCl5 → PrIsCl2
/-- 要求PrIsCl3 1 -/
def Fac2:Prop := PrIsCl2 → PrIdeal → PrP64 → PrIsCl3 1
/-- 要求PrIsCl3 d -/
def FacMonic4:Prop := PrSupp → PrIsCl3 1 → ∀ d, PrIsCl3 d
/-- 要求PrIsCl arIneq -/
def FacMonic:Prop := (∀ d, PrIsCl3 d) → PrIsCl arIneq
/-- 验证导数理想的PrIsCl9 -/
def FacMonic5:Prop := PrIsCl2 → PrIsCl6 → PrP26 → PrIsCl9
/-- 要求PrIsCl9→MvPIsHom -/
def FacMonic2:Prop := PrIsCl9 → MvPIsHom
/-- 推出PrIsCl arIneq∧MvPIsHom -/
theorem detRem (dep:PolyMvP7) (inlEqMvPolynomial:FamIndep) (rem:MvPSupp) (wt:MvPPoly4)
    (dvd:MvPSupported) (two:MvPIrr) (mon:Ar50) (det:Ar25) (red:DepLiouville)
    (traceEqSum:Ar63) (evalEqPoly:PrSupported) (suppAux4:PrMvP13) (pow:Ar67) (suppAux3:PrIdeal)
    (ext:IsDomMvP) (ar169:Ar96) (mul16:PrIsCl4) (ar173:Ar87) (evalGt:Ar84)
    (low:PrP26) (mvP15:PrP64) (algMap3:PrSupp) (g₁:Fac2) (valLtOne:FacMonic4) (gMemAdjoin:FacMonic)
    (polynomialEqMvPolynomial:FacMonic5) (el:FacMonic2) :
    PrIsCl arIneq ∧ MvPIsHom :=
  have hp := pow (det rem wt dvd (mon dep inlEqMvPolynomial)) suppAux4
  have hz := evalGt hp (ar173 evalEqPoly dvd two ext hp suppAux3 (ar169 ext) mul16)
  have he := el (polynomialEqMvPolynomial hz (traceEqSum (red dep inlEqMvPolynomial)) low)
  ⟨gMemAdjoin (valLtOne algMap3 (g₁ hz suppAux3 mvP15)), he⟩
end Arithmetic.WittVan
end
end

/- P.M26972 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
namespace DvdModLe
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [Field K]
/-- 将C (X v)+X v代入aeval -/
def depMvP2:psIdl K dep →ₐ[K] MvPolynomial (inrE dep) (psIdl K dep) := aeval fun v => C (X v)+X v
omit [Fact p.Prime] in
/-- 对F归纳得(depMvP2 F).coeff 0=F -/
theorem coeffEqF5 (F:psIdl K dep):(depMvP2 F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [depMvP2]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [depMvP2]
/-- 推出isRelBind p dep K G=depMvP2 G -/
theorem dep74 {G:psIdl K dep} (hG:G ∈ supported K {v:inrE dep | v.1.2 = 0}) :
    isRelBind p dep K G = depMvP2 G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑):{v:inrE dep | v.1.2 = 0} → inrE dep)).range by rwa [← supported_eq_range_rename])
  suffices e:(isRelBind p dep K).comp (rename Subtype.val) = depMvP2.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, hvAux⟩ := v
  have hv':v.1.2 = 0 := hvAux
  have hu := DepVec.aevalIdEqZero (p := p) (K := K) v
  have hu' := DepVec.aevalIdEqZero (p := p) (K := psIdl K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, DepVec.depEqVec, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', depMvP2, aeval_X]
omit [Fact p.Prime] in
/-- 由hc推得monomialEqOne3 -/
theorem monomialEqOne3 (β:ProjH dep) :
    (∀ j, (depMvP2 (monomial β (1:K))).coeff j ≠ 0 → j ≤ β) ∧ (depMvP2 (monomial β (1:K))).coeff β = 1 := by
  classical
  have step: ∀ (γ:ProjH dep) (a:inrE dep),
      ((∀ j, (depMvP2 (monomial γ (1:K))).coeff j ≠ 0 → j ≤ γ) ∧ (depMvP2 (monomial γ (1:K))).coeff γ = 1) →
      ((∀ j, (depMvP2 (monomial (γ+single a 1) (1:K))).coeff j ≠ 0 → j ≤ γ+single a 1) ∧
        (depMvP2 (monomial (γ+single a 1) (1:K))).coeff (γ+single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc: ∀ j, (depMvP2 (monomial (γ+single a 1) (1:K))).coeff j =
        (depMvP2 (monomial γ (1:K))).coeff j*X a +
          if a ∈ j.support then (depMvP2 (monomial γ (1:K))).coeff (j-single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, depMvP2, aeval_X, ← depMvP2, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1:(depMvP2 (monomial γ (1:K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn: ¬ γ+single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha:a ∈ (γ+single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb
omit [Fact p.Prime] in
/-- 反证，把系数化为积 -/
theorem coeff189 {σ A:Type} [CommSemiring A] {q:ℕ} {β:σ →₀ ℕ} (hβ: ∀ v, β v < q)
    (P Q:MvPolynomial σ A) (hQ: ∀ k ∈ Q.support, ∀ v, q ∣ k v):(P*Q).coeff β = P.coeff β*Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk hNeA
    have hjk:j+k = β := by simpa using hjk
    by_cases hk:k = 0
    · subst hk
      exact absurd (by simpa using hjk) hNeA
    by_cases hc:Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hvAux) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2:k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h
/-- 化简得p^i∣k v -/
theorem powDvd12 [CharP K p] (i:ℕ) (b:ProjH dep) (c:K) {k:ProjH dep}
    (hk:k ∈ (depMvP2 (monomial (FinsuppWt.up id (fun _ => p^i) b) c)).support) (v:inrE dep) :
    p^i ∣ k v := by
  let φK:psIdl K dep →ₐ[K] psIdl K dep := aeval fun v => X v^p^i
  let mvPolynomialElimInr_13:MvPolynomial (inrE dep) (psIdl K dep) →ₐ[psIdl K dep] MvPolynomial (inrE dep) (psIdl K dep) :=
    aeval fun v => X v^p^i
  let χ:psIdl K dep →ₐ[K] MvPolynomial (inrE dep) (psIdl K dep) := aeval fun v => C (X v^p^i)+X v
  have hK:monomial (FinsuppWt.up id (fun _ => p^i) b) c = φK (monomial b c) :=
    (FinsuppWt.monomial2 (f := id) (fun v => aeval_X _ _) b c).symm
  have hc:depMvP2.comp φK = (mvPolynomialElimInr_13.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, mvPolynomialElimInr_13, χ, aeval_X, map_pow, depMvP2, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := FinsuppWt.bMonomial (f := id) (e := fun _ => p^i) (φ := mvPolynomialElimInr_13)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, FinsuppWt.mul229 Function.injective_id]
  exact dvd_mul_right _ _
/-- 由a.mapRange构造dep86 -/
def dep86 (q:ℕ) (a:ProjH dep):ProjH dep := a.mapRange (· % q) (Nat.zero_mod q)
omit [Fact p.Prime] in
/-- 化简得dep86 q a≤a -/
theorem depLeA (q:ℕ) (a:ProjH dep):dep86 q a ≤ a := fun v => by
  simp only [dep86, mapRange_apply]
  exact Nat.mod_le _ _
/-- 反证，把系数化为积 -/
theorem monomial23 [Finite ι] [CharP K p] {m:ℕ} {β:ProjH dep} (hβ: ∀ v, β v < p^m)
    (a:ProjH dep) (c:K) :
    (depMvP2 (monomial a c)).coeff β =
      (depMvP2 (monomial (dep86 (p^m) a) (1:K))).coeff β*monomial (a-dep86 (p^m) a) c := by
  obtain ⟨b, hb⟩ := FinsuppWt.neZeroLeLog (f := id) (e := fun _ => p^m) (b := a-dep86 (p^m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, dep86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm:monomial a c = monomial (dep86 (p^m) a) (1:K)*monomial (a-dep86 (p^m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (depLeA _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff189 hβ _ _ fun k hk v => powDvd12 m b c hk v,
    coeffEqF5]
end DvdModLe
open DvdModLe in
/-- 选取I控制idlEqP -/
theorem polyMvP13:PrP26 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have hq0Aux:0 < p^m := pow_pos (Fact.out:p.Prime).pos m
  have hlowAux: ∀ a ∈ G.support, ∀ w:inrE (depA r (m+1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, hWittVecE, hExNonemp⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (dep86 (p^m)))
  obtain ⟨a₀, ha₀, hLeOneLeRight3⟩ := Finset.mem_image.1 hWittVecE
  have hLtLtLeft: ∀ v, β v < p^m := fun v => by
    rw [← hLeOneLeRight3]
    simp only [dep86, mapRange_apply]
    exact Nat.mod_lt _ hq0Aux
  have hVal6: ∀ {a}, dep86 (p^m) a = β → β ≤ a := fun h => h ▸ depLeA _ _
  set H := ∑ a ∈ G.support.filter (fun a => dep86 (p^m) a = β), monomial (a-β) (G.coeff a) with hP3
  have hD:D p K β G = H := by
    rw [pderiv2, dep74 hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, hP3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial23 hLtLtLeft]
    split_ifs with h
    · rw [h, (monomialEqOne3 β).2, one_mul]
    · rw [by_contra fun h' => h ((hExNonemp (Finset.mem_image_of_mem _ ha) ((monomialEqOne3 _).1 β h')).antisymm
        ((monomialEqOne3 _).1 β h')), zero_mul]
  have hHs: ∀ b ∈ H.support, ∃ a ∈ G.support, dep86 (p^m) a = β ∧ b = a-β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have hH0:H ≠ 0 := by
    have hc:H.coeff (a₀-β) = G.coeff a₀ := by
      rw [hP3, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha hNeA
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => hNeA ?_)
        rw [← tsub_add_cancel_of_le (hVal6 (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (hVal6 hLeOneLeRight3)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hLeOneLeRight3⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0: ∀ l, 1 ≤ depA r (m+1) l := fun _ => Nat.le_add_left 1 m
  have hEq34: ∀ l, grpOver p (depA r (m+1)) K (X l) =
      X (FinsuppWt.numEqOne h0 l)^(fun l => p^(depA r (m+1) l-1)) l := fun l => by
    rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := FinsuppWt.supp3 hEq34 (R := H) fun b hb => by
    obtain ⟨a, ha, charZeroSubEqZero, rfl⟩ := hHs b hb
    refine FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w:inrE (depA r (m+1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0:w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hlowAux a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← charZeroSubEqZero]
      simp only [depA, Nat.add_sub_cancel, dep86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hdegAux: ∀ b ∈ H.support, idlEqP p 1 b = γ-idlEqP p 1 β := fun b hb => by
    obtain ⟨a, ha, charZeroSubEqZero, rfl⟩ := hHs b hb
    have e:idlEqP p 1 a = idlEqP p 1 (a-β)+idlEqP p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (hVal6 charZeroSubEqZero)]
      exact map_add _ _ _
    have := depIffSupp2.1 hγ a ha
    linarith
  have hSub23: ∀ a ∈ h.support, (Finsupp.weight (1:Fin r → ℕ) a:ℝ) = γ-idlEqP p 1 β := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact hdegAux _ (hsupp a ha)
  have hNeA:h ≠ 0 := by
    rintro rfl
    exact hH0 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 hNeA
  refine ⟨β, h, Finsupp.weight (1:Fin r → ℕ) a₁, ?_, hNeA, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have hSupp2: ∀ v ∈ β.support, v.1.2 = 0 := fun v hvAux => by_contra fun h =>
      Finsupp.mem_support_iff.1 hvAux (Nat.eq_zero_of_le_zero ((hVal6 hLeOneLeRight3 v).trans (hlowAux a₀ ha₀ v h).le))
    have htermA: ∀ v ∈ β.support, (β v:ℝ)*((1:Fin r → ℝ) v.1.1*natBd p v) ≤ 1 := fun v hvAux => by
      have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
      have hle:(β v:ℝ)*p ≤ (p:ℝ)^(m+1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (hLtLtLeft v).le
      simp only [Pi.one_apply, one_mul, natBd, hSupp2 v hvAux, zero_add, pow_one, depA]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard:β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v hvAux v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [hSupp2 v (Finset.mem_coe.1 hvAux), hSupp2 v' (Finset.mem_coe.1 hv')]
    calc idlEqP p 1 β = ∑ v ∈ β.support, (β v:ℝ)*((1:Fin r → ℝ) v.1.1*natBd p v) := by
          rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1:ℝ) := Finset.sum_le_sum htermA
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (hSub23 b (MvPolynomial.mem_support_iff.2 hb)).trans (hSub23 a₁ ha₁).symm
  · rw [hSub23 a₁ ha₁]
    linarith [FinsuppWt.valNonneg32 (p := p) β]
end Arithmetic.WittVan
end
end

/- P.M71548 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 归纳证核对weight与权重相等 -/
private theorem wtE {σ:Type} (w:σ → ℕ) (β:σ →₀ ℕ) :
    ((weight w β:ℕ):ℝ) = weight (fun v => (w v:ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
/-- 归纳证映射后权重不变 -/
private theorem finsuppIdentity_6P79 {σ φ:Type} (w:σ → ℕ) (f:φ → σ) (β:φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]
/-- 归纳证核对weight与积相等 -/
private theorem weightEqPowP79 {p:ℕ} [Fact p.Prime] {r m:ℕ} (a:ProjH (depA r (m+1))) :
    ((weight (fun v:inrE (depA r (m+1)) => p^v.1.2) a:ℕ):ℝ) = (p:ℝ)^m*idlEqP p 1 a := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, mLeAdd, mul_add]
  | single v k =>
    have hvAux:v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, FinsuppWt.finsuppEqMul, natBd, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k:ℝ)*(p:ℝ)^v.1.2 = (p:ℝ)^m*(k*((p:ℝ)^(v.1.2+1)/(p:ℝ)^(m+1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hvAux ⊢
    rw [← Nat.add_sub_cancel' hvAux, pow_add]
    field_simp
/-- 用suppMem3推出PrInf4 -/
theorem hshiftHcoeff:Ar67 := by
  intro hdetAux hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hLe_74 he range117
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m+1) S hS
  have hp0:0 < p := (Fact.out:p.Prime).pos
  have hpmAux:0 < p^m := pow_pos hp0 m
  have hPow61:(0:ℝ) < (p:ℝ)^m := by exact_mod_cast hpmAux
  set w:inrE (depA r (m+1)) → ℕ := fun v => p^v.1.2
  set f:{v // v ∉ S} ↪ inrE (depA r (m+1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex:{v // v ∉ S} → ℕ := fun v => (γ+1)*p^(m-v.1.1.2)
  set U:Submodule K (psIdl K (depA r (m+1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I:ProjH (depA r (m+1)) | idlEqP p 1 I ≤ c})
  have hIdealDepEqHQ: ∀ Q' ∈ U, Q' ∈ idealDep p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (idealDep p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact FinsuppWt.suppMem3 hI Q) hQ'
  have hSmEqHQ: ∀ Q' ∈ U, Q' ∈ smDep p (depA r (m+1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := smDep p (depA r (m+1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have:idlEqP p 1 a ≤ γ-idlEqP p 1 I := depMem I hQ ha
      show idlEqP p 1 a ≤ γ
      linarith [FinsuppWt.valNonneg32 (p := p) I]) hQ'
  have hrange:(Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd:MvPShift w f τ U ex (γ*p^m) ((γ+1)*p^m) := by
    refine ⟨hτ, Submodule.fg_span ((depBd4 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1:idlEqP p 1 a ≤ γ := hSmEqHQ Q' hQ' ha
      have h3:((weight w a:ℕ):ℝ) ≤ ((γ*p^m:ℕ):ℝ) := by
        rw [weightEqPowP79, Nat.cast_mul, Nat.cast_pow, mul_comm (γ:ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hPow61.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpmAux
    · have hvAux:v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ+1)*p^(m-v.1.1.2)*p^v.1.1.2 = (γ+1)*p^m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hvAux]
    · obtain ⟨R, hR, hR0Aux, hRS⟩ := range117
      refine ⟨R, ?_, hR0Aux, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt:δ*p^m < (γ+1)*p^m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hLe_74) hpmAux
  have hJA: ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ*p^m → (τ Q').coeff β ∈ idealDep p (c+δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine FinsuppWt.idealBd ?_ Q (idealDepMem2 (hIdealDepEqHQ Q' hQ') _)
    have h2:weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (finsuppIdentity_6P79 w _ β).symm
    have h3:((weight (w ∘ f) β:ℕ):ℝ) ≤ ((δ*p^m:ℕ):ℝ) := by exact_mod_cast hβ
    rw [h2, weightEqPowP79, Nat.cast_mul, Nat.cast_pow, mul_comm (δ:ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hPow61]
  obtain ⟨R, hR0Aux, hRS, hIdealEqSMon, hIsGtOne⟩ :=
    hdetAux (inrE (depA r (m+1))) {v // v ∉ S} K w f τ U ex _ _ (δ*p^m) (idealDep p (c+δ) Q) hfd hlt hJA
  set A:Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ*p^m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk:Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr:{v // v ∉ S} → ℝ := fun v => (((w ∘ f) v:ℕ):ℝ) with hwr
  have hPosIffNeZero: ∀ v, 0 < wr v := fun v => by
    show (0:ℝ) < ((p^v.1.1.2:ℕ):ℝ)
    exact_mod_cast pow_pos hp0 _
  set T:ℝ := ((δ*p^m:ℕ):ℝ) with hTdef
  have hT:0 < T := by
    rw [hTdef]
    exact_mod_cast Nat.mul_pos hδ hpmAux
  have hMvP6:A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hTdef, hwr, ← wtE, Nat.cast_le]
  have hfin:A.Finite := hMvP6 ▸ finsuppBd2 hPosIffNeZero T
  have hsub:{β:{v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => hMvP6 ▸ (le_of_lt hβ:weight wr β ≤ T)
  have hcountA := cardLeFinsupp hPosIffNeZero hT
  have hρ:(({β:{v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard:ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP:0 < ∏ v, wr v := Finset.prod_pos fun v _ => hPosIffNeZero v
  have prodMulDistribHprod:((∏ v, ex v:ℕ):ℝ) * ∏ v, wr v = (((γ+1)*p^m:ℕ):ℝ)^k := by
    have h:(∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ+1)*p^m)^k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hgeAux:(((γ+1)*p^m:ℕ):ℝ) ≤ e*T := by
    have h:(γ+1)*p^m ≤ e*(δ*p^m) := by
      calc (γ+1)*p^m ≤ e*δ*p^m := Nat.mul_le_mul_right _ he
        _ = e*(δ*p^m) := by ring
    rw [hTdef]
    exact_mod_cast h
  have h1:T^k ≤ A.ncard*(k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hcountA
    exact hcountA.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hmainA:((∏ v, ex v:ℕ):ℝ) ≤ k.factorial*e^k*A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [prodMulDistribHprod]
    calc (((γ+1)*p^m:ℕ):ℝ)^k ≤ (e*T)^k := pow_le_pow_left₀ (by positivity) hgeAux k
      _ = e^k*T^k := mul_pow _ _ _
      _ ≤ e^k*(A.ncard*(k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial*e^k*A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hR0Aux, by rwa [hrange] at hRS, hIdealEqSMon, ?_⟩
  intro a ha
  have h3:((weight w a:ℕ):ℝ) ≤ ((γ*p^m * ∏ v, ex v:ℕ):ℝ) := by exact_mod_cast hIsGtOne a ha
  rw [weightEqPowP79, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show idlEqP p 1 a ≤ ((γ*Sᶜ.ncard.factorial*e^Sᶜ.ncard*A.ncard:ℕ):ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hPow61
  calc (p:ℝ)^m*idlEqP p 1 a ≤ γ*p^m*((∏ v, ex v:ℕ):ℝ) := h3
    _ ≤ γ*p^m*(k.factorial*e^k*A.ncard) := mul_le_mul_of_nonneg_left hmainA (by positivity)
    _ = (p:ℝ)^m*(γ*k.factorial*e^k*A.ncard) := by ring
end Arithmetic.WittVan
end
end

/- P.M58460 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 由同余性证elimInr7为单射 -/
private theorem injectiveInProof_43P99 {d n:ℕ} (l:Fin d):Function.Injective (elimInr7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjj:j = j' := congrArg (fun v:inrE (depA d n) => v.1.2) h
  subst hjj
  have hii:i = i' := Subsingleton.elim _ _
  subst hii
  rfl
/-- 对J归纳求domDeg的值 -/
private theorem finsupp31 {d n:ℕ} (p:ℕ) (l l':Fin d) (J:ProjH (depA 1 n)) :
    domDeg p (mapDomain (elimInr7 l) J) l' = if l' = l then domDeg p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add J J' hJA hJ' =>
    rw [mapDomain_add]
    simp only [domDeg, map_add] at hJA hJ' ⊢
    rw [hJA, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, domDeg, domDeg, Finsupp.weight_single, Finsupp.weight_single]
    have hvAux:v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h:l' = l
    · simp [elimInr7, h, hvAux]
    · simp [elimInr7, h, Ne.symm h]
/-- 化简得domDeg p b l=0 -/
private theorem valEqZero268 {d n:ℕ} (p:ℕ) (l:Fin d) (b:ProjH (depA d n))
    (hb: ∀ v ∈ b.support, v.1.1 ≠ l):domDeg p b l = 0 := by
  rw [domDeg, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvAux => by simp [hb v hvAux]
/-- 将idlEqP p 1 a展开为求和 -/
private theorem sum399 {d n:ℕ} (p:ℕ) [Fact p.Prime] (a:ProjH (depA d n)) :
    idlEqP p 1 a = ∑ l, (domDeg p a l:ℝ)*p/(p:ℝ)^n := by
  rw [depE]
  simp
/-- 对S归纳得PrIsCl3 d -/
theorem wittSupp:FacMonic4 := by
  intro algMap3 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hspecA
  by_contra hAevalGtElim
  have hdegAux: ∀ (z:Fin d → ℤ) a, a ∈ (algIndepEqZero _ K (wittVec2 p K z) Q).support → idlEqP p 1 a ≤ M*θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := exSupp ha
    refine le_trans ?_ (depIffSupp.1 hQ q hq)
    rw [sum399, sum399]
    gcongr with l
    exact_mod_cast hle l
  have hAddEqMapAdd: ∀ (x y:ProjH (depA d n)) l, domDeg p (x+y) l = domDeg p x l+domDeg p y l := fun _ _ _ => map_add _ _ _
  have key: ∀ S:Finset (Fin d), ∃ z:Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ arIneq d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (algIndepEqZero _ K (wittVec2 p K z) Q).support,
        ∀ l ∈ S, (domDeg p a l:ℝ)*p/(p:ℝ)^n ≤ θ/d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0:wittVec2 p K (0:Fin d → ℤ) = 0 := funext fun l => by simp [wittVec2]
      rw [h0, depEqHom, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hAevalGtElim
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hBBd8, hz0Aux, a, ha, haS⟩ := ih
      have hd:(0:ℝ) < d := by exact_mod_cast l.pos
      set P := algIndepEqZero _ K (wittVec2 p K z) Q with hP
      set b:ProjH (depA d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I:ProjH (depA 1 n) := a.comapDomain (elimInr7 l) (injectiveInProof_43P99 l).injOn with hI
      have hbl: ∀ v ∈ b.support, v.1.1 ≠ l := fun v hvAux => by
        rw [hb, Finsupp.support_filter] at hvAux
        exact (Finset.mem_filter.1 hvAux).2
      have hab:a = b+mapDomain (elimInr7 l) I := by
        ext v
        by_cases hvAux:v.1.1 = l
        · obtain ⟨w, rfl⟩:v ∈ Set.range (elimInr7 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hvAux.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v:inrE (depA d n) => v.1.1 ≠ l) a (not_not.2 hvAux),
            zero_add, mapDomain_apply_of_injective (injectiveInProof_43P99 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v:inrE (depA d n) => v.1.1 ≠ l) a hvAux,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hvAux (congrArg (fun v:inrE (depA d n) => v.1.1) hw).symm
      obtain ⟨c, hc, htrAux⟩ := algMap3 p K d n l b hbl
      have hJlAux: ∀ J:ProjH (depA 1 n), domDeg p (mapDomain (elimInr7 l) J) l = domDeg p J 0 := fun J => by
        rw [finsupp31]
        simp
      have hAnalyticAt: ∀ (J:ProjH (depA 1 n)) (l':Fin d), l' ≠ l → domDeg p (mapDomain (elimInr7 l) J) l' = 0 :=
        fun J l' h => by
          rw [finsupp31]
          simp [h]
      have hcP:c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle:c P ∈ smDep p _ K 1 (((d*M:ℕ):ℝ)*(θ/d)) := by
        refine depIffSupp.2 fun J hJA => ?_
        have hJ':b+mapDomain (elimInr7 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hJA
        have h1 := hdegAux z _ hJ'
        rw [sum399] at h1
        rw [sum399, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (domDeg p (b+mapDomain (elimInr7 l) J) l':ℝ)*p/(p:ℝ)^n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hAddEqMapAdd, valEqZero268 p l b hbl, hJlAux, zero_add] at h2
        have e:((d*M:ℕ):ℝ)*(θ/d) = M*θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁:arIneq 1 n (d*M) = arIneq d n M := by
        simp only [arIneq]
        ring_nf
      obtain ⟨ω, hω, hnot⟩: ∃ ω:Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arIneq 1 n (d*M)) ∧
          c P ∉ smDep4 _ K (wittVec2 p K ω) 1 (θ/d) := by
        by_contra h
        push Not at h
        exact hcP (g₁ n (d*M) p (hB₁ ▸ hB) K (θ/d) (c P) (div_pos hθ hd) hcle h)
      have hValueNeZero_18:ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hValueNeZero_18, smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, depIffSupp5, ← htrAux] at hnot
      push Not at hnot
      obtain ⟨J, hJA, hMapDomain⟩ := hnot
      refine ⟨z+Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b+mapDomain (elimInr7 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hilAux:i = l
        · rw [hilAux, Pi.add_apply, Pi.single_eq_same, hz0Aux l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hilAux, add_zero]
          exact hBBd8 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hz0Aux i hi.2]
      · have e:wittVec2 p K (z+Pi.single l (ω 0)) = wittVec2 p K (Pi.single l (ω 0))+wittVec2 p K z := by
          funext i
          simp [wittVec2, add_comm]
        rw [e, trdeg2, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hJA
      · rw [hAddEqMapAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, valEqZero268 p l b hbl, zero_add, hJlAux]
          rw [sum399, Fin.sum_univ_one] at hMapDomain
          exact hMapDomain
        · have hNeA:l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => domDeg p x l') hab
          simp only [hAddEqMapAdd, hAnalyticAt _ l' hNeA, add_zero] at e
          rw [hAnalyticAt _ l' hNeA, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hBBd8, -, a, ha, haS⟩ := key Finset.univ
  have h2:θ < idlEqP p 1 a := depIffSupp5.1 (hspecA z hBBd8) a ha
  rw [sum399] at h2
  have h3: ∑ l, (domDeg p a l:ℝ)*p/(p:ℝ)^n ≤ ∑ _l:Fin d, θ/d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith
end Arithmetic.WittVan
end
end

/- P.M36259 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
section
variable {d n:ℕ}
/-- 由同余性证elimInr7为单射 -/
private theorem injectiveInProof_43P59 (l:Fin d):Function.Injective (elimInr7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hvAux⟩ h
  have hj:j = j' := congrArg (fun v:inrE (depA d n) => v.1.2) h
  have hi:i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl
/-- 导数理想中函数为单射 -/
private theorem injShift (l:Fin d) (b:ProjH (depA d n)) :
    Function.Injective fun I:ProjH (depA 1 n) => b+mapDomain (elimInr7 l) I :=
  (add_right_injective b).comp (mapDomain_injective (injectiveInProof_43P59 l))
/-- 按定义证mapDomain为零 -/
private theorem mapEqZero2 {l:Fin d} (I:ProjH (depA 1 n)) {v:inrE (depA d n)} (hvAux:v.1.1 ≠ l) :
    mapDomain (elimInr7 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hvAux (hu ▸ rfl)
/-- 用外延性证e的等价判据 -/
private theorem mapDomIff {l:Fin d} {e b:ProjH (depA d n)} (he: ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb: ∀ v ∈ b.support, v.1.1 ≠ l) {I J:ProjH (depA 1 n)} :
    e+mapDomain (elimInr7 l) J = b+mapDomain (elimInr7 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off: ∀ {a:ProjH (depA d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (elimInr7 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJA:J = I := by
    ext u
    have := DFunLike.congr_fun h (elimInr7 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (injectiveInProof_43P59 l)] using this
  subst hJA
  exact ⟨add_right_cancel h, rfl⟩
end
section
variable {d n:ℕ}
/-- 核对系数与分段式相等 -/
private theorem monomialEqCoeff {K:Type} [Field K] {l:Fin d} {e b:ProjH (depA d n)}
    (he: ∀ v ∈ e.support, v.1.1 ≠ l) (hb: ∀ v ∈ b.support, v.1.1 ≠ l) (r:K) (R:psIdl K (depA 1 n))
    (I:ProjH (depA 1 n)) :
    (monomial e r*rename (elimInr7 l) R).coeff (b+mapDomain (elimInr7 l) I) =
      if e = b then r*R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    mapDomIff he hb]
  by_cases get2:e = b
  · simp only [get2, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [get2]
/-- 用外延性，将a化为和 -/
private theorem aEqFilter (l:Fin d) (a:ProjH (depA d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (elimInr7 l) (comapDomain (elimInr7 l) a (injectiveInProof_43P59 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hvAux:v.1.1 = l
  · let u:inrE (depA 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu:elimInr7 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hvAux
      subst hvAux
      rfl
    simp only [hvAux, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (injectiveInProof_43P59 l), comapDomain_apply]
  · simp only [hvAux, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapEqZero2 _ hvAux, add_zero]
end
section
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {d n:ℕ}
/-- 反证求algIndepEqZero的值 -/
private theorem single78 {l:Fin d} (z:ℤ) {v:inrE (depA d n)} (hvAux:v.1.1 ≠ l) :
    algIndepEqZero _ K (wittVec2 p K (Pi.single l z)) (X v) = X v := by
  rw [algIndepEqZero, depEqCoeff, Pi.add_apply, Pt.wittVecE4, wittVec2, Pi.single_eq_of_ne hvAux, Int.cast_zero, zero_add, aevalId,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h
/-- 将algIndepEqZero化为单项式 -/
private theorem singleEqMonomial {l:Fin d} (z:ℤ) {e:ProjH (depA d n)} (he: ∀ v ∈ e.support, v.1.1 ≠ l)
    (r:K):algIndepEqZero _ K (wittVec2 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hvAux => by rw [map_pow, single78 z (he v hvAux)]
/-- algIndepEqZero与重标号换序 -/
private theorem singleEqRename (l:Fin d) (z:ℤ) (R:psIdl K (depA 1 n)) :
    algIndepEqZero _ K (wittVec2 p K (Pi.single l z)) (rename (elimInr7 l) R) =
      rename (elimInr7 l) (algIndepEqZero _ K (wittVec2 p K fun _ => z) R) := by
  have key:(algIndepEqZero (depA d n) K (wittVec2 p K (Pi.single l z))).comp (rename (elimInr7 (n := n) l)) =
      (rename (elimInr7 (n := n) l)).comp (algIndepEqZero (depA 1 n) K (wittVec2 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, algIndepEqZero, algIndepEqZero, depEqCoeff, depEqCoeff]
    have hw:WittVector.map (rename (elimInr7 (n := n) l):psIdl K (depA 1 n) →ₐ[K] psIdl K (depA d n)).toRingHom
        ((Pt.map (C:K →+* psIdl K (depA 1 n)) (wittVec2 p K fun _ => z)+aevalId p (depA 1 n) K:Pt p (Fin 1) _) u.1.1) =
        (Pt.map (C:K →+* psIdl K (depA d n)) (wittVec2 p K (Pi.single l z))+aevalId p (depA d n) K:Pt p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, Pt.wittVecE4, Pt.wittVecE4, wittVec2, wittVec2, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, aevalId, aevalId, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (elimInr7 l) _
      · exact map_zero (rename (elimInr7 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R
end
/-- 归纳证使系数与系数相等 -/
theorem amEquiv:PrSupp := by
  intro p _ K _ d n l b hb
  let c:psIdl K (depA d n) →ₗ[K] psIdl K (depA 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I:ProjH (depA 1 n) => b+mapDomain (elimInr7 l) I) (injShift l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc: ∀ (e:ProjH (depA d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r:K) (R:psIdl K (depA 1 n)),
      c (monomial e r*rename (elimInr7 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r*rename (elimInr7 l) R).coeff (b+mapDomain (elimInr7 l) I) = _
    rw [monomialEqCoeff he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := aEqFilter l a
    have hoff: ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hvAux
      rw [support_filter, Finset.mem_filter] at hvAux
      exact hvAux.2
    have hmonAux:monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (elimInr7 l) (monomial (comapDomain (elimInr7 l) a (injectiveInProof_43P59 l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hmonAux, map_mul, singleEqMonomial z hoff, singleEqRename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]
end Arithmetic.WittVan
end
end

/- P.M93701 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {n:ℕ}
/-- 反证得Q=0 -/
private theorem qEqZero11 {Q:psIdl K (depA 1 n)} {y:Pt p (Fin 1) K} {θ:ℝ} (hθ:0 < θ)
    (hQ:Q ∈ smDep p _ K 1 0) (hy:Q ∈ smDep4 _ K y 1 θ):Q = 0 := by
  have hC:Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hvAux
    have h1 := depIffSupp.1 hQ a ha
    have h2:(a v:ℝ)*natBd p v ≤ idlEqP p 1 a := by
      rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      have hmem:v ∈ a.support := Finsupp.mem_support_iff.2 hvAux
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1:Fin 1 → ℝ) i.1.1*natBd p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (valPos16 (p := p) i).le) _
    have h3:0 < (a v:ℝ)*natBd p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hvAux)) (valPos16 v)
    linarith
  have h0 := (depEqZero2.1 hy) 0 (by simpa [idlEqP] using hθ.le)
  rw [depEqOne, one_apply_eq_self, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]
omit [Fact (Nat.Prime p)] in
/-- 归纳得Q^k∈smDep p dep K 1 (k*γ) -/
private theorem powDep4 {ι:Type} {dep:ι → ℕ} {Q:psIdl K dep} {γ:ℝ} (h:Q ∈ smDep p dep K 1 γ) {k:ℕ}
    (hk:1 ≤ k):Q^k ∈ smDep p dep K 1 (k*γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep ih h
omit [Fact (Nat.Prime p)] in
/-- 推出Q^k∈smDep7 p dep K 1 (k*θ) -/
private theorem powMemDep5 {ι:Type} {dep:ι → ℕ} {Q:psIdl K dep} {θ:ℝ} (h:Q ∈ smDep7 p dep K 1 θ) {k:ℕ}
    (hk:1 ≤ k):Q^k ∈ smDep7 p dep K 1 (k*θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep6 ih (depIffSupp3.2 fun a ha => (depIffSupp5.1 h a ha).le)
/-- 反证得PrIsCl3 1 -/
theorem leNonneg:Fac2 := by
  intro hZImpl hI hL n M p _ hB K _ _ _ θ Q hθ hQ hspecA
  have hg0: ∀ i, (0:ℤ) ≤ (0:Fin 1 → ℤ) i ∧ (0:Fin 1 → ℤ) i ≤ arIneq 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have:IsEmpty (inrE (depA 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine qEqZero11 hθ (depIffSupp.2 fun a _ => ?_) (hspecA 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [idlEqP]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact qEqZero11 hθ (by simpa using hQ) (hspecA 0 hg0)
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  by_contra hAevalGtElim
  set N:ℝ := 2*((m:ℝ)+1) with hN
  have inlInr:0 < N := by positivity
  have hM1:(1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩: ∃ i:ℕ, N*M+3 ≤ i*θ/N := by
    refine ⟨⌈(N*M+3)*N/θ⌉₊, ?_⟩
    rw [le_div_iff₀ inlInr, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x:ℝ := i*θ/N with hx
  have isInt183:N*x = i*θ := by rw [hx]; field_simp
  have hx0:0 ≤ x := by linarith [show (0:ℝ) ≤ N*M by positivity]
  have hi1:1 ≤ i := by
    by_contra h
    have:i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0:ℝ) ≤ N*M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M:ℝ)*(i*θ)⌉₊ with hγ
  obtain ⟨e, he⟩: ∃ e, e = 2*(m+1)*M+1 := ⟨_, rfl⟩
  have heR:(e:ℝ) = N*M+1 := by rw [he, hN]; push_cast; ring
  have hdmemA:(δ:ℝ) ≤ x := Nat.floor_le hx0
  have hDistEqTransLe:x-1 < δ := Nat.sub_one_lt_floor x
  have hSubMemIdeal_2:(M:ℝ)*(i*θ) ≤ γ := Nat.le_ceil _
  have vecVec:(γ:ℝ) < M*(i*θ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1:0 < δ := Nat.le_floor (by push_cast; linarith [show (0:ℝ) ≤ N*M by positivity])
  have hLe_74:δ ≤ γ := by
    have h1:x ≤ N*x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m:(0:ℝ) ≤ m)])
    have h2:i*θ ≤ (M:ℝ)*(i*θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hdmemA.trans (h1.trans (isInt183.le.trans (h2.trans hSubMemIdeal_2)))
  have hNumFldEqBy:γ+1 ≤ e*δ := by
    have h1:(e:ℝ)*(x-1) < e*δ := mul_lt_mul_of_pos_left hDistEqTransLe (by rw [heR]; positivity)
    have h2:(e:ℝ)*(x-1) = M*(i*θ)+x-(N*M+1) := by rw [heR, ← isInt183]; ring
    have:((γ+1:ℕ):ℝ) < (e*δ:ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe:arIneq 1 (m+1) M = m.factorial*e^(m+1) := by simp [arIneq, he]
  have hp:(1*m).factorial*e^(1*m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi:Q^i ∈ smDep p _ K 1 (γ:ℝ) := by
    refine depIffSupp.2 fun a ha => (depIffSupp.1 (powDep4 hQ hi1) a ha).trans ?_
    calc (i:ℝ)*(M*θ) = M*(i*θ) := by ring
      _ ≤ γ := hSubMemIdeal_2
  obtain ⟨ρ, R, hρ, hR0Aux, hRs, hNsmulMem, hDegLeMul⟩ :=
    hZImpl p K 1 m (Q^i) γ δ e (pow_ne_zero _ hAevalGtElim) hQi hδ1 hLe_74 hNumFldEqBy hp
  refine hR0Aux (hL p K m (arIneq 1 (m+1) M) (ρ*δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine depIffSupp.2 fun a ha => (depIffSupp.1 hDegLeMul a ha).trans ?_
    have hMul197:γ ≤ e*δ := by omega
    have:γ*(1*m).factorial*e^(1*m)*ρ ≤ arIneq 1 (m+1) M*(ρ*δ) := by
      rw [hBe, one_mul]
      calc γ*m.factorial*e^m*ρ ≤ e*δ*m.factorial*e^m*ρ := by gcongr
        _ = m.factorial*e^(m+1)*(ρ*δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (depA 1 (m+1)) (wittVec2 p K ω)) with hq
    have hSmDepEqBy10:Q^i ∈ smDep4 _ K (wittVec2 p K ω) 1 (i*θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact powMemDep5 (Submodule.mem_comap.1 (hspecA ω hω)) hi1
    have valSr116: ∀ c:ℝ, c ≤ i*θ → idealDep p c (Q^i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((depEqZero2.1 hSmDepEqBy10) I (hI.trans hc))
    have hc:((2*(((1:ℕ):ℝ)*m)+1)*δ:ℝ)+δ ≤ i*θ := by
      have h1 := mul_le_mul_of_nonneg_left hdmemA inlInr.le
      calc _ = N*δ := by rw [hN]; push_cast; ring
        _ ≤ N*x := h1
        _ = i*θ := isInt183
    have hix := hI p K 1 (m+1) q (Q^i) R _ δ ρ hρ (valSr116 _ hc) hNsmulMem
    exact depEqZero2.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')
end Arithmetic.WittVan
end
end

/- P.M36572 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 归纳，将系数写作G.coeff值 -/
private theorem killEqCoeff {R σ τ:Type} [CommRing R] {f:σ → τ} (hf:Function.Injective f)
    (β:σ →₀ ℕ) (G:MvPolynomial τ R):(killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs: ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNeA:s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeA]
  | add G H hG hH => simp [hG, hH]
/-- 化简证映射后权重不变 -/
private theorem finsuppIdentity_6P65 {σ τ:Type} (g:σ → τ) (w:τ → ℕ) (β:σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl
/-- 逐项，将权重展开为求和 -/
private theorem finsuppEqSum5 (p:ℕ) {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} (a:ProjH dep) :
    weight (fun v:inrE dep => p^v.1.2) a = ∑ l, domDeg p a l := by
  simp only [domDeg, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
/-- 把联合weight分解为两项和 -/
private theorem wt2 (p:ℕ) {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {a b c:ProjH dep}
    (h:domDeg p b = domDeg p a+domDeg p c) :
    weight (fun v:inrE dep => p^v.1.2) b =
      weight (fun v:inrE dep => p^v.1.2) a+weight (fun v:inrE dep => p^v.1.2) c := by
  rw [finsuppEqSum5, finsuppEqSum5, finsuppEqSum5, h, ← Finset.sum_add_distrib]
  rfl
/-- 化简得p^u.1.2≤domDeg p a u.1.1 -/
private theorem powBd803 (p:ℕ) {ι:Type} [DecidableEq ι] {dep:ι → ℕ} {a:ProjH dep} {u:inrE dep}
    (hu:a u ≠ 0):p^u.1.2 ≤ domDeg p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v:inrE dep => if v.1.1 = u.1.1 then p^v.1.2 else 0) hu
  simpa [domDeg] using h
/-- 化简求domDeg的值 -/
private theorem finsuppEqSingle (p:ℕ) {ι:Type} [DecidableEq ι] {dep:ι → ℕ} (v:inrE dep) (l:ι) :
    domDeg p (Finsupp.single v 1) l = if v.1.1 = l then p^v.1.2 else 0 := by
  simp [domDeg, weight_single]
/-- 将domDeg化为和 -/
private theorem finsuppEqAdd11 {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
    {I a:ProjH dep} {v:inrE dep} (ha:a ∈ (D p K I (X v)).support) :
    domDeg p (Finsupp.single v 1) = domDeg p a+domDeg p I := by
  obtain ⟨b, hb, e⟩ := add12 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e
/-- 以映射复合构造depMvP3 -/
private def depMvP3 (p:ℕ) [Fact p.Prime] (K:Type) [Field K] {ι:Type} {dep:ι → ℕ} (S:Set (inrE dep)) :
    psIdl K dep →ₐ[K] MvPolynomial {v // v ∉ S} (psIdl K dep) :=
  ((killCompl (R := psIdl K dep) Subtype.val_injective).restrictScalars K).comp (isRelBind p dep K)
/-- 将系数写作D值 -/
private theorem coeffEqDom {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {ι:Type} {dep:ι → ℕ}
    (S:Set (inrE dep)) (Q:psIdl K dep) (β:{v // v ∉ S} →₀ ℕ) :
    (depMvP3 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killEqCoeff _ _ _
/-- 选取τ满足RenamingIm -/
theorem coeffZero:PrMvP13 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨depMvP3 p K S, ⟨fun v hvAux => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeffEqDom S⟩
  · have hvSAux:v ∈ S := by
      by_contra h
      exact hvAux ⟨⟨v, h⟩, rfl⟩
    ext β:1
    rw [coeffEqDom, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, depEqOne]
      rfl
    · by_contra hNeA
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNeA
      obtain ⟨u, hu⟩: ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsuppEqAdd11 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := powBd803 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsuppEqSingle, Pi.add_apply] at e
      have hp := (Fact.out:p.Prime).one_lt
      split_ifs at e with ht
      · have hlt:v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvSAux u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have:0 < p^u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeffEqDom] at hβ
    rw [← finsuppIdentity_6P65]
    by_cases hb:β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsupp18 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX:(X v:MvPolynomial {v // v ∉ S} (psIdl K (depA r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI:β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := wt2 p (finsuppEqAdd11 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0:a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constEqCoeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v:inrE (depA r n) => p^v.1.2) (Finsupp.mem_support_iff.1 hu)
      have:0 < p^u.1.2 := Nat.pow_pos (Fact.out:p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeffEqDom] at ha
    obtain ⟨b, hb, e⟩ := add12 ha
    rw [← finsuppIdentity_6P65, ← wt2 p e]
    exact hQ b hb
end Arithmetic.WittVan
end
end

/- P.M62557 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 以(0为首项构造elimInr35 -/
private def elimInr35 (m:ℕ):inrE (depA 1 (m+1)) := ⟨(0, 0), Nat.succ_pos m⟩
/-- 化简得v=elimInr35 m -/
private theorem vEqInr {m:ℕ} {v:inrE (depA 1 (m+1))} (h:v.1.2 = 0):v = elimInr35 m := by
  obtain ⟨⟨l, j⟩, hvAux⟩ := v
  simp only at h
  subst h
  obtain rfl:l = 0 := Subsingleton.elim _ _
  rfl
/-- 归纳，把系数化为g.coeff k -/
private theorem polyEqCoeff9 {K:Type} [Field K] (m:ℕ) (g:Polynomial K) (k:ℕ) :
    (Polynomial.aeval (X (elimInr35 m):psIdl K (depA 1 (m+1))) g).coeff (single (elimInr35 m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    simp only [(Finsupp.single_injective (M := ℕ) (elimInr35 m)).eq_iff, Finsupp.single_apply]
/-- 将idlEqP值化为k/(p:ℝ)^m -/
private theorem singleEqPow5 (p:ℕ) [Fact p.Prime] (m k:ℕ) :
    idlEqP p 1 (single (elimInr35 m) k) = k/(p:ℝ)^m := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  rw [idlEqP, weight_single, natBd, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [elimInr35, depA, zero_add, pow_succ]
  field_simp
/-- 反证得R=0 -/
theorem elimInrPoly:PrP64 := by
  intro p _ K _ _ m B θ R hB hθ hR hdegAux hind
  set v0 := elimInr35 m
  set f:Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with eNNReal_17
  have hSubalgEndMem:Polynomial.aeval (X v0:psIdl K (depA 1 (m+1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0:psIdl K (depA 1 (m+1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X):psIdl K (depA 1 (m+1)) →ₐ[K] psIdl K (depA 1 (m+1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [eNNReal_17] using this
    · have hi':i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [vEqInr hi']
      simp [v0]
  by_contra hNeA
  have hf:f ≠ 0 := fun h => hNeA (by rw [← hSubalgEndMem, h, map_zero])
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have hq:(0:ℝ) < (p:ℝ)^m := by positivity
  have hNatDegEqBy:(f.natDegree:ℝ) ≤ (p:ℝ)^m*(B*θ) := by
    have hmem:single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← hSubalgEndMem, polyEqCoeff9]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 hdegAux) hmem
    rw [Set.mem_ofPred_eq, singleEqPow5, div_le_iff₀ hq] at this
    linarith
  set k:ℕ := ⌊(p:ℝ)^m*θ⌋₊ + 1 with taylorA
  have hk:(p:ℝ)^m*θ < k := by rw [taylorA, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd: ∀ i:Fin (B+1), (Polynomial.X-Polynomial.C ((i:ℕ):K))^k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i:ℕ):ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [smDep4, Submodule.mem_comap] at hi
    have htrAux:algIndepEqZero _ K (wittVec2 p K fun _ => ((i:ℕ):ℤ)) R =
        Polynomial.aeval (X v0:psIdl K (depA 1 (m+1))) (Polynomial.taylor ((i:ℕ):K) f) := by
      rw [← hSubalgEndMem, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc:(wittVec2 p K (fun _:Fin 1 => ((i:ℕ):ℤ)) 0).coeff 0 = ((i:ℕ):K) := by
        rw [wittVec2]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [algIndepEqZero, ev, aeval_X]
      change ((Pt.map (C:K →+* psIdl K (depA 1 (m+1))) (wittVec2 p K fun _ => ((i:ℕ):ℤ)) +
        aevalId p (depA 1 (m+1)) K:Pt p (Fin 1) (psIdl K (depA 1 (m+1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        (add_comm) (C ((i:ℕ):K))]
      rfl
    rw [AlgHom.toLinearMap_apply, htrAux] at hi
    have hT:Polynomial.taylor ((i:ℕ):K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have hmult:k ≤ f.rootMultiplicity ((i:ℕ):K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem:single v0 (Polynomial.taylor ((i:ℕ):K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0:psIdl K (depA 1 (m+1))) (Polynomial.taylor ((i:ℕ):K) f)).support := by
        rw [MvPolynomial.mem_support_iff, polyEqCoeff9]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, singleEqPow5, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ hmult).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have hprodA: ∏ i:Fin (B+1), (Polynomial.X-Polynomial.C ((i:ℕ):K))^k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i:Fin (B+1) => ((i:ℕ):K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd hprodA hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle':((B+1:ℕ):ℝ)*k ≤ f.natDegree := by exact_mod_cast hle
  have hPolyEval:0 ≤ (p:ℝ)^m*θ := by positivity
  push_cast at hle'
  nlinarith
end Arithmetic.WittVan
end
end

/- P.M81542 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 验证变量支撑限制 -/
private theorem fMemSupp {σ K:Type} [Field K] {S:Set σ} {y:σ} {F:MvPolynomial σ K}
    (hF:F ∈ supported K S) (h: ∀ a ∈ F.support, a y = 0):F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)
/-- 用natBd p y控制乘(p:ℝ)的积 -/
private theorem mulBd249 {p:ℕ} [Fact p.Prime] {r n:ℕ} {v y:inrE (depA r n)} (hvAux:v.1.2 = 0)
    (hy:y.1.2 ≠ 0):(p:ℝ)*natBd p v ≤ natBd p y := by
  have hp:(1:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).one_lt.le
  simp only [natBd, depA, hvAux, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  omega
/-- 改写得natBd p y≤idlEqP p 1 a -/
private theorem finsuppSingleLe {p:ℕ} [Fact p.Prime] {r n:ℕ} {y:inrE (depA r n)} {a:ProjH (depA r n)}
    (ha:a y ≠ 0):natBd p y ≤ idlEqP p 1 a := by
  have h := mLeAdd (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, FinsuppWt.finsuppEqMul] at h
  have h1:(1:ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := FinsuppWt.valNonneg32 (p := p) (a.erase y)
  have h3 := valPos16 (p := p) y
  nlinarith
/-- 构造PrIsCl5所需见证 -/
theorem dvdTwo:Ar87 := by
  intro evalEqPoly dvd two ext pow suppAux3 ar169 mul16 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hLe_74 he hp range117
  classical
  by_contra hnot
  let M:Submonoid (psIdl K (depA r (m+1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj:Disjoint (idealDep p (c+2*δ) Q:Set (psIdl K (depA r (m+1)))) M :=
    Set.disjoint_left.2 fun x hx hAevalEqRange => hnot ⟨x, hx, hAevalEqRange.2, hAevalEqRange.1⟩
  obtain ⟨q, hq, hJq, hMBd⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout: ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hMBd hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hR0Aux, hRS, hSupp, hDegLeMul⟩ := pow p K r m S Q c γ δ e hS hQ hδ hLe_74 he range117
  have hArEq:Ar40 p q (ρ*δ) R := by
    refine suppAux3 p K r (m+1) q Q R (c+δ) δ ρ hρ ?_ hSupp
    have hc:(c+δ+δ:ℝ) = c+2*δ := by ring
    rw [hc]
    exact hJq
  have fac189:R ∈ smDep p _ K 1 (p*(ρ*δ)) := by
    set N := Sᶜ.ncard
    have key:γ*N.factorial*e^N ≤ p*δ :=
      calc γ*N.factorial*e^N ≤ (e*δ)*(N.factorial*e^N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ*(N.factorial*e^(N+1)) := by ring
        _ ≤ δ*p := Nat.mul_le_mul_left _ hp
        _ = p*δ := by ring
    have keyA:γ*N.factorial*e^N*ρ ≤ p*(ρ*δ) :=
      calc γ*N.factorial*e^N*ρ ≤ p*δ*ρ := Nat.mul_le_mul_right _ key
        _ = p*(ρ*δ) := by ring
    have hFactorialEqKey:((γ*N.factorial*e^N*ρ:ℕ):ℝ) ≤ p*(ρ*δ) := by exact_mod_cast keyA
    exact depIffSupp.2 fun a ha => (depIffSupp.1 hDegLeMul a ha).trans hFactorialEqKey
  obtain ⟨F, hFirrA, hSubMemIdeal, hHFirr⟩ := ar169 p K r (m+1) q R (ρ*δ) hq hR0Aux fac189 hArEq
  have hF0:F ≠ 0 := hFirrA.ne_zero
  have flatAlgebraMap:F ∈ supported K S := dvd _ K S F R hR0Aux hRS hSubMemIdeal
  have hNeA:F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  have hIdeal2:F ∈ q := by
    obtain ⟨a, ha⟩ := hNeA
    have h := hHFirr a ha 0 (by
      rw [FinsuppWt.depEqZero3]
      exact div_nonneg (FinsuppWt.valNonneg32 a) hp0.le)
    rwa [depEqOne, one_apply_eq_self] at h
  obtain ⟨a, ha, hay⟩: ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hIdeal2 (fMemSupp flatAlgebraMap h))
  obtain ⟨v, hv0Aux, hG0Aux⟩ := mul16 p K r (m+1) F hFirrA
  set G := D p K (Finsupp.single v 1) F with hG
  have hRangeNotMem:idlEqP p 1 (Finsupp.single v 1) = natBd p v := by
    rw [FinsuppWt.finsuppEqMul, Nat.cast_one, one_mul]
  have hGLeMul_2:G ∈ q := by
    refine hHFirr a ha _ ?_
    rw [hRangeNotMem, le_div_iff₀ hp0, mul_comm]
    exact (mulBd249 hv0Aux hy).trans (finsuppSingleLe hay)
  have hBallMem3:G ∈ supported K S := evalEqPoly p K r (m+1) S hS _ F flatAlgebraMap
  have err15: ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hNeA (idlEqP p 1)
    have hMidId3:F ∈ smDep p _ K 1 (F.support.sup' hNeA (idlEqP p 1)) :=
      depIffSupp.2 fun b hb => Finset.le_sup' (idlEqP p 1) hb
    have hDetEqBy := depMem (Finsupp.single v 1) hMidId3
    have hH0:H ≠ 0 := by
      rintro rfl
      exact hG0Aux (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hH0)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1:Fin r → ℝ) u.1.1*natBd p u) F H a₁ ha₁ b hb).2
    change idlEqP p 1 a₁+idlEqP p 1 b ≤ idlEqP p 1 d at hle
    rw [← hH] at hd
    have hdle := depIffSupp.1 hDetEqBy d hd
    rw [hRangeNotMem, ht] at hdle
    have := FinsuppWt.valNonneg32 (p := p) b
    have := valPos16 (p := p) v
    linarith
  obtain ⟨H, hHspan, hH0, hdropHyp⟩ := two _ K S y F G hFirrA flatAlgebraMap hBallMem3 err15
  have mvPolynomialEval_43:H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hIdeal2, hGLeMul_2⟩)) hHspan
  exact hH0 (hout H mvPolynomialEval_43 hdropHyp)
end Arithmetic.WittVan
end
end

/- P.M63074 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
section mvP91
variable {σ K L:Type} [CommRing K] [CommRing L] [Algebra K L]
/-- 用系数和定义mvP91 -/
private def mvP91 (ℓ:L →ₗ[K] K) (F:MvPolynomial σ L):MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))
/-- 分类，将系数写作ℓ值 -/
private theorem mvPEqCoeff4 (ℓ:L →ₗ[K] K) (F:MvPolynomial σ L) (b:σ →₀ ℕ) :
    (mvP91 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvP91, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
/-- 逐点证mvP91保持加法 -/
private theorem mvP126 (ℓ:L →ₗ[K] K) (F G:MvPolynomial σ L) :
    mvP91 ℓ (F+G) = mvP91 ℓ F+mvP91 ℓ G := by
  ext b
  simp [mvPEqCoeff4]
/-- 分类，把mvP91化为单项式 -/
private theorem mvPEqMonomial14 (ℓ:L →ₗ[K] K) (a:σ →₀ ℕ) (c:L) :
    mvP91 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [mvPEqCoeff4, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ
/-- 将mvP91值化为F*mvP91 ℓ G -/
private theorem mvP243 (ℓ:L →ₗ[K] K) (F:MvPolynomial σ K) (G:MvPolynomial σ L) :
    mvP91 ℓ (map (algebraMap K L) F*G) = F*mvP91 ℓ G := by
  classical
  ext b
  rw [mvPEqCoeff4, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, mvPEqCoeff4, ← Algebra.smul_def, map_smul, smul_eq_mul]
end mvP91
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K L:Type} [Field K] [Field L] [Algebra K L]
omit [Fact p.Prime] in
/-- 改写得grpOver p dep R (C c)=C c -/
private theorem grpOver5 (R:Type) [Field R] (c:R):grpOver p dep R (C c) = C c := by
  rw [grpOver, aeval_C, algebraMap_eq]
omit [Fact p.Prime] in
/-- 分类，把代数映射化为系数 -/
private theorem algMapEqEval (l:ι) :
    map (algebraMap K L) ((aevalId p dep K l).coeff 0) = (aevalId p dep L l).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _
omit [Fact p.Prime] in
/-- 归纳证映射与grpOver换序 -/
private theorem algEqOver (g:MvPolynomial ι K) :
    map (algebraMap K L) (grpOver p dep K g) = grpOver p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [grpOver, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [grpOver, aeval_X, map_pow, algMapEqEval]
omit [Fact p.Prime] in
/-- 对h归纳证mvP91与grpOver换序 -/
private theorem mvPEqOver2 (ℓ:L →ₗ[K] K) (h:MvPolynomial ι L) :
    mvP91 ℓ (grpOver p dep L h) = grpOver p dep K (mvP91 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e: ∀ (R:Type) [CommRing R] (c:R), (monomial a c:MvPolynomial ι R) = C c*monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [mvPEqMonomial14, e L c, e K (ℓ c), map_mul, map_mul, grpOver5, grpOver5]
    have h1:(monomial a 1:MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← algEqOver, mul_comm, mvP243, ← monomial_zero', mvPEqMonomial14, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, mvP126, hf, hg, mvP126, map_add]
/-- 归纳得mvP91 ℓ x∈idealDep p c Q -/
private theorem mvPDep (ℓ:L →ₗ[K] K) {c:ℝ} {Q:psIdl K dep} {x:psIdl L dep}
    (hx:x ∈ idealDep p c (map (algebraMap K L) Q)):mvP91 ℓ x ∈ idealDep p c Q := by
  suffices h: ∀ G:psIdl L dep, mvP91 ℓ (G*x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvP45, mul_comm, mvP243]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvP91 ℓ (0:psIdl L dep) = 0 by ext b; simp [mvPEqCoeff4]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, mvP126]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _
/-- 用ha推出MvPIsHom -/
theorem algebraicP:FacMonic2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hExpLeN
  let L := AlgebraicClosure K
  have:CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ':map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L):MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ':map (algebraMap K L) Q ∈ smDep2 p _ L 1 γ := by
    rw [smDep2, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hExpLeN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩: ∃ ℓ:Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvP91 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← mvPEqCoeff4, e]
    rfl
  · rw [mvPEqCoeff4, e, map_zero]
  · rw [← mvPEqOver2]
    exact mvPDep ℓ hmem
end Arithmetic.WittVan
end
end

/- P.M78561 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 分类得PrIsCl arIneq -/
theorem hGGHspan:FacMonic := by
  intro hspecA d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I hI => ?_
  have hdegAux:D p K I Q ∈ smDep p dep K 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind: ∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arIneq d n M) →
      D p K I Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => depIffSupp5.2 fun a ha => by
    have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
    have h2:idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith
  have hsub:ev K dep (ArFm.xiA p n K dep Ξ) (D p K I Q) ∈ smDep p (depA d n) K 1 (M*θ) :=
    depIffSupp.2 fun a ha => (depIffSupp.1 (ArFm.depMemMul hn powerSeriesCoeff_13 hdegAux) a ha).trans hN
  have h0 := hspecA d n M p hp K θ _ hθ hsub fun ω h => ArFm.depMem17 hn ω (hind ω h)
  rw [← ArFm.evalE45 hn z, h0, map_zero]
end Arithmetic.WittVan
end
end
