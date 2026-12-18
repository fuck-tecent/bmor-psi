import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveRankSlices
import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusLimitMaps
import Conjectures.Goldbach.AlreadRationalRadical.CellFiltrationLimits

/-! 在有限性条件下选取有限坐标族，估计单项式支撑分层带来的累计误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M96696 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- 要求SuppTopKy含topA及值域 -/
structure SuppTopKy (n n':M.F) (κ:ℝ≥0) (θ:ℝ) (R:ℕ) (c:BinFm.TSmul M):Prop where
  topA:L2F.IsOpp n n'
  range:c.R = R
  z:c.z = roundedTruncation R ((κ • n).shift θ)
  appA2: ∀ S, L2F.PairingsAt n n' S → L2F.PairingsAt c.z c.z' S
/-- 推出∃c,SuppTopKy n n' κ θ R c -/
theorem exCellIffInvNeZero {n n':M.F} (h:L2F.IsOpp n n') {κ:ℝ≥0} (hκ:κ ≠ 0) (θ:ℝ) (R:ℕ) :
    ∃ c, SuppTopKy n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := cellIff h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩
/-- 构造SuppTopKy所需见证 -/
theorem suppMonomialGe (p:ℕ) [Fact p.Prime] {n n':M.F} (h:L2F.IsOpp n n') (j:ℕ) (θ:ℝ) (ϱ:ℕ) :
    SuppTopKy n n' ((p:ℝ≥0)^j) θ (ϱ*p^j) (suppMonomial3 p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (cellIff h (powNeZero3 p j) θ (ϱ*p^j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩
/-- mapRank与roundedTruncation换序 -/
theorem zIdL (f:M.Sub Unit →o N.Sub Unit) (hvAux ht) (R:ℕ) (κ:ℝ≥0) (θ:ℝ) (n:M.F) :
    L2F.mapRank f hvAux ht (roundedTruncation R ((κ • n).shift θ)) = roundedTruncation R ((κ • L2F.mapRank f hvAux ht n).shift θ) := by
  rw [← L2F.lipschitzOneEq]
  exact congrArg (L2F.discretize 1 0 one_pos) (L2F.stepIteEq2 f hvAux ht R ((κ • n).shift θ))
namespace SuppTopKy
variable {n n':M.F} {κ:ℝ≥0} {θ:ℝ} {R:ℕ} {c:BinFm.TSmul M} (h:SuppTopKy n n' κ θ R c)
include h
/-- 推出L2F.stepCan c.z c.z' x -/
theorem comapBdL {x} (hx:L2F.stepCan n n' x):L2F.stepCan c.z c.z' x := fun a => h.appA2 _ (hx a)
/-- 验证点与超平面的L2F.stepCan -/
theorem comapBd:L2F.stepCan n n' c.z ∧ L2F.stepCan n n' c.z' :=
  h.topA.matNonposMat2 c.topA (h.comapBdL h.topA.constSmul) (h.comapBdL h.topA.constConst)
/-- 传递L2F.stepCan条件 -/
theorem topBd {u u'} (hu:L2F.IsOpp u u') (h₁:L2F.stepCan u u' n) (h₂:L2F.stepCan u u' n') :
    L2F.stepCan u u' c.z ∧ L2F.stepCan u u' c.z' :=
  have := h.topA.matNonposMat2 hu h₁ h₂
  hu.matNonposMat2 c.topA (h.comapBdL this.1) (h.comapBdL this.2)
/-- 点与超平面中有c.z'=y -/
theorem yId9 {y} (hy:L2F.IsOpp c.z y) (hk:L2F.stepCan n n' y):c.z' = y := (c.topA.yE14 hy (h.comapBdL hk)).symm
/-- 构造c.z.step所需见证 -/
theorem step45 (hκ:κ ≠ 0) (a:ℝ):c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, roundedTruncation, L2F.inlEqStep, L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, L2F.stepBd hκ _ _⟩), .inr (.inl rfl)]
/-- 清分母证和同时作上界 -/
theorem filterLeDist (hM:M.mass = 1) (hκ:κ ≠ 0) (hθ: |θ| ≤ 1) {ϱ:ℝ≥0} (hR:(R:ℝ≥0) = κ*ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncate ϱ)+2/κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncate ϱ)+2/κ := by
  have hM':totalRank (M.Sub Unit) = 1 := hM
  have e:dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine L2F.IsOpp.dist11 (valEqZero12 c.topA _) h.topA ((h.topA.sEqStep _).2 ?_) fun a => ?_
    · exact BindD.smul ((h.topA.sEqStep _).1 h.comapBd.2) _
    · exact (h.comapBdL h.topA.constSmul a).smul _
  rw [e, and_self]
  have h₁:dist c.z (((κ • n).shift θ).truncate R) ≤ 1 := by
    simpa only [h.z, roundedTruncation, hM', Real.sqrt_one, mul_one, dist_comm] using
      L2F.distLeMul (θ := 0) one_pos (((κ • n).shift θ).truncate R)
  have h₂:dist (((κ • n).shift θ).truncate R) ((κ • n).truncate R) ≤ 1 := by
    refine ((L2F.lipschitzGtLam _).dist_le_mul _ _).trans ?_
    rwa [L2F.dist14 hM', NNReal.coe_one, one_mul]
  have h₃:dist ((κ • n).truncate R) (κ • n) = κ*dist n (n.truncate ϱ) := by
    rw [hR, L2F.mul66 hκ, RMA.distE, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).shift θ).truncate R) ((κ • n).truncate R) (κ • n)
  have hκ':(0:ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n)/κ := by rw [RMA.distE, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ*dist n (n.truncate ϱ)+2)/κ := by gcongr; linarith
    _ = _ := by field_simp
end SuppTopKy
section hG12
variable (e:BinFm.TSmul M) {x:ℤ → M.F} {R:ℕ}
/-- 选取y满足L2F.stepCan -/
private theorem affEqMap (hx: ∀ m, IntStep (x m) R): ∃ y:M.F, IntStep y R ∧ L2F.stepCan e.z e.z' y ∧
    ∀ m t, y.step t ⊓ iteratedPreimage e m = (x m).step t ⊓ iteratedPreimage e m := by
  have int: ∀ a:ℝ, ((mulMemMap e).sup fun m => (x m).step a ⊓ iteratedPreimage e m) =
      (mulMemMap e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ iteratedPreimage e m := fun a => by simp only [← (hx _).1 a]
  have low:((mulMemMap e).sup fun m => (x m).step (-R) ⊓ iteratedPreimage e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact supEqTop e
  have high:((mulMemMap e).sup fun m => (x m).step (R+1) ⊓ iteratedPreimage e m) = ⊥ := by simp [(hx _).2.2]
  have lmIff:IsL2Fil fun a:ℝ => (mulMemMap e).sup fun m => (x m).step a ⊓ iteratedPreimage e m := by
    refine .lowInt (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a-(⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R+1, high⟩
    have: ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨lmIff.toL2F, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [IsL2Fil.stepEqApp]
    exact supA2 _ fun m => inf_le_right
  rw [IsL2Fil.stepEqApp, supEqBot _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [iteratedEqBot hm, inf_bot_eq]
/-- 由单调性得∃c,SuppStep e c cs -/
theorem exIntMono (cs:ℤ → BinFm.TSmul M) (hR: ∀ m, (cs m).R ≤ R)
    (hk: ∀ m, L2F.stepCan e.z e.z' (cs m).z ∧ L2F.stepCan e.z e.z' (cs m).z'): ∃ c, SuppStep e c cs := by
  obtain ⟨y, int, grpOverEqSpan, hy⟩ := affEqMap e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := affEqMap e fun m => (cs m).isIntIff.mono (hR m)
  refine ⟨⟨y, y', R, L2F.leGtConst (fun a b hab => ?_) ?_, int⟩, ⟨grpOverEqSpan, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine sEqT (e.topA.unfoldNonpos (grpOverEqSpan a) (ky' b)).2 (L2F.mapA2 _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).topA.step11 hab]
  · have mean: ∀ {u:M.F}, L2F.stepCan e.z e.z' u → u.mom1 = ∑ m ∈ mulMemMap e, cPair (L2F.ofLatEl (iteratedPreimage e m)) u := fun hu => by
      simpa [L2F.topEqConst, L2F.matEqMul] using mat189 e.topA.mapAuxL hu
    rw [mean grpOverEqSpan, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).topA.matNonposMat2 e.topA (hk m).1 (hk m).2
    rw [mat393 (hy m), mat393 (hy' m)]
    exact iteratedPreimage3 (cs m).topA swap.1 swap.2 m
end hG12
/-- 组合TSmul数据得到suppMonomial11 -/
def suppMonomial11 (c:BinFm.TSmul M) (k:ℤ):BinFm.TSmul M :=
  ⟨c.z.shift k, c.z'.shift (-k), c.R+k.natAbs, c.topA.natAbsA k, c.int.natAbsA k⟩
/-- 构造L2F.stepCan所需见证 -/
theorem suppMonomial12 {c:BinFm.TSmul M} {n n':M.F} (h:L2F.stepCan n n' c.z ∧ L2F.stepCan n n' c.z') (k:ℤ) :
    L2F.stepCan n n' (suppMonomial11 c k).z ∧ L2F.stepCan n n' (suppMonomial11 c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩
end APF.ResGeo
end
end

/- P.M79976 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {A B:M.Sub Unit}
/-- 要求InsertUnion含comapBdL及wideA -/
structure InsertUnion (A:M.Sub Unit) (c c':BinFm.TSmul M):Prop where
  comapBdL:L2F.PairingsAt c.z c.z' A
  wideA:L2F.PairingsAt c'.z c'.z' A
  z: ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z': ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A
namespace InsertUnion
variable {c c':BinFm.TSmul M} (h:InsertUnion A c c')
include h
/-- 推出InsertUnion A c' c -/
theorem symm:InsertUnion A c' c := ⟨h.wideA, h.comapBdL, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩
/-- 构造InsertUnion所需见证 -/
theorem smul {n:ℕ} (hn:n ≠ 0):InsertUnion A (c.smul n) (c'.smul n) := by
  have hn':(n:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.comapBdL.smul _, h.wideA.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [BinFm.TSmul.smul, L2F.stepBd hn']
  exacts [h.z _, h.z' _]
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {𝔟:SatF M} (hConstBd:𝔟 ≤ SatF.const A)
include hg hConstBd
/-- 由smsSubGt推得transEqConstEq -/
private theorem transEqConstEq (R j:ℕ):𝔟.oneLeVal g c.z R j ⊓ A = 𝔟.oneLeVal g c'.z R j ⊓ A := by
  have suppIdeal:𝔟.suppIdeal g (2*R+1) ≤ piSp fun _ => A := (SatF.iSupMonoSubmSysLe2 hConstBd g _).trans_eq (SatF.constE A hg _)
  have weierstrassPE: ∀ (z:M.F) (a:Fin (2*R+1) → ℝ), 𝔟.suppIdeal g (2*R+1) ⊓ piSp (fun i => z.step (a i)) =
      𝔟.suppIdeal g (2*R+1) ⊓ piSp fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← smsSubGt, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans suppIdeal
  have lead: ∀ X:M.Sub (Fin (2*R+1)), (𝔟.suppIdeal g (2*R+1) ⊓ X).map (coordA K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have:arAct M.W (coordA K _ j) x = ∑ i, coordA K _ j () i • fun _:Unit => x i := by
      funext u
      simp [arEqSum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((iffEquiv _ x).1 (suppIdeal hx.1) i)
  rw [SatF.oneLeVal, SatF.oneLeVal, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), weierstrassPE c.z, weierstrassPE c'.z]
  simp only [h.z]
/-- 比较sub12在c和c'处 -/
private theorem transEqConstLe (hR:c.R = c'.R):𝔟.sub12 g c ≤ 𝔟.sub12 g c' := by
  have le:𝔟.sub12 g c ≤ A :=
    (SatF.iSupInfLeInfRightLe c hConstBd).trans_eq ((SatF.const5 hg c A).trans (c.sId8 h.comapBdL))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le':𝔟.oneLeVal g c.z c.R j ⊓ c.z'.step (j-c.R) ≤ A :=
    (le_iSup (fun j:Fin (2*c.R+1) => 𝔟.oneLeVal g c.z c.R j ⊓ c.z'.step (j-c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.transEqConstEq hg hConstBd, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left
/-- c换成c'不改变sub12 -/
theorem wideMonomialEq:𝔟.sub12 g c = 𝔟.sub12 g c' := by
  let wide:BinFm.TSmul M → ℕ → BinFm.TSmul M := fun c n => ⟨c.z, c.z', c.R+n, c.topA, c.int.mono (Nat.le_add_right _ _)⟩
  have e: ∀ c n, 𝔟.sub12 g (wide c n) = 𝔟.sub12 g c := fun c n =>
    SatF.sMonIsomorphicEq hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H:InsertUnion A (wide c c'.R) (wide c' c.R) := ⟨h.comapBdL, h.wideA, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.transEqConstLe hg hConstBd (add_comm _ _)) (H.symm.transEqConstLe hg hConstBd (add_comm _ _))
end InsertUnion
/-- 改写证行列式非零 -/
private theorem matNeZero3 (s:OnePoint K):(toZeroMat s).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
variable [Infinite K] {Λ:Frobenius K} (j:ℕ) (s:OnePoint K)
/-- 选取i控制RLat.rkDist -/
private theorem sMonBd19 (x:monEnd2 Λ M) {ε:ℝ} (hε:0 < ε) :
    ∃ i 𝔟 h, RLat.rkDist x (monEnd2.gen Λ (j+i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, opTgt⟩ := x.2 ε hε
  have up: ∀ k, ∃ lim3 h', monEnd2.gen Λ (k+f) lim3 h' = monEnd2.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨lim3, h', e⟩ := ih
      exact ⟨lim3.pull Λ, _, by rw [add_right_comm, monEnd2.sfEqMap _ h', e]⟩
  obtain ⟨lim3, h', e⟩ := up j
  exact ⟨f, lim3, h', e ▸ (monEnd2.iffMonotone _ _ ε).2 opTgt⟩
omit [Infinite K] in
/-- 核对coeffEqSupp与gen相等 -/
private theorem genE6 (A:M.Sub Unit) (f:ℕ):monEnd2.coeffEqSupp Λ A = monEnd2.gen Λ f (.const A) (SatF.constEqZero A).1 :=
  monEnd2.ext fun _ => (SatF.constEqS A _).symm
/-- 将sMonEndSub值化为A -/
private theorem sMonEqA {c:BinFm.TSmul M} (h:L2F.PairingsAt c.z c.z' A):monEnd2.sMonEndSub j s c (monEnd2.coeffEqSupp Λ A) = A := by
  rw [genE6 A (j+0), monEnd2.genEqSmul, SatF.const5 (matNeZero3 _)]
  exact (c.smul (Λ.q^0)).sId8 (h.smul ((Λ.q^0:ℕ):ℝ≥0))
/-- c换成c'不改变sMonEndSub -/
theorem InsertUnion.sMonEndSub {c c':BinFm.TSmul M} (h:InsertUnion A c c') {y:monEnd2 Λ M} (hy:y ≤ monEnd2.coeffEqSupp Λ A) :
    monEnd2.sMonEndSub j s c y = monEnd2.sMonEndSub j s c' y := by
  refine RLat.aEqB5 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 _ _))
  obtain ⟨i, 𝔟, fin, opTgt⟩ := sMonBd19 j y (half_pos hε)
  have valuationIff_2:RLat.rkDist y (monEnd2.gen Λ (j+i) _ (fin.degLeN (SatF.constEqZero A).1)) ≤ ε/2 := by
    rw [monEnd2.gen2 _ fin (SatF.constEqZero A).1, ← genE6, ← inf_eq_left.2 hy]
    exact (RLat.relLeAddLe _ _ _).trans opTgt
  have evalBd: ∀ c:BinFm.TSmul M, RLat.rkDist (monEnd2.sMonEndSub j s c y)
      (monEnd2.sMonEndSub j s c (monEnd2.gen Λ (j+i) _ (fin.degLeN (SatF.constEqZero A).1))) ≤ ε/2 := fun c =>
    (RLat.subBd4 (monEnd2.sMonEndSub j s c).monotone (monEnd2.oneEndEq j s c) _ _).trans valuationIff_2
  have h₁ := evalBd c
  have h₂ := evalBd c'
  rw [monEnd2.genEqSmul] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).wideMonomialEq (matNeZero3 _) fun _ => inf_le_right] at h₁
  rw [RLat.supInfCommEq] at h₂
  linarith [RLat.relBd4 (monEnd2.sMonEndSub j s c y) _ (monEnd2.sMonEndSub j s c' y) |>.trans (add_le_add h₁ h₂)]
/-- 改写证核对交与sMonEndSub相等 -/
theorem sMonEnd17 {c:BinFm.TSmul M} (hAB:A ⊓ B = ⊥) (hA:L2F.PairingsAt c.z c.z' A) (hB:L2F.PairingsAt c.z c.z' B)
    {x:monEnd2 Λ M} (hx: ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    monEnd2.sMonEndSub j s c x ⊓ A = monEnd2.sMonEndSub j s c (x ⊓ monEnd2.coeffEqSupp Λ A) := by
  have add: ∀ {S T:M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S+val T := fun {S T} hS hT => by
    rw [← RLat.val_sup_add_val_inf, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), CRL.val_bot, add_zero]
  have sum:val x = val (x ⊓ monEnd2.coeffEqSupp Λ A)+val (x ⊓ monEnd2.coeffEqSupp Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((monEnd2.tendstoGt2 x (monEnd2.coeffEqSupp Λ A)).add (monEnd2.tendstoGt2 x (monEnd2.coeffEqSupp Λ B))).congr fun t => ?_)
    rw [← monEnd2.evalEqEval2 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le: ∀ {A:M.Sub Unit}, L2F.PairingsAt c.z c.z' A → monEnd2.sMonEndSub j s c (x ⊓ monEnd2.coeffEqSupp Λ A) ≤ A := fun hA =>
    ((monEnd2.sMonEndSub j s c).monotone inf_le_right).trans_eq (sMonEqA j s hA)
  have split:monEnd2.sMonEndSub j s c (x ⊓ monEnd2.coeffEqSupp Λ A) ⊔ monEnd2.sMonEndSub j s c (x ⊓ monEnd2.coeffEqSupp Λ B) = monEnd2.sMonEndSub j s c x :=
    RLat.aEqB3
      (sup_le ((monEnd2.sMonEndSub j s c).monotone inf_le_left) ((monEnd2.sMonEndSub j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), monEnd2.oneEndEq, monEnd2.oneEndEq, monEnd2.oneEndEq, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]
/-- 构造step43的见证 -/
theorem step43 {e c c':BinFm.TSmul M} (ξ:monEnd Λ M) (hξ: ∀ t, L2F.stepCan e.z e.z' (ξ.rHBd t))
    (hc:L2F.stepCan e.z e.z' c.z ∧ L2F.stepCan e.z e.z' c.z') (hc':L2F.stepCan e.z e.z' c'.z ∧ L2F.stepCan e.z e.z' c'.z')
    {m:ℤ} (h: ∀ t, c.z.step t ⊓ iteratedPreimage e m = c'.z.step t ⊓ iteratedPreimage e m ∧
      c.z'.step t ⊓ iteratedPreimage e m = c'.z'.step t ⊓ iteratedPreimage e m) (t:ℝ) :
    (ξ.sub12 j s c).step t ⊓ iteratedPreimage e m = (ξ.sub12 j s c').step t ⊓ iteratedPreimage e m := by
  have k := c.topA.matNonposMat2 e.topA hc.1 hc.2
  have k' := c'.topA.matNonposMat2 e.topA hc'.1 hc'.2
  have H:InsertUnion (iteratedPreimage e m) c c' :=
    ⟨iteratedPreimage3 c.topA k.1 k.2 m, iteratedPreimage3 c'.topA k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split: ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ iteratedPreimage e m) ⊔ ((ξ.step t).1 u ⊓ sumSm2 e m) := fun u =>
    sEqPreimage (hξ u t) m
  exact (sMonEnd17 j s (iteratedEqBot2 e m) H.comapBdL (iteratedHz c.topA k.1 k.2 m) split).trans
    ((H.sMonEndSub j s inf_le_right).trans
      (sMonEnd17 j s (iteratedEqBot2 e m) H.wideA (iteratedHz c'.topA k'.1 k'.2 m) split).symm)
/-- 逐点证c'换成c不改变sub12 -/
theorem topHcEq {e c c':BinFm.TSmul M} {cs:ℤ → BinFm.TSmul M} {k:ℤ → ℤ} (hc:SuppStep e c cs)
    (hc':SuppStep e c' fun m => suppMonomial11 (cs m) (k m)) (ξ:monEnd Λ M) (hξ: ∀ t, L2F.stepCan e.z e.z' (ξ.rHBd t))
    (hk: ∀ m, L2F.stepCan e.z e.z' (cs m).z ∧ L2F.stepCan e.z e.z' (cs m).z'):ξ.sub12 j s c' = ξ.sub12 j s c := by
  refine L2F.ext (funext fun t => sEqT (ξ.sMonHz j s c' e.topA hξ hc'.comapBdL.1 hc'.comapBdL.2 t)
    (ξ.sMonHz j s c e.topA hξ hc.comapBdL.1 hc.comapBdL.2 t) fun m _ => ?_)
  rw [step43 j s ξ hξ hc'.comapBdL (suppMonomial12 (hk m) _) (hc'.eq m),
    step43 j s ξ hξ hc.comapBdL (hk m) (hc.eq m), ξ.sMonIsomorphicEq j s (cs m) _ (k m) rfl rfl]
end APF.ResGeo
end
end

/- P.M62258 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
open Set L2F.Flat
/-- 用下取整定义maxMin11 -/
def maxMin11 (R:ℕ) (x:ℝ):ℤ := ⌊max (-(R:ℝ)) (min R x)⌋
/-- 用差刻画k≤maxMin11 R x -/
theorem maxMinIff {R:ℕ} {x:ℝ} {k:ℤ}:k ≤ maxMin11 R x ↔ (k:ℝ) ≤ -R ∨ (k:ℝ) ≤ R ∧ k ≤ x := by
  rw [maxMin11, Int.le_floor, le_max_iff, le_min_iff]
/-- 化简证maxMin11属于Finset.Icc -/
theorem maxMinIcc (R:ℕ) (x:ℝ):maxMin11 R x ∈ Finset.Icc (-(R:ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨maxMinIff.2 (.inl (by simp)), ?_⟩
  rw [maxMin11, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))
/-- 改写得maxMin11 R x=⌊x⌋ -/
theorem maxMin3 {R:ℕ} {x:ℝ} (h: |x| ≤ R):maxMin11 R x = ⌊x⌋ := by
  rw [maxMin11, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
/-- 证明maxMin11 R x:ℝ可测 -/
theorem msGtMaxMin (R:ℕ):Measurable fun x => (maxMin11 R x:ℝ) :=
  (measurable_of_countable (Int.cast:ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
variable {K:Type} [Field K] {M:FMS.{0} K} {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν]
  {Φ:L2F.Flat (M.Sub Unit) ν} {f:Ω → ℝ}
/-- 改写证转换数域验证MemLp -/
private theorem memGtMaxMin (hf:Measurable f) (R:ℕ):MemLp (fun ω => (maxMin11 R (f ω):ℝ)) 2 ν := by
  refine MemLp.of_bound ((msGtMaxMin R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (maxMinIcc R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this
/-- 用congr推出Φ.Rep -/
theorem repGtMaxMin {x:M.F} (hx:Φ.Rep f x) (R:ℕ):Φ.Rep (fun ω => maxMin11 R (f ω)) (roundedTruncation R x) := by
  refine repA2 ((msGtMaxMin R).comp (Φ.measGt hx)) (memGtMaxMin (Φ.measGt hx) R) fun a => ?_
  have mem: ∀ ω, ω ∈ (fun ω => (maxMin11 R (f ω):ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, maxMinIff]
  rw [roundedTruncation, L2F.inlEqStep, L2F.stepE]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.srUniv.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (srIci hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.sr166.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
/-- 要求MatMod含z及z' -/
structure MatMod (Φ:L2F.Flat (M.Sub Unit) ν) (c:BinFm.TSmul M) (μ:Ω → ℤ):Prop where
  z: ∀ t:ℝ, Φ.sr10 {ω | t ≤ μ ω} (c.z.step t)
  z': ∀ t:ℝ, Φ.sr10 {ω | t ≤ -μ ω} (c.z'.step t)
/-- 构造MatMod所需见证 -/
theorem SuppTopKy.maxE {n n':M.F} {κ:ℝ≥0} {θ:ℝ} {R:ℕ} {c:BinFm.TSmul M} (h:SuppTopKy n n' κ θ R c) (hn:Φ.Rep f n)
    (hn':Φ.Rep (fun ω => -f ω) n'):MatMod Φ c fun ω => maxMin11 R (κ*f ω+θ) := by
  have hz:Φ.Rep (fun ω => maxMin11 R (κ*f ω+θ)) c.z := h.z ▸ repGtMaxMin (natAbsA (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.measGt hz).neg (Φ.memLp hz).neg
  exact ⟨srIci hz, h.yId9 (L2F.Flat.topA hz hy) (L2F.Flat.comapBdL hn hn' hy) ▸ srIci hy⟩
variable {e c c':BinFm.TSmul M} {μ φ ψ:Ω → ℤ}
/-- 验证条件集满足Φ.sr10 -/
theorem MatMod.iteratedPreimage (h:MatMod Φ e μ) (m:ℤ):Φ.sr10 {ω | μ ω = m} (iteratedPreimage e m) :=
  ((h.z m).degLeN (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])
omit [IsFiniteMeasure ν] in
/-- MatMod对和的封闭性 -/
theorem MatMod.shift (h:MatMod Φ c φ) (k:ℤ):MatMod Φ (suppMonomial11 c k) fun ω => φ ω+k :=
  ⟨fun t => (h.z (t-k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩
/-- 用外延性传递MatMod条件 -/
theorem SuppStep.maxE {cs:ℤ → BinFm.TSmul M} (h:SuppStep e c cs) (he:MatMod Φ e μ) (hμ: ∀ ω, μ ω ∈ mulMemMap e) {φ:ℤ → Ω → ℤ}
    (hcs: ∀ m, MatMod Φ (cs m) (φ m)):MatMod Φ c fun ω => φ (μ ω) ω := by
  have glue: ∀ {S:M.Sub Unit} {T:ℤ → M.Sub Unit} {E:ℤ → Set Ω}, L2F.PairingsAt e.z e.z' S →
      (∀ m, S ⊓ iteratedPreimage e m = T m ⊓ iteratedPreimage e m) → (∀ m, Φ.sr10 (E m) (T m)) → Φ.sr10 {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [sEqSup hS]
      simp only [eq]
      refine (sr10.srSup _ fun m _ => (hE m).degLeN (he.iteratedPreimage m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.comapBdL.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.comapBdL.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩
/-- 用4*ν.real B控制RLat.rkDist -/
theorem MatMod.stepLeReal [Infinite K] {Λ:Frobenius K} (h:MatMod Φ c φ) (h':MatMod Φ c' ψ) {B:Set Ω} (hB:MeasurableSet B)
    (eq: ∀ ω ∉ B, φ ω = ψ ω) (ξ:monEnd Λ M) (j:ℕ) (s:OnePoint K) (a:ℝ) :
    RLat.rkDist ((ξ.sub12 j s c).step a) ((ξ.sub12 j s c').step a) ≤ 4*ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exMvPS hB
  obtain ⟨T, hT⟩ := Φ.exMvPS hB.compl
  have split: ∀ {E U}, Φ.sr10 E U → LowAct T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.evalEqC]
  refine ξ.stepLeMul j s c c' (hS.isComplMap hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).degLeN hT).isomorphicA (((h'.z a).degLeN hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).degLeN hT).isomorphicA (((h'.z' a).degLeN hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
end APF.ResGeo
end
end

/- P.M75933 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
open Set
/-- 用条件集定义dep6 -/
private def dep6 (J i:ℕ):Set (ℝ × ℝ) := {q | ⌊q.1+(i - ⌊J*(q.1-q.2)⌋)/J⌋ ≠ ⌊q.2+i/J⌋}
/-- 推出MeasurableSet (dep6 J i) -/
private theorem msDep2 (J i:ℕ):MeasurableSet (dep6 J i) := by
  have m:Measurable fun q:ℝ × ℝ => (⌊J*(q.1-q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast:ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
/-- 选取k控制乘J的积 -/
private theorem mulLtAdd3 {J i:ℕ} (hJA:0 < J) {q:ℝ × ℝ} (h:q ∈ dep6 J i) :
    ∃ k:ℤ, J*q.2 < (J*k-i:ℤ) ∧ ((J*k-i:ℤ):ℝ) < J*q.2+1 := by
  have hJ':(0:ℝ) < J := Nat.cast_pos.2 hJA
  have h₁ := Int.floor_le (J*(q.1-q.2))
  have h₂ := Int.lt_floor_add_one (J*(q.1-q.2))
  set m := ⌊J*(q.1-q.2)⌋
  have eyA:J*(q.1+(i-m)/J) = J*q.1+(i-m) := by field_simp
  have ex:J*(q.2+i/J) = J*q.2+i := by field_simp
  have le:q.2+i/J ≤ q.1+(i-m)/J := le_of_mul_le_mul_left (by rw [ex, eyA]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1+(i-m)/J)) hJ'.le
  refine ⟨⌊q.1+(i-m)/J⌋, ?_, ?_⟩ <;> push_cast <;> linarith
/-- 用外延性证onFun两两性质 -/
private theorem pairwiseGtDep {J:ℕ}:Pairwise (Function.onFun Disjoint fun i:Fin J => dep6 J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := mulLtAdd3 i.pos h
  obtain ⟨k', h₃, h₄⟩ := mulLtAdd3 i.pos h'
  have l₁:(J*k-i:ℤ) < J*k'-i'+1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂:(J*k'-i':ℤ) < J*k-i+1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁:((i:ℕ):ℤ) < J := by exact_mod_cast i.2
  have b₂:((i':ℕ):ℤ) < J := by exact_mod_cast i'.2
  have e:k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega
/-- 环化简，将和写作maxMin11值 -/
private theorem sm20 {Q ϱ a b:ℝ} {J R R':ℕ} (hQ:1 ≤ Q) (hR:(R:ℝ) = ϱ*Q) (hR':(R':ℝ) = 2*J*R)
    (i:Fin J) (ha: |a| ≤ ϱ-1) (hb: |b| ≤ ϱ-1) (h:(Q*a, Q * -b) ∉ dep6 J i) {m:ℤ}
    (hm:m = maxMin11 R' (Q*J*(a+b)+0)) :
    maxMin11 R (Q*a+Int.fract ((((i:ℕ):ℝ)-m)/J)) + ⌊(((i:ℕ):ℝ)-m)/J⌋ =
      maxMin11 R (Q * -b+(i:ℕ)/J) := by
  have hJA:(0:ℝ) < J := Nat.cast_pos.2 i.pos
  have bound: ∀ {x θ:ℝ}, |x| ≤ ϱ-1 → 0 ≤ θ → θ ≤ 1 → |Q*x+θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e:Q*J*(a+b)+0 = J*(Q*a-Q * -b) := by ring
  have hV: |J*(Q*a-Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos hJA, hR']
    nlinarith [abs_sub (Q*a) (Q * -b)]
  rw [e, maxMin3 hV] at hm
  rw [maxMin3 (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    maxMin3 (bound (by rwa [abs_neg]) (by positivity) ((div_le_one hJA).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] {Λ:Frobenius K} {α α' β β':M.F}
omit [Infinite K] in
/-- 构造L2F.IsOpp所需见证 -/
theorem ComapStep.matHnEq (H:ComapStep α α' β β'):L2F.IsOpp (APF.RMA.box α β) (APF.RMA.box α' β') ∧ L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') α ∧
    L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') α' := by
  have k := H.stepA3.matNonposMat2 H.hValueEqZero_2 H.comapBdL.1 H.comapBdL.2
  have k₁ := (H.stepA3.sEqStep _).1 k.1
  have k₂ := (H.stepA3.sEqStep _).1 k.2
  obtain ⟨o, par⟩ := RMA.matHnEq H.stepA3 H.hValueEqZero_2 k₁ k₂
  exact ⟨o, (L2F.IsOpp.sEqStep o _).2 (par _ k₁ ((H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constSmul)),
    (L2F.IsOpp.sEqStep o _).2 (par _ k₂ ((H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constConst))⟩
omit [Infinite K] in
/-- 验证点与超平面的L2F.stepCan -/
theorem ComapStep.suppMonomial6 (H:ComapStep α α' β β') {κ θ R e} (he:SuppTopKy (APF.RMA.box α β) (APF.RMA.box α' β') κ θ R e) (j τ ϱ) :
    L2F.stepCan e.z e.z' (suppMonomial3 p H.hValueEqZero_2 j τ ϱ).z ∧ L2F.stepCan e.z e.z' (suppMonomial3 p H.hValueEqZero_2 j τ ϱ).z' :=
  (suppMonomialGe p H.hValueEqZero_2 j τ ϱ).topBd e.topA (he.comapBdL H.matHnEq.2.1) (he.comapBdL H.matHnEq.2.2)
section Flat
variable {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {Φ:L2F.Flat (M.Sub Unit) ν} {a b:Ω → ℝ}
/-- 用条件集定义matAckMem -/
private def matAckMem (a b:Ω → ℝ) (ϱ:ℕ):Set Ω := {ω | (ϱ:ℝ)-1 < |a ω|} ∪ {ω | (ϱ:ℝ)-1 < |b ω|}
/-- 验证点与超平面的MeasurableSet -/
private theorem msSet17 (ha:Measurable a) (hb:Measurable b) (ϱ:ℕ):MeasurableSet (matAckMem a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))
/-- 线性组合证极限为零 -/
private theorem tendstoGtReal4 (ha:Measurable a) (hb:Measurable b) :
    Tendsto (fun ϱ => ν.real (matAckMem a b ϱ)) atTop (𝓝 0) := by
  have anti:Antitone (matAckMem a b) := fun m n h =>
    have le:(m:ℝ)-1 ≤ n-1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (msSet17 ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty: ⋂ ϱ, matAckMem a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
/-- 以乘4的积约束RLat.rkDist -/
private theorem stepLeReal2 (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (ha:Φ.Rep a α)
    (ha':Φ.Rep (fun ω => -a ω) α') (hb:Φ.Rep b β) (hb':Φ.Rep (fun ω => -b ω) β') (ξ:monEnd Λ M)
    (hξ: ∀ t, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (ξ.rHBd t)) (s:OnePoint K) {J:ℕ} (ϱ j:ℕ) (i:Fin J)
    {e c:BinFm.TSmul M} (he:SuppTopKy (APF.RMA.box α β) (APF.RMA.box α' β') ((p:ℝ≥0)^j*J) 0 (2*J*(ϱ*p^j)) e)
    (hc:SuppStep e c fun m => suppMonomial3 p H.hValueEqZero_2 j (Int.fract ((((i:ℕ):ℝ)-m)/J)) ϱ) (t:ℝ) :
    RLat.rkDist ((ξ.sub12 j s c).step t) ((ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ)).step t) ≤
      4*ν.real (matAckMem a b ϱ ∪ (fun ω => ((p:ℝ)^j*a ω, (p:ℝ)^j * -b ω)) ⁻¹' dep6 J i) := by
  have mesAux2 := Φ.measGt ha
  have smAux8 := Φ.measGt hb
  let k:ℤ → ℤ := fun m => if m ∈ mulMemMap e then ⌊(((i:ℕ):ℝ)-m)/J⌋ else 0
  obtain ⟨c', hc'⟩ := exIntMono (R := ϱ*p^j+(mulMemMap e).sup fun m => (k m).natAbs) e
    (fun m => suppMonomial11 (suppMonomial3 p H.hValueEqZero_2 j (Int.fract ((((i:ℕ):ℝ)-m)/J)) ϱ) (k m))
    (fun m => add_le_add (suppMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le (by
      by_cases hm:m ∈ mulMemMap e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => suppMonomial12 (H.suppMonomial6 he j _ ϱ) _
  rw [← topHcEq j s hc hc' ξ (fun t => he.comapBdL (hξ t)) fun m => H.suppMonomial6 he j _ ϱ]
  have maxE := he.maxE (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem: ∀ x, maxMin11 (2*J*(ϱ*p^j)) x ∈ mulMemMap e := fun x => by
    rw [mulMemMap, he.range]
    exact maxMinIcc _ x
  refine (hc'.maxE maxE (fun ω => mem _) fun m => ((suppMonomialGe p H.hValueEqZero_2 j _ ϱ).maxE ha ha').shift (k m)).stepLeReal
    ((suppMonomialGe p hβ j _ ϱ).maxE hb' (by simpa only [neg_neg] using hb))
    ((msSet17 mesAux2 smAux8 ϱ).union ((msDep2 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [matAckMem, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact sm20 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out:p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat
/-- 清分母得√(4*x)≤x/τ+τ -/
private theorem tBd3 {x τ:ℝ} (hx:0 ≤ x) (hτ:0 < τ): √(4*x) ≤ x/τ+τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have:x = x/τ*τ := by field_simp
  nlinarith [sq_nonneg (x/τ-τ)]
set_option maxHeartbeats 900000 in
/-- 选取real75控制0 -/
theorem suppMonomialNe (hM:M.mass = 1) (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (ξ:monEnd Λ M)
    (hξ: ∀ t, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (ξ.rHBd t)) (s:OnePoint K) {ε:ℝ} (hε:0 < ε) :
    ∃ real75 J:ℕ, 0 < J ∧ ∀ ϱ ≥ real75, ∀ j, ∃ (e:BinFm.TSmul M) (c:Fin J → BinFm.TSmul M) (κ:ℝ≥0) (R:ℕ), κ ≠ 0 ∧
      SuppTopKy (APF.RMA.box α β) (APF.RMA.box α' β') κ 0 R e ∧
      (∀ i, SuppStep e (c i) fun m => suppMonomial3 p H.hValueEqZero_2 j (Int.fract ((((i:ℕ):ℝ)-m)/J)) ϱ) ∧
      ∑ i, dist (ξ.sub12 j s (c i)) (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ)) ≤ J*ε := by
  have swap := H.stepA3.matNonposMat2 H.hValueEqZero_2 H.comapBdL.1 H.comapBdL.2
  have comm:L2F.TopConst (fun i:Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.stepA3, H.hValueEqZero_2], fun i j => by
      cases i <;> cases j
      exacts [⟨H.stepA3.constSmul, H.stepA3.constConst⟩, swap, H.comapBdL, ⟨H.hValueEqZero_2.constSmul, H.hValueEqZero_2.constConst⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.repGt2
  obtain ⟨ha, ha'⟩:Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩:Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((L2F.tendstoGtDist2 ξ).eventually_le_const (show 0 < ε/4 by positivity)).exists
  obtain ⟨τ, hτ, hArA⟩: ∃ τ:ℝ, 0 < τ ∧ A*τ ≤ ε/12 := by
    refine ⟨ε/12/(A+1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, hJA⟩ := exists_nat_ge (1/τ^2)
  have hJ₀:(0:ℝ) < J := lt_of_lt_of_le (by positivity) hJA
  obtain ⟨real75, hEventuallyAtTop⟩ := eventually_atTop.1
    ((tendstoGtReal4 (ν := ν) (Φ.measGt ha) (Φ.measGt hb)).eventually_le_const (show 0 < τ^2 by positivity))
  refine ⟨real75, J, Nat.cast_pos.1 hJ₀, fun ϱ hLamBd3 j => ?_⟩
  have hκ:(p:ℝ≥0)^j*J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exCellIffInvNeZero H.matHnEq.1 hκ 0 (2*J*(ϱ*p^j))
  choose c hc using fun i:Fin J => exIntMono e
    (fun m => suppMonomial3 p H.hValueEqZero_2 j (Int.fract ((((i:ℕ):ℝ)-m)/J)) ϱ) (fun m => (suppMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le)
    fun m => H.suppMonomial6 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩: ∃ B:Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p:ℝ)^j*f true ω, (p:ℝ)^j * -f false ω)) ⁻¹' dep6 J i := ⟨_, fun _ => rfl⟩
  have sum: ∑ i, ν.real (B i) ≤ 1 := by
    have mesAux2 := Φ.measGt ha
    have smAux8 := Φ.measGt hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (msDep2 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (pairwiseGtDep ne).preimage _
    rwa [Φ.realEqRank, show totalRank (M.Sub Unit) = 1 from hM] at this
  have term: ∀ i, dist (ξ.sub12 j s (c i)) (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ)) ≤
      ε/2+2*A*(2*τ+ν.real (B i)/τ) := fun i => by
    have h₁ := L2F.distBd77 (stepLeReal2 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [L2F.dist58 (ξ.matMatEq2 j s _), L2F.dist58 (ξ.matMatEq2 j s _), ← hB] at h₁
    have h₂:ν.real (matAckMem (f true) (f false) ϱ ∪ B i)/τ ≤ (τ^2+ν.real (B i))/τ := by
      apply div_le_div_of_nonneg_right _ hτ.le
      exact (measureReal_union_le _ _).trans (add_le_add_left (hEventuallyAtTop ϱ hLamBd3) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := tBd3 (measureReal_nonneg (μ := ν) (s := matAckMem (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0:ℝ) ≤ 2*A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅:(∑ i, ν.real (B i))/τ ≤ J*τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at hJA
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0:ℝ) ≤ 2*A by positivity), mul_le_mul_of_nonneg_left hArA hJ₀.le]
end APF.ResGeo
end
end

/- P.M95271 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- 选取e满足SuppTopKy -/
theorem SuppTopKy.cls2 {V V':M.F} {κ:ℝ≥0} {θ:ℝ} {R:ℕ} {e:BinFm.TSmul M} (he:SuppTopKy V V' κ θ R e)
    (hκ:κ ≠ 0) (d:FMS.LaxHom M N) (hd:L2F.IsOpp (d.mapF V) (d.mapF V')) :
    ∃ e':BinFm.TSmul N, SuppTopKy (d.mapF V) (d.mapF V') κ θ R e' ∧ e'.z = d.mapF e.z ∧ e'.z' = d.mapF e.z' := by
  obtain ⟨e', heAux⟩ := exCellIffInvNeZero hd hκ θ R
  have hz:e'.z = d.mapF e.z := by
    rw [heAux.z, he.z]
    exact (zIdL _ _ _ R κ θ V).symm
  obtain ⟨comapBdL, prod, -⟩ := mat36 d hd he.comapBd.2
  refine ⟨e', heAux, hz, heAux.yId9 (valEqZero68 ?_ ?_) comapBdL⟩
  · rw [hz, matWithEq, matWithEq, (mat21 e.topA).1]
  · rw [hz, matWithEq, ← (mat21 e.topA).2.1]
    exact (L2F.mat311 _ _ _ (by rw [matE, matE V]; exact prod.le) (he.step45 hκ)).le
/-- 将交写作d.app值 -/
theorem iteratedPreimageE3 {e:BinFm.TSmul M} {e':BinFm.TSmul N} (d:FMS.LaxHom M N) (hR:e'.R = e.R) (hz:e'.z = d.mapF e.z)
    (hz':e'.z' = d.mapF e.z') {S:M.Sub Unit} (hS:L2F.PairingsAt e.z e.z' S)
    (hS':L2F.PairingsAt e'.z e'.z' (d.app Unit S)) {m:ℤ} (hm:m ∈ mulMemMap e') :
    d.app Unit S ⊓ iteratedPreimage e' m = d.app Unit (S ⊓ iteratedPreimage e m) := by
  have le: ∀ m, d.app Unit (S ⊓ iteratedPreimage e m) ≤ d.app Unit S ⊓ iteratedPreimage e' m := fun m => by
    rw [iteratedPreimage, iteratedPreimage, hz, hz']
    exact ((d.app Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.app Unit).monotone.map_inf_le _ _))
  have sum: ∑ m ∈ mulMemMap e', val (d.app Unit (S ⊓ iteratedPreimage e m)) = ∑ m ∈ mulMemMap e', val (d.app Unit S ⊓ iteratedPreimage e' m) := by
    rw [← iteratedPreimageE hS', mulMemMap, hR]
    simp only [FMS.subCardEq, d.rank_app]
    exact (iteratedPreimageE hS).symm
  exact (RLat.aEqB3 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => RLat.strictMonotoneLe (le m)).1 sum m hm).ge).symm
set_option maxHeartbeats 900000 in
/-- 逐项证交换两重求和次序 -/
theorem mat609 {ι:Type} [Fintype ι] {e:BinFm.TSmul M} {x y:ι → M.F} {z:M.F}
    (hx: ∀ i, L2F.stepCan e.z e.z' (x i)) (hy: ∀ i, L2F.stepCan e.z e.z' (y i)) (hz:L2F.stepCan e.z e.z' z)
    {σ:ℤ → ι → ι} (hσ: ∀ m, Function.Bijective (σ m))
    (h: ∀ i, ∀ m ∈ mulMemMap e, ∀ t, (x i).step t ⊓ iteratedPreimage e m = (y (σ m i)).step t ⊓ iteratedPreimage e m) :
    ∑ i, cPair (x i) z = ∑ i, cPair (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => L2F.integrableEqStep (x i) z,
    Finset.sum_congr rfl fun i _ => L2F.integrableEqStep (y i) z,
    ← integral_finsetSum _ fun i _ => L2F.intgGtStep2 _ z,
    ← integral_finsetSum _ fun i _ => L2F.intgGtStep2 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, mat189 (hx _ t) hz, mat189 (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine congrArg (fun a : ℝ => a - _) ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => cPair (L2F.ofLatEl ((y i).step t ⊓ iteratedPreimage e m)) z
/-- 使Int.fract与商相等 -/
private theorem atTopIdentity_2P1239 {J:ℕ} (hJA:0 < J) (m:ℤ): ∃ σ:Fin J → Fin J, Function.Bijective σ ∧
    ∀ i:Fin J, Int.fract ((((i:ℕ):ℝ)-m)/J) = ((σ i:ℕ):ℝ)/J := by
  have hJ':(0:ℤ) < J := Nat.cast_pos.2 hJA
  have nonneg: ∀ k:ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i:ℕ)-m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e:(((i:ℕ):ℤ)-m) % J = ((i':ℕ)-m) % J := by
      have := congrArg (fun k:Fin J => ((k:ℕ):ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl
variable [Infinite K] {p:ℕ} [Fact p.Prime] {Λ:Frobenius K} {α α' β β':M.F}
/-- 选取real75控制差 -/
theorem icoGe3 (hM:M.mass = 1) (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (ξ:monEnd Λ M)
    (hξ: ∀ t, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (ξ.rHBd t)) (s:OnePoint K) (d:FMS.LaxHom M N)
    (hd:L2F.IsOpp (d.mapF (APF.RMA.box α β)) (d.mapF (APF.RMA.box α' β'))) (z:N.F)
    (hz:L2F.stepCan (d.mapF (APF.RMA.box α β)) (d.mapF (APF.RMA.box α' β')) z) {ε:ℝ} (hε:0 < ε) :
    ∃ real75:ℕ, ∀ ϱ ≥ real75, ∀ j, ∃ θ ∈ Set.Ico (0:ℝ) 1,
      cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p hβ j θ ϱ))) z-ε ≤ cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p H.hValueEqZero_2 j θ ϱ))) z := by
  have hn := valNN z
  obtain ⟨real75, J, hJA, main⟩ := suppMonomialNe (p := p) hM H hβ ξ hξ s (show 0 < ε/(radius z+1) by positivity)
  refine ⟨real75, fun ϱ hLamBd3 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, opTgt⟩ := main ϱ hLamBd3 j
  obtain ⟨e', heAux, ez, hBp⟩ := he.cls2 hκ d hd
  have hAevalIffEval: ∀ t, L2F.stepCan e.z e.z' (ξ.rHBd t) := fun t => he.comapBdL (hξ t)
  have toSrA := fun i => ξ.sMonHz j s (c i) e.topA hAevalIffEval (hc i).comapBdL.1 (hc i).comapBdL.2
  have isNonarchimedeanFactorial := fun θ => ξ.sMonHz j s (suppMonomial3 p H.hValueEqZero_2 j θ ϱ) e.topA hAevalIffEval (H.suppMonomial6 he j θ ϱ).1
    (H.suppMonomial6 he j θ ϱ).2
  have down: ∀ {x:M.F}, L2F.stepCan e.z e.z' x → L2F.stepCan e'.z e'.z' (d.mapF x) := fun hx => by
    have topA := e'.topA
    rw [ez, hBp] at topA ⊢
    exact (mat36 d topA hx).1
  choose σ hσ fract using atTopIdentity_2P1239 hJA
  have perm: ∑ i, cPair (d.mapF (ξ.sub12 j s (c i))) z =
      ∑ i:Fin J, cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p H.hValueEqZero_2 j ((i:ℕ)/J) ϱ))) z := by
    refine mat609 (fun i => down (toSrA i)) (fun i => down (isNonarchimedeanFactorial _)) (heAux.comapBdL hz) hσ fun i m hm t => ?_
    have hR := heAux.range.trans he.range.symm
    refine (iteratedPreimageE3 d hR ez hBp (toSrA i t) (down (toSrA i) t) hm).trans
      (Eq.trans ?_ (iteratedPreimageE3 d hR ez hBp (isNonarchimedeanFactorial _ t) (down (isNonarchimedeanFactorial _) t) hm).symm)
    rw [step43 j s ξ hAevalIffEval (hc i).comapBdL (H.suppMonomial6 he j _ ϱ) ((hc i).eq m), fract]
  have term: ∀ i:Fin J, cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ))) z-cPair (d.mapF (ξ.sub12 j s (c i))) z ≤
      radius z*dist (ξ.sub12 j s (c i)) (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ)) := fun i => by
    rw [matE _ z, matE _ z, dist_comm]
    refine (matLeDist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (lipschitzWith3 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_:i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small:radius z*(J*(ε/(radius z+1))) ≤ J*ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hJA⟩, Finset.mem_univ _⟩
    (f := fun i:Fin J => cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ))) z-ε)
    (g := fun i:Fin J => cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p H.hValueEqZero_2 j ((i:ℕ)/J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left opTgt hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 hJA)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩
end APF.ResGeo
end
end

/- P.M47331 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M N:FMS.{0} K} {p:ℕ} [Fact p.Prime]
variable {n n':M.F} (h:L2F.IsOpp n n') (j:ℕ) (θ:ℝ) (ϱ:ℕ)
/-- 核验点与超平面中的p -/
theorem suppEqZ:(suppMonomial3 p h j θ ϱ).z = roundedTruncation (ϱ*p^j) ((((p:ℝ≥0)^j) • n).shift θ) :=
  (suppMonomialGe p h j θ ϱ).z
/-- L2F.stepCan对z的封闭性 -/
theorem suppMonomial5 {x} (hx:L2F.stepCan n n' x):L2F.stepCan (suppMonomial3 p h j θ ϱ).z (suppMonomial3 p h j θ ϱ).z' x :=
  (suppMonomialGe p h j θ ϱ).comapBdL hx
/-- 验证点与超平面的L2F.stepCan -/
theorem suppMonomial6:L2F.stepCan n n' (suppMonomial3 p h j θ ϱ).z ∧ L2F.stepCan n n' (suppMonomial3 p h j θ ϱ).z' :=
  (suppMonomialGe p h j θ ϱ).comapBd
/-- 验证p满足L2F.stepCan -/
theorem suppMonomial15 {u u'} (hu:L2F.IsOpp u u') (h₁:L2F.stepCan u u' n) (h₂:L2F.stepCan u u' n') :
    L2F.stepCan u u' (suppMonomial3 p h j θ ϱ).z ∧ L2F.stepCan u u' (suppMonomial3 p h j θ ϱ).z' :=
  (suppMonomialGe p h j θ ϱ).topBd hu h₁ h₂
/-- 改写合并z与z'的条件 -/
theorem appMonomial (φ:M.toSMS.Hom N.toSMS) (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
    (h':L2F.IsOpp (FMS.mapF φ hφ n) (FMS.mapF φ hφ n')) :
    (suppMonomial3 p h' j θ ϱ).z = FMS.mapF φ hφ (suppMonomial3 p h j θ ϱ).z ∧
      (suppMonomial3 p h' j θ ϱ).z' = FMS.mapF φ hφ (suppMonomial3 p h j θ ϱ).z' := by
  have hz:(suppMonomial3 p h' j θ ϱ).z = FMS.mapF φ hφ (suppMonomial3 p h j θ ϱ).z := by
    rw [suppEqZ, suppEqZ]
    exact (zIdL _ _ _ _ _ θ n).symm
  exact ⟨hz, (suppMonomialGe p h' j θ ϱ).yId9 (hz ▸ (cone5 φ hφ).2 (suppMonomial3 p h j θ ϱ).topA)
    ((cone4 φ hφ).2 (suppMonomial6 h j θ ϱ).2)⟩
/-- 线性组合证和同时作上界 -/
theorem distBd129 (hM:M.mass = 1) (hθ:θ ∈ Set.Ico (0:ℝ) 1) :
    dist (((p:ℝ≥0)^j)⁻¹ • (suppMonomial3 p h j θ ϱ).z) n ≤ dist n (n.truncate ϱ)+2/p^j ∧
      dist (((p:ℝ≥0)^j)⁻¹ • (suppMonomial3 p h j θ ϱ).z') n' ≤ dist n (n.truncate ϱ)+2/p^j := by
  simpa using (suppMonomialGe p h j θ ϱ).filterLeDist hM (inv_ne_zero (powNeZero3 p j) ∘ (inv_inv _).trans)
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩) (ϱ := ϱ) (by rw [mul_comm]; simp)
/-- 由截断误差控制距离 -/
theorem distBd138 (_hOne23:M.mass = 1) {x y:M.F} {η:ℝ} (hxy: ∀ t, RLat.rkDist (x.step t) (y.step t) ≤ η)
    (A:ℝ≥0):dist x y ≤ dist x (x.truncate A)+dist y (y.truncate A)+2*A * √η :=
  L2F.distBd77 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β':M.F}
/-- 选取real75控制0 -/
theorem zLeMul (hM:M.mass = 1) (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (ξ:MonotoneZero p M)
    (hξ: ∀ t, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (ξ.rHBd t)) (s:OnePoint K) {ε:ℝ} (hε:0 < ε) :
    ∃ real75 J:ℕ, 0 < J ∧ ∀ ϱ ≥ real75, ∀ j, ∃ (e:BinFm.TSmul M) (c:Fin J → BinFm.TSmul M),
      (∀ S, L2F.PairingsAt (APF.RMA.box α β) (APF.RMA.box α' β') S → L2F.PairingsAt e.z e.z' S) ∧
      (∃ (κ:ℝ≥0) (R:ℕ), e.z = roundedTruncation R (κ • (APF.RMA.box α β))) ∧
      (∀ i, SuppStep e (c i) fun m => suppMonomial3 p H.hValueEqZero_2 j (Int.fract ((((i:ℕ):ℝ)-m)/J)) ϱ) ∧
      ∑ i, dist (ξ.sub12 j s (c i)) (ξ.sub12 j s (suppMonomial3 p hβ j ((i:ℕ)/J) ϱ)) ≤ J*ε := by
  obtain ⟨real75, J, hJA, main⟩ := suppMonomialNe (p := p) hM H hβ ξ hξ s hε
  refine ⟨real75, J, hJA, fun ϱ hLamBd3 j => ?_⟩
  obtain ⟨e, c, κ, R, -, he, hc, opTgt⟩ := main ϱ hLamBd3 j
  exact ⟨e, c, he.appA2, ⟨κ, R, by rw [he.z, L2F.natAbsEqX]⟩, hc, opTgt⟩
/-- 选取real75控制差 -/
theorem icoGe (hM:M.mass = 1) (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (ξ:MonotoneZero p M)
    (hξ: ∀ t, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (ξ.rHBd t)) (s:OnePoint K) (d:FMS.LaxHom M N)
    (hd:L2F.IsOpp (d.mapF (APF.RMA.box α β)) (d.mapF (APF.RMA.box α' β'))) (z:N.F)
    (hz:L2F.stepCan (d.mapF (APF.RMA.box α β)) (d.mapF (APF.RMA.box α' β')) z) {ε:ℝ} (hε:0 < ε) :
    ∃ real75:ℕ, ∀ ϱ ≥ real75, ∀ j, ∃ θ ∈ Set.Ico (0:ℝ) 1, ∃ θ' ∈ Set.Ico (0:ℝ) 1,
      cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p hβ j θ' ϱ))) z-ε ≤ cPair (d.mapF (ξ.sub12 j s (suppMonomial3 p H.hValueEqZero_2 j θ ϱ))) z := by
  obtain ⟨real75, main⟩ := icoGe3 (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨real75, fun ϱ hLamBd3 j => (main ϱ hLamBd3 j).imp fun θ hθ => ⟨hθ.1, θ, hθ⟩⟩
end APF.ResGeo
end
end

/- P.M81784 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I J:Type} [Fintype I] [Fintype J]
/-- 用量化式刻画S.DerMid u -/
theorem iffSubSubalgEnd {S:M.Sub Unit} {u:Module.End K M.W}:S.DerMid u ↔ ∀ w ∈ analyticAtE S, u w ∈ analyticAtE S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
/-- 推出S.DerMid u.1↔S.sub3 u≤S -/
theorem iffSubEnd {ι:Type} [Fintype ι] {S:M.Sub ι} {u:M.toSMS.saEnd}:S.DerMid u.1 ↔ S.sub3 u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
/-- 改写得w∈analyticAtE N↔q w=0 -/
theorem iffIffInfEqBot {P N:M.Sub Unit} {q:Module.End K M.W} (hP: ∀ w, w ∈ analyticAtE P ↔ q w = w)
    (hq: ∀ w, q w ∈ analyticAtE P) (h:IsCompl P N) (hN:N.DerMid q) (w:M.W):w ∈ analyticAtE N ↔ q w = 0 := by
  have zero: ∀ w ∈ analyticAtE N, q w = 0 := fun w hw => subIff11.1 (h.inf_eq_bot ▸ ⟨hq w, iffSubSubalgEnd.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, hvAux, rfl⟩ := addIff6.1 (h.sup_eq_top ▸ wMemSub w)
  rw [map_add, zero v hvAux, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
/-- 用外延性得Commute u q -/
theorem commute32 {P N:M.Sub Unit} {q u:M.toSMS.saEnd} (hq:q*q = q)
    (hP: ∀ w, w ∈ analyticAtE P ↔ q.1 w = w) (hN: ∀ w, w ∈ analyticAtE N ↔ q.1 w = 0) (h:P.DerMid u.1) (h':N.DerMid u.1) :
    Commute u q := by
  have idem: ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (iffSubSubalgEnd.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (iffSubSubalgEnd.1 h' (w-q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
/-- 用trans推出IsCompl -/
theorem isComplStep (c:BinFm.TSmul M) (n:ℤ):IsCompl (c.z.step (n+1:ℤ)) (c.z'.step (-n:ℤ)) := by
  have box := c.int.stepEqIcc c.isIntIff
  rw [c.topA] at box
  constructor
  · have := box 1
    rw [L2F.stepEqBot, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n+1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [L2F.stepEqBot, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n+1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)
namespace SASupp3
/-- 双向比较得F.InlH c f -/
theorem inlH5 (F:SASupp3 M I) {c:BinFm.TSmul M} {f:I → ℤ} (hz: ∀ n:ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz': ∀ a A, (c.z'.step a).DerMid (F.p A)):F.InlH c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.isIntIff.1]
    have h := isComplStep c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := iffIffInfEqBot (fun _ => F.stepIff) (F.zModMem _) h (hz' _ _)
    have le: ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (uLeV fun w hw => wMem4 (F.stepIff.2 (F.univEqW w)) ((e w).1 hw) (by (intros; simp at *; omega)))
      (uLeV fun w hw => (e w).2 (valEqZero53 hw (by (intros; simp at *; omega))))
/-- 双向比较，把S化为F.E -/
theorem sE37 (F:SASupp3 M I) {S:M.Sub Unit} {m:I → ℤ} (hS:F.rkRange m S) {A:ℤ → Set I}
    (h: ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}):S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (uLeV fun w hw => ?_) (F.ackBd10 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.univEqW w, ← F.univE11 m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have:F.p {l | m l = m k} w ∈ analyticAtE (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.zModMem _ w⟩
    rw [h, ← inter2] at this
    exact hALe (stepIffWLe fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (stepIffWLe (Set.singleton_subset_iff.2 hk)) (stepIffWLe (Set.singleton_subset_iff.2 rfl))
/-- 分类得S.DerMid (F.p A) -/
theorem addSum (F:SASupp3 M I) {S:M.Sub Unit} (h: ∀ k, S.DerMid (F.pr k).1) (A:Set I):S.DerMid (F.p A) := by
  refine iffSubSubalgEnd.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [iffSubSubalgEnd.1 (h k) w hw, Submodule.zero_mem _]
/-- 将P值化为F.pr k -/
theorem sumEqEqLeftEq (F:SASupp3 M I) (k:I):F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]
/-- 用积定义inlMemInr -/
def inlMemInr (F:SASupp3 M I) (G:SASupp3 M J) (h: ∀ k l, Commute (F.pr k) (G.pr l)):SASupp3 M (I × J) where
  pr q := F.pr q.1*G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  suppE q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e:q.1 = q'.1
    · rw [G.suppE _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.suppE _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
/-- 逐项，把P化为F.P A -/
theorem sumEqMem (F:SASupp3 M I) (G:SASupp3 M J) (h) (A:Set I):(F.inlMemInr G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, inlMemInr, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
/-- 逐项，把P化为G.P B -/
theorem sumRightEqMem (F:SASupp3 M I) (G:SASupp3 M J) (h) (B:Set J):(F.inlMemInr G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, inlMemInr, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]
/-- 用差定义idemMulSub -/
def idemMulSub (Q:ℕ → M.toSMS.saEnd) (n:ℕ) (h₀:Q 0 = 1) (hn:Q n = 0) (mul: ∀ i j, Q i*Q j = Q (max i j)) :
    SASupp3 M (Fin n) where
  pr i := Q i-Q (i+1)
  idem i := by simp [mul_sub, sub_mul, mul]
  suppE i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i-Q (i+1)), Finset.sum_range_sub', h₀, hn, sub_zero]
/-- 用外延性，把P化为Q k -/
theorem memEqLeDefLe (Q:ℕ → M.toSMS.saEnd) (n:ℕ) (h₀ hn mul) (k:Fin n) :
    (idemMulSub Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, idemMulSub, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k:ℕ) ≤ i then Q i-Q (i+1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k:ℕ) ≤ ·) = Finset.Ico (k:ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end SASupp3
/-- 化简证使乘q的积与q相等 -/
theorem pderivEqAeval (p:ℕ) [Fact p.Prime] {α α':M.F} (h:L2F.IsOpp α α') (t:ℝ) :
    ∃ (q:M.toSMS.saEnd) (y:M.F), q*q = q ∧ (∀ w, w ∈ analyticAtE (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ analyticAtE (y.step 0) ↔ q.1 w = 0) ∧ L2F.stepCan α α' y ∧
      (∀ u u', L2F.IsOpp u u' → L2F.stepCan u u' α → L2F.stepCan u u' α' → L2F.stepCan u u' y) ∧
      ∀ x, L2F.stepCan α α' x → ∀ b, (x.step b).DerMid q.1 := by
  let c := suppMonomial3 p h 0 (1-t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.iccIff
  have st: ∀ x, L2F.stepCan α α' x → ∀ b, (x.step b).DerMid (π 1).1 := fun x hx b =>
    iffSubEnd.2 ((keep _).1 (suppMonomial5 h 0 (1-t) 1 hx b) 1)
  have hR:c.R = 1 := (cellIff h (powNeZero3 p 0) (1-t) (1*p^0)).choose_spec.1.trans (by simp)
  have z₁:c.z.step (0+1:ℤ) = α.step t := by
    rw [suppEqZ, roundedTruncation, L2F.inlEqStep, L2F.stepE, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.isIntIff.2.1
  have hP: ∀ w, w ∈ analyticAtE (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← smsIff5 (idem 1), im, ← z₁, show c.z'.step (-(1:ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := isComplStep c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, iffIffInfEqBot hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (suppMonomial6 h 0 (1-t) 1).2 0), (suppMonomial6 h 0 (1-t) 1).2,
    fun u u' hu h₁ h₂ => (suppMonomial15 h 0 (1-t) 1 hu h₁ h₂).2, st⟩
/-- EtaleCoord含m及a -/
structure EtaleCoord (e:BinFm.TSmul M) (α α':M.F) (ϱ:ℕ) (Γ:Set ℝ) (I:Type) [Fintype I] extends SASupp3 M I where
  m:I → ℤ
  a:I → ℝ
  natAbsLeSubgroup: ∀ k, |m k| ≤ e.R
  invMulCancelMulInvCancMem: ∀ k, a k ∈ Set.Icc (-ϱ:ℝ) ϱ
  iteratedEqStep: ∀ k, toSASupp3.E {l | m l = m k} = iteratedPreimage e (m k)
  comapBdL: ∀ n S, L2F.PairingsAt e.z e.z' S → S.sub3 (toSASupp3.P {l | m l = n}) ≤ S
  le: ∀ s, toSASupp3.E {k | s ≤ a k} ≤ (α.truncate ϱ).step s
  good: ∀ t ∈ Γ, toSASupp3.E {k | t ≤ a k} = (α.truncate ϱ).step t
  midNumbers: ∀ x:M.F, L2F.stepCan e.z e.z' x → L2F.stepCan α α' x → ∀ t A, (x.step t).DerMid (toSASupp3.p A)
/-- 选取F满足S.DerMid -/
theorem exIccPreimage (e:BinFm.TSmul M): ∃ F:SASupp3 M (Finset.Icc (-e.R:ℤ) e.R),
    (∀ k, F.E {k} = iteratedPreimage e k) ∧ ∀ k S, L2F.PairingsAt e.z e.z' S → S.DerMid (F.pr k).1 := by
  obtain ⟨π, idem, suppE, sum, im, -, -, keep⟩ := e.iccIff
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => suppE k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => iffSubEnd.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [SASupp3.E, SASupp3.sumEqEqLeftEq]; exact im k
/-- 选取函数q满足Commute -/
theorem exSubalgEndSubmSys (p:ℕ) [Fact p.Prime] {α α':M.F} (h:L2F.IsOpp α α') (ϱ:ℕ) :
    ∃ q:ℝ → M.toSMS.saEnd, (∀ t, SMS.Sub.sub3 (q t) ⊤ = (α.truncate ϱ).step t) ∧ (∀ t ≤ (-ϱ:ℝ), q t = 1) ∧
      (∀ s t, q s*q t = q (max s t)) ∧ (∀ x, L2F.stepCan α α' x → ∀ t b, (x.step b).DerMid (q t).1) ∧
      ∀ (e:BinFm.TSmul M) (u:M.toSMS.saEnd), L2F.stepCan e.z e.z' α → L2F.stepCan e.z e.z' α' →
        (∀ S, L2F.PairingsAt e.z e.z' S → S.DerMid u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using pderivEqAeval p h
  have self:L2F.stepCan α α' α := (h.sEqStep α).2 (matSmul h)
  have comm: ∀ s t, Commute (q s) (q t) := fun s t =>
    commute32 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul: ∀ s t, s ≤ t → q s*q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (hALe (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q':ℝ → M.toSMS.saEnd := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases: ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have mul': ∀ s t, s ≤ t → q' s*q' t = q' t ∧ q' t*q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have mulEqSub2 := (mul' t t le_rfl).1
    refine SMS.Sub.ext fun x => (smsIff5 mulEqSub2 (w := x ())).trans ?_
    simp only [q', L2F.stepE, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans subIff11.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commute32 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.topA h₁ h₂ 0)), Commute.zero_right u]
/-- 分类证在点与超平面中选取n -/
theorem iccEqSub {q:ℝ → M.toSMS.saEnd} {ϱ:ℝ} (hLamBd3:0 ≤ ϱ) (one: ∀ t ≤ -ϱ, q t = 1)
    (mul: ∀ s t, q s*q t = q (max s t)) {Γ:Set ℝ} (hΓ:(Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n:ℕ) (G:SASupp3 M (Fin n)) (t:Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s-q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩: ∃ T:Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩: ∃ t:Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem: ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have:t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self hLamBd3)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj: ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q:ℕ → M.toSMS.saEnd := fun i => if h:i < T.card then q (t ⟨i, h⟩) else 0
  have hDownE: ∀ i:Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have hDiteEqRight: ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have LatticeSubmoduleCondition:Q 0 = 1 := (hDownE ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have hMulEqMax_2: ∀ i j, Q i*Q j = Q (max i j) := fun i j => by
    by_cases hi:i < T.card
    · by_cases hj:j < T.card
      · rw [hDownE ⟨i, hi⟩, hDownE ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (hDownE _).symm
      · rw [hDiteEqRight j hj, hDiteEqRight (max i j) (by omega), mul_zero]
    · rw [hDiteEqRight i hi, hDiteEqRight (max i j) (by omega), zero_mul]
  refine ⟨_, SASupp3.idemMulSub Q T.card LatticeSubmoduleCondition (hDiteEqRight _ (lt_irrefl _)) hMulEqMax_2, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [SASupp3.memEqLeDefLe, hDownE]
  · by_cases hi:(i:ℕ)+1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (hDownE i) (hDownE ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (hDownE i) (hDiteEqRight _ hi)).trans (sub_zero _))⟩
/-- 选取I满足Nonempty -/
theorem exetaleChart (p:ℕ) [Fact p.Prime] {α α':M.F} (h:L2F.IsOpp α α') (ϱ:ℕ) (e:BinFm.TSmul M)
    (h₁:L2F.stepCan e.z e.z' α) (h₂:L2F.stepCan e.z e.z' α') {Γ:Set ℝ} (hΓ:(Γ ∩ Set.Icc (-ϱ:ℝ) ϱ).Finite) :
    ∃ (I:Type) (_:Fintype I), Nonempty (EtaleCoord e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := exIccPreimage e
  obtain ⟨q, im, one, mul, st, comm⟩ := exSubalgEndSubmSys p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := iccEqSub ϱ.cast_nonneg one mul hΓ
  have hCommute7: ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.sumEqMem G hCommute7
  have right := F.sumRightEqMem G hCommute7
  have pr: ∀ k, (F.inlMemInr G hCommute7).pr k = F.pr k.1*G.pr k.2 := fun _ => rfl
  generalize F.inlMemInr G hCommute7 = H at left right pr
  have cut: ∀ i, H.E {k | t i ≤ t k.2} = (α.truncate ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.addSum fun k => ?_⟩⟩⟩
  · rw [← hF, SASupp3.E, SASupp3.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.addSum (fun k => hF' k S hS) {l | (l:ℤ) = n}
    rw [SASupp3.p, ← left] at this
    exact iffSubEnd.1 this
  · refine H.ackBd10 fun k hk => le_trans (SASupp3.stepIffWLe ?_) ((cut k.2).le.trans ((α.truncate ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs':s ∈ Set.Icc (-ϱ:ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [L2F.stepE, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.top20 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.bot26 fun k hk => h' (le_trans hk (mem _).2)
  · have sq: ∀ s, ∀ w ∈ analyticAtE (x.step b), (q s).1 w ∈ analyticAtE (x.step b) := fun s => iffSubSubalgEnd.1 (st x hx' s b)
    refine iffSubSubalgEnd.2 fun w hw => pr k ▸ iffSubSubalgEnd.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end APF.ResGeo.OpensIsOpen
end
end

/- P.M51411 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I:Type} [Fintype I]
/-- 用条件集定义normLePow -/
def normLePow (Q θ:ℝ):Set ℝ := {t | ∃ v:ℤ, Q*t+θ = v}
/-- 由hvAux推得icc7 -/
theorem icc7 {Q:ℝ} (hQ:0 < Q) (θ a b:ℝ):(normLePow Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q*a+θ⌉ ⌊Q*b+θ⌋).image fun v:ℤ => (v-θ)/Q).subset ?_
  rintro t ⟨⟨v, hvAux⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← hvAux]; gcongr
  · rw [← hvAux]; gcongr
  · simp only [← hvAux]; field_simp; ring
/-- 由单调性证选δ使和式不超η -/
theorem stepBd38 (y:M.F) (G:Finset ℝ) {η:ℝ} (hη:0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t-δ))-val (y.step t)) ≤ η := by
  have one: ∀ t, Tendsto (fun δ => val (y.step (t-δ))-val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (RLat.strictMonotoneLe (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have ballContinuousAt := CRL.isGLBGt (a := fun b:Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at ballContinuousAt
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [RLat.strictMonotoneLe (y.anti (show b.1 ≤ t-δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩
/-- 用和式控制val -/
theorem SASupp3.sumBd112 (F:SASupp3 M I) {J:Type} (G:Finset J) (A:J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.bot26 (by simp), CRL.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.unionLeAdd _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp
/-- 用条件集定义finEqRk -/
def EtaleCoord.finEqRk {e:BinFm.TSmul M} {α α':M.F} {ϱ:ℕ} {Γ:Set ℝ} (C:EtaleCoord e α α' ϱ Γ I) (Γ₀:Set ℝ) (δ:ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t-δ ≤ C.a k ∧ C.a k < t}
/-- 选取δ控制val -/
theorem asIdealE (α α':M.F) (ϱ:ℕ) {Γ₀:Set ℝ} (h₀:(Γ₀ ∩ Set.Icc (-ϱ:ℝ) (ϱ+1)).Finite) {η:ℝ}
    (hη:0 < η): ∃ δ > 0, ∀ (e:BinFm.TSmul M) (Γ:Set ℝ) (I:Type) [Fintype I] (C:EtaleCoord e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.finEqRk Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hLe_2, h⟩ := stepBd38 (α.truncate ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (RLat.strictMonotoneLe (SASupp3.stepIffWLe ?_)) ((C.sumBd112 h₀.toFinset
    fun t => {k | t-δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.invMulCancelMulInvCancMem k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.interEqSub (A := {k | t-δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (RLat.strictMonotoneLe (C.le _)) _
variable {p:ℕ} [Fact p.Prime] {α α':M.F} (h:L2F.IsOpp α α')
/-- 用p^j控制0:ℝ -/
theorem powBd2 (p:ℕ) [Fact p.Prime] (j:ℕ):(0:ℝ) < p^j := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) j
/-- 线性组合，把z化为阶梯值 -/
theorem suppEqStep2 (j:ℕ) {θ:ℝ} (hθ:θ ∈ Set.Ico (0:ℝ) 1) (ϱ:ℕ) (u:ℤ) :
    (suppMonomial3 p h j θ ϱ).z.step u = (α.truncate ϱ).step ((u-θ)/p^j) := by
  have hp := powBd2 p j
  have hp':(p:ℝ≥0)^j ≠ 0 := by exact_mod_cast hp.ne'
  rw [suppEqZ, roundedTruncation, L2F.inlEqStep, L2F.stepE, L2F.stepE, L2F.natAbsEqStep, L2F.stepBd hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key: ∀ v:ℤ, (u-θ ≤ v ↔ (u:ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2]:(u:ℝ) < v+1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ*p^j:ℕ))
  have e₂ := key (ϱ*p^j:ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]
namespace EtaleCoord
variable {e:BinFm.TSmul M} {ϱ:ℕ} {Γ:Set ℝ} (C:EtaleCoord e α α' ϱ Γ I)
/-- 构造C.InlH所需见证 -/
theorem inlGtPow (h₁:L2F.stepCan e.z e.z' α) (h₂:L2F.stepCan e.z e.z' α') (j:ℕ) {θ:ℝ}
    (hθ:θ ∈ Set.Ico (0:ℝ) 1) (hΓ:normLePow (p^j) θ ⊆ Γ) :
    C.InlH (suppMonomial3 p h j θ ϱ) fun k => ⌊p^j*C.a k+θ⌋ := by
  have hp := powBd2 p j
  refine C.inlH5 (fun u => ?_)
    (C.midNumbers _ (suppMonomial15 h j θ ϱ e.topA h₁ h₂).2 (suppMonomial6 h j θ ϱ).2)
  rw [suppEqStep2 h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
/-- 推出C.rkRange C.m S -/
theorem comapBd {S:M.Sub Unit} (hS:L2F.PairingsAt e.z e.z' S):C.rkRange C.m S := fun n =>
  iffSubSubalgEnd.1 (iffSubEnd.2 (C.comapBdL n S hS))
/-- 改写传递C.InlH条件 -/
theorem inlCondGt {c:BinFm.TSmul M} {cs:ℤ → BinFm.TSmul M} (hc:SuppStep e c cs) {f:ℤ → I → ℤ}
    (hf: ∀ k, C.InlH (cs (C.m k)) (f (C.m k))):C.InlH c fun k => f (C.m k) k := fun a =>
  ⟨C.sE37 (C.comapBd (hc.comapBdL.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.iteratedEqStep, (hc.eq _ a).1, (hf k a).1],
    C.sE37 (C.comapBd (hc.comapBdL.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.iteratedEqStep, (hc.eq _ a).2, (hf k a).2]⟩
end EtaleCoord
/-- 用最小值定义signType -/
def signType (r:ℕ) (θ b:ℝ):ℤ := min ⌊r*Int.fract b+θ⌋ (r-1)
/-- 转换数域，把下取整化为和 -/
theorem addEqFract (r:ℕ) (θ b:ℝ): ⌊r*b+θ⌋ = r * ⌊b⌋ + ⌊r*Int.fract b+θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
/-- 整数运算得0≤signType r θ b<r -/
theorem signNonneg {r:ℕ} (hr:0 < r) {θ:ℝ} (hθ:0 ≤ θ) (b:ℝ):0 ≤ signType r θ b ∧ signType r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
/-- 整数运算，把下取整化为和 -/
theorem addEqType3 {r:ℕ} {θ b:ℝ} (h:r*Int.fract b+θ < r): ⌊r*b+θ⌋ = r * ⌊b⌋ + signType r θ b := by
  have: ⌊r*Int.fract b+θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [addEqFract, signType, min_eq_left (by omega)]
/-- 把下取整化为和 -/
theorem addEqType2 {r:ℕ} (hr:0 < r) (b:ℝ): ⌊r*b+0⌋ = r * ⌊b⌋ + signType r 0 b :=
  addEqType3 (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
/-- 选取s控制Int.fract b -/
theorem fractEqV {r:ℕ} (hr:0 < r) {θ b b':ℝ} (h:signType r θ b < signType r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v:ℤ, r*s+θ = v := by
  have hr':(0:ℝ) < r := Nat.cast_pos.2 hr
  have h₁: ⌊r*Int.fract b+θ⌋ < signType r θ b' := by unfold signType at h ⊢; omega
  have h₂:signType r θ b' ≤ ⌊r*Int.fract b'+θ⌋ := min_le_left _ _
  refine ⟨(signType r θ b'-θ)/r, ?_, ?_, signType r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
/-- 推出Int.fract b'-2/r≤Int.fract b -/
theorem fractBd {r:ℕ} (hr:0 < r) {θ b b':ℝ} (hθ:θ ∈ Set.Ico (0:ℝ) 1)
    (h:signType r θ b' ≤ signType r θ b):Int.fract b'-2/r ≤ Int.fract b := by
  have hr':(0:ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂:r*Int.fract b'-1 ≤ signType r θ b' := by
    rw [signType, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r*Int.fract b'+θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]
namespace EtaleCoord
variable {e:BinFm.TSmul M} {ϱ:ℕ} {Γ Γ₀:Set ℝ} (C:EtaleCoord e α α' ϱ Γ I) {N:ℝ} {δ:ℝ}
/-- 线性组合得k∈C.finEqRk Γ₀ δ -/
theorem kMem8 (hN:1 ≤ N) (hδ:0 ≤ δ) {k:I} {s:ℝ} (h₁:Int.fract (N*C.a k) < s)
    (h₂:s-δ ≤ Int.fract (N*C.a k)) (h₃:(⌊N*C.a k⌋ + s)/N ∈ Γ₀):k ∈ C.finEqRk Γ₀ δ := by
  have hN':0 < N := by linarith
  have := Int.floor_add_fract (N*C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
/-- 清分母比较signType的取值 -/
theorem signTypeE4 (hN:1 ≤ N) {r r':ℕ} (hr:0 < r) (hr':0 < r') {θ θ':ℤ → ℝ}
    (hIcoMem: ∀ m, θ' m ∈ Set.Ico (0:ℝ) 1) (hΓ: ∀ k, normLePow (N*r) (θ (C.m k)) ⊆ Γ₀) (hδ:2/(r':ℝ) ≤ δ) :
    ∀ k ∉ C.finEqRk Γ₀ δ, ∀ l, C.m l = C.m k →
      signType r' (θ' (C.m l)) (N*C.a l) ≤ signType r' (θ' (C.m k)) (N*C.a k) →
      signType r (θ (C.m l)) (N*C.a l) ≤ signType r (θ (C.m k)) (N*C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, hvAux⟩ := fractEqV hr lt
  refine C.kMem8 hN (le_trans (by positivity) hδ) h₁ (by linarith [fractBd hr' (hIcoMem _) h])
    (hΓ k ⟨r * ⌊N*C.a k⌋ + v, ?_⟩)
  have:N ≠ 0 := by positivity
  push_cast
  rw [← hvAux]; field_simp; ring
/-- 清分母，把下取整化为和 -/
theorem addEqType (hN:1 ≤ N) {r:ℕ} (hr:0 < r) {θ:ℝ} (hθ:θ ∈ Set.Ico (0:ℝ) 1) (hΓ:normLePow N 0 ⊆ Γ₀)
    (hδ:2/(r:ℝ) ≤ δ) {k:I} (hk:k ∉ C.finEqRk Γ₀ δ) :
    ⌊r*(N*C.a k)+θ⌋ = r * ⌊N*C.a k⌋ + signType r θ (N*C.a k) := by
  refine addEqType3 (not_le.1 fun h => hk ?_)
  have hr':(0:ℝ) < r := Nat.cast_pos.2 hr
  refine C.kMem8 hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N*C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have:N ≠ 0 := by positivity
    push_cast; field_simp; ring
/-- 用ϱ*p^f:ℕ控制绝对值 -/
theorem powBd187 (f:ℕ) (k:I): |⌊(p:ℝ)^f*C.a k⌋| ≤ (ϱ*p^f:ℕ) := by
  have hp := powBd2 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.invMulCancelMulInvCancMem k).1, (C.invMulCancelMulInvCancMem k).2]
/-- 验证和满足C.InlH -/
theorem inlGtType (h₁:L2F.stepCan e.z e.z' α) (h₂:L2F.stepCan e.z e.z' α') (f i:ℕ)
    (hΓ:normLePow (p^(f+i)) 0 ⊆ Γ):C.InlH (suppMonomial3 p h (f+i) 0 ϱ) fun k =>
      (p^i:ℕ) * ⌊(p:ℝ)^f*C.a k⌋ + signType (p^i) 0 (p^f*C.a k) := by
  convert C.inlGtPow h h₁ h₂ (f+i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← addEqType2 (pow_pos (Fact.out:p.Prime).pos i)]
  congr 1
  push_cast; ring
end EtaleCoord
/-- 选取i₀控制2/((p^i:ℕ):ℝ) -/
theorem powGe3 (p:ℕ) [Fact p.Prime] {δ:ℝ} (hδ:0 < δ): ∃ i₀, ∀ i ≥ i₀, 2/((p^i:ℕ):ℝ) ≤ δ := by
  have hp:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
/-- normLePow包含于normLePow -/
theorem powInc (p f i:ℕ):normLePow (p^f) 0 ⊆ normLePow (p^(f+i)) 0 := by
  rintro t ⟨v, hvAux⟩
  refine ⟨p^i*v, ?_⟩
  push_cast
  rw [← hvAux]; ring
end APF.ResGeo.OpensIsOpen
end
end

/- P.M50273 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I:Type} [Fintype I]
/-- 用和控制RLat.rkDist -/
theorem SASupp3.subBd2 (F:SASupp3 M I) {x h w₀ w w' c':I → ℤ} {Y:M.Sub Unit} (hY:F.rkRange h Y) {s:Finset ℤ}
    (hs: ∀ k, (-x) k ∈ s) (hc': ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀:Set I}
    (H: ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀: ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    RLat.rkDist (F.grA (-x) (F.grA w' Y)) (F.grA c' (F.grA (-x) (F.grA w Y))) ≤ 4*val (F.E B) +
      2*(subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grA (-x) (F.grA w' Y)) -
        subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grA (-x) (F.grA w₀ Y)) +
        s.card*(4*val (F.E B))+s.card*(4*val (F.E B₀))) := by
  have opTgt := SASupp3.mulBd95 hY H
  have distLeMul2 := SASupp3.mulBd95 hY H₀
  have card:(0:ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.subSubLe (-x) _ _).trans opTgt
  have h₂ := F.subCardBd3 (-x) w' (F.grA w Y) s hs
  have h₃ := (subCardLeCard (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left opTgt card)
  have h₄ := (subCardLeCard (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left distLeMul2 card)
  have h₅ := F.subCardBd w (F.grA w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [SASupp3.tBdHzEq (F.tComap x _) hc', F.subCardE, F.subCardE]
  rw [RLat.supInfCommEq] at h₁
  linarith [RLat.relBd4 (F.grA (-x) (F.grA w' Y)) (F.grA (-x) (F.grA w' (F.grA w Y)))
    (F.grA w' (F.grA (-x) (F.grA w Y)))]
variable (K) (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 以p^i为首项构造powPosOut4 -/
def powPosOut4 (i:ℕ):Frobenius K :=
  ⟨p^i, pow_pos (Fact.out:p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
/-- 对s归纳，把up化为down -/
theorem valBd37 (f i:ℕ) (s:OnePoint K) :
    (powPosOut4 K p i).up 1 ((Frobenius.ofPerfectRing K p).down (f+i) s) = (Frobenius.ofPerfectRing K p).down f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
/-- 把down化为0:K -/
theorem valBd36 (f:ℕ):(Frobenius.ofPerfectRing K p).down f (0:K) = (0:K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
/-- 把up化为0:K -/
theorem oneZeroEq (i:ℕ):(powPosOut4 K p i).up 1 (0:K) = (0:K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)
variable [Infinite K]
/-- 核对sMonEndSub与sub12相等 -/
theorem sMonEqPull (f i:ℕ) {X:SatF M} (hX:X.HasDeg) (c:BinFm.TSmul M) :
    monEnd2.sMonEndSub (f+i) (0:K) c (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX) = (X.pull (powPosOut4 K p i)).sub12 (toZeroMat (0:K)) c := by
  have det:(toZeroMat ((0:K):OnePoint K)).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
  have hX':(X.pull (powPosOut4 K p i)).HasDeg := (X.pull2 _).2.1.2 hX
  have e:monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX = monEnd2.gen (Frobenius.ofPerfectRing K p) (f+i+0) _ hX' := monEnd2.ext fun s => by
    change X.fiber _ = (X.pull (powPosOut4 K p i)).fiber _
    rw [SatF.pull3 _ _ _ (valNeZero4 _), ← Frobenius.suppMonomialEq2, add_zero, valBd37]
  rw [e, monEnd2.genEqSmul, valBd36]
  exact SatF.sMonIsomorphicEq det _ c det (one_smul K _).symm _ 0 (by simp [TSmul.smul]) (by simp [TSmul.smul])
/-- 核对sMonEndSub与F.grA相等 -/
theorem SASupp3.sMonEnd5 {F:SASupp3 M I} {x w:I → ℤ} {R:ℕ} (hx: ∀ k, |x k| ≤ R) (f i:ℕ) {X:SatF M}
    (hX:X.HasDeg) (hw: ∀ k, 0 ≤ w k ∧ w k < (p^i:ℕ)) {c:BinFm.TSmul M}
    (hc:F.InlH c fun k => (p^i:ℕ)*x k+w k):monEnd2.sMonEndSub (f+i) (0:K) c (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX) =
      F.grA (-x) (F.grA w (F.sub91 x R (X.suppIdeal (toZeroMat (0:K)) _))) := by
  rw [sMonEqPull, SASupp3.pullE4 hx X (powPosOut4 K p i) _ hw hc, oneZeroEq]
end APF.ResGeo.OpensIsOpen
end
end

/- P.M12266 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α':M.F} (h:L2F.IsOpp α α') {ϱ:ℕ}
/-- 由subCard构造subStep -/
def subStep (ϱ f:ℕ) (x:monEnd2 (Frobenius.ofPerfectRing K p) M) (i:ℕ):ℝ :=
  subCard (fun n => (suppMonomial3 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ*p^f:ℕ)) (ϱ*p^f:ℕ))
    (monEnd2.sMonEndSub (f+i) (0:K) (suppMonomial3 p h (f+i) 0 ϱ) x)
/-- 用和控制RLat.rkDist -/
theorem sMonBd17 {I:Type} [Fintype I] {e c:BinFm.TSmul M} {Γ Γ₀ Γ₁:Set ℝ} (C:EtaleCoord e α α' ϱ Γ I)
    (h₁:L2F.stepCan e.z e.z' α) (h₂:L2F.stepCan e.z e.z' α') {f i₀ i i':ℕ} {τ:ℤ → ℝ}
    (hτ: ∀ m, τ m ∈ Set.Ico (0:ℝ) 1) (hc:SuppStep e c fun m => suppMonomial3 p h (f+i) (τ m) ϱ) {X:SatF M}
    (hX:X.HasDeg) (hXe: ∀ u:M.toSMS.saEnd, (∀ S, L2F.PairingsAt e.z e.z' S → S.sub3 u ≤ S) →
      ∀ q, (X.b q).sub3 u ≤ X.b q)
    (g₀:normLePow (p^(f+i₀)) 0 ⊆ Γ₀) (g₁: ∀ k, normLePow (p^(f+i)) (τ (C.m k)) ⊆ Γ₁)
    (g':normLePow (p^(f+i')) 0 ⊆ Γ) (s₀:Γ₀ ⊆ Γ) (s₁:Γ₁ ⊆ Γ) {δ₀ δ₁ β:ℝ} (hδ₀:2/((p^i:ℕ):ℝ) ≤ δ₀)
    (hδ₁:2/((p^i':ℕ):ℝ) ≤ δ₁) (b₀:val (C.E (C.finEqRk Γ₀ δ₀)) ≤ β) (b₁:val (C.E (C.finEqRk Γ₁ δ₁)) ≤ β) :
    RLat.rkDist (monEnd2.sMonEndSub (f+i') (0:K) (suppMonomial3 p h (f+i') 0 ϱ) (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))
      ((suppMonomial3 p h (f+i') 0 ϱ).sub27 Unit (monEnd2.sMonEndSub (f+i) (0:K) c (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤
      (8+16*(2*(ϱ*p^f:ℕ)+1))*β +
        2*(subStep h ϱ f (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX) i'-subStep h ϱ f (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX) i₀) := by
  have pos: ∀ n, 0 < p^n := pow_pos (Fact.out:p.Prime).pos
  have hN:(1:ℝ) ≤ p^f := by exact_mod_cast pos f
  have zero:(0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl, one_pos⟩
  have sub11 := (powInc p f i₀).trans g₀
  have hx := C.powBd187 (p := p) f
  have inlDep := C.inlGtType h h₁ h₂ f i₀ (g₀.trans s₀)
  have coeffEqAeval := C.inlGtType h h₁ h₂ f i' g'
  have hUnionInterDistribRight := C.inlGtPow h h₁ h₂ f zero (sub11.trans s₀)
  have rep := C.inlCondGt hc (f := fun m k => ⌊p^(f+i)*C.a k+τ m⌋) fun k =>
    C.inlGtPow h h₁ h₂ (f+i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, hUnionInterDistribRight_2⟩ := C.exSuppInl fun k =>
    (p^i:ℕ) * ⌊(p:ℝ)^f*C.a k⌋ + signType (p^i) (τ (C.m k)) (p^f*C.a k)
  have opTgt:RLat.rkDist (monEnd2.sMonEndSub (f+i) (0:K) d (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))
      (monEnd2.sMonEndSub (f+i) (0:K) c (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX)) ≤ 4*val (C.E (C.finEqRk Γ₀ δ₀)) := by
    rw [sMonEqPull, sMonEqPull]
    refine C.stepLeMul hUnionInterDistribRight_2 rep (fun k hk => ?_) _ (by rw [matEqOne2]; exact one_ne_zero)
    rw [← C.addEqType hN (pos i) (hτ _) sub11 hδ₀ hk]
    congr 1
    push_cast; ring
  have comapBd:C.rkRange C.m (C.sub91 (fun k => ⌊(p:ℝ)^f*C.a k⌋) (ϱ*p^f) (X.suppIdeal (toZeroMat (0:K)) _)) :=
    SASupp3.hsSumIff fun m => smsSub11 X (by rw [C.mulEqInter2, Set.inter_self])
      (fun q => iffSubEnd.2 (hXe _ (C.comapBdL m) q)) _ _
  have core := C.subBd2 (x := fun k => ⌊(p:ℝ)^f*C.a k⌋) comapBd
    (s := Finset.Icc (-(ϱ*p^f:ℕ)) (ϱ*p^f:ℕ))
    (c' := fun k => (p^i':ℕ) * ⌊(p:ℝ)^f*C.a k⌋ + signType (p^i') 0 (p^f*C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.signTypeE4 hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.signTypeE4 hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps:(fun n:ℤ => (suppMonomial3 p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p:ℝ)^f*C.a k⌋) k} := funext fun n => by
    simp only [(hUnionInterDistribRight n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← SASupp3.sMonEnd5 p hx f i₀ hX (fun k => signNonneg (pos _) le_rfl _) inlDep,
    ← SASupp3.sMonEnd5 p hx f i' hX (fun k => signNonneg (pos _) le_rfl _) coeffEqAeval,
    ← SASupp3.sMonEnd5 p hx f i hX (fun k => signNonneg (pos _) (hτ _).1 _) hUnionInterDistribRight_2, ← steps] at core
  have card:((Finset.Icc (-(ϱ*p^f:ℕ):ℤ) (ϱ*p^f:ℕ)).card:ℝ) = 2*(ϱ*p^f:ℕ)+1 := by
    rw [Int.card_Icc, show ((ϱ*p^f:ℕ):ℤ)+1 - -(ϱ*p^f:ℕ) = (2*(ϱ*p^f)+1:ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [coeffEqAeval.sub27, subStep, subStep]
  have L:(0:ℝ) ≤ 2*(ϱ*p^f:ℕ)+1 := by positivity
  refine (RLat.relBd4 _ _ _).trans ((add_le_add core ((C.subSubLe _ _ _).trans opTgt)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]
/-- 线性组合证明sMonBd2 -/
theorem sMonBd2 (ϱ f:ℕ) {X:SatF M} (hX:X.HasDeg) {η:ℝ} (hη:0 < η) :
    ∀ᶠ j in atTop, ∀ (e c:BinFm.TSmul M) (τ:ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0:ℝ) 1) →
      (∀ u:M.toSMS.saEnd, (∀ S, L2F.PairingsAt e.z e.z' S → S.sub3 u ≤ S) → ∀ q, (X.b q).sub3 u ≤ X.b q) →
      L2F.stepCan e.z e.z' α → L2F.stepCan e.z e.z' α' → SuppStep e c (fun m => suppMonomial3 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        RLat.rkDist (monEnd2.sMonEndSub j' (0:K) (suppMonomial3 p h j' 0 ϱ) (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))
          ((suppMonomial3 p h j' 0 ϱ).sub27 Unit (monEnd2.sMonEndSub j (0:K) c (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤ η := by
  have bdd:BddAbove (Set.range (subStep h ϱ f (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => maxLeLog _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, subStep h ϱ f (monEnd2.gen (Frobenius.ofPerfectRing K p) f X hX) i)
    (show 0 < η/4 by positivity))
  obtain ⟨L, hL⟩: ∃ L:ℝ, L = 8+16*(2*(ϱ*p^f:ℕ)+1) := ⟨_, rfl⟩
  have hL':0 < L := by rw [hL]; positivity
  have hβ:0 < η/2/L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := asIdealE α α' ϱ (icc7 (powBd2 p (f+i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := powGe3 p hδ₀
  filter_upwards [eventually_ge_atTop (f+i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin: ∀ a b, ((⋃ m ∈ Set.Icc (-e.R:ℤ) e.R, normLePow (p^(f+i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => icc7 (powBd2 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := asIdealE α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := powGe3 p hδ₁
  filter_upwards [eventually_ge_atTop (f+i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := exetaleChart p h ϱ e h₁ h₂ (Γ := normLePow (p^(f+i')) 0 ∪ (normLePow (p^(f+i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R:ℤ) e.R, normLePow (p^(f+i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (icc7 (powBd2 p _) _ _ _).union ((icc7 (powBd2 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := normLePow (p^(f+i₀)) 0)).trans (Set.subset_union_right
    (s := normLePow (p^(f+i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R:ℤ) e.R, normLePow (p^(f+i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := normLePow (p^(f+i₀)) 0)).trans (Set.subset_union_right
    (s := normLePow (p^(f+i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R:ℤ) e.R, normLePow (p^(f+i)) (τ m)))
  refine (sMonBd17 h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => normLePow (p^(f+i)) (τ m)) (abs_le.1 (C.natAbsLeSubgroup k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end APF.ResGeo.OpensIsOpen
end
end

/- P.M38068 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 将dist化为距离 -/
theorem dist151 {L L':Type*} [CRL L] [CRL L'] {x:L2F L} {y:L2F L'} (h:x.rankMes = y.rankMes) (A:ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, L2F.distEqMax, L2F.distEqMax, h]
/-- 分类时用b控制sub3 -/
theorem stepBd56 (T:Finset (OnePoint K)) (z:OnePoint K → M.F) (R:ℕ) (u:M.toSMS.saEnd)
    (hu: ∀ v ∈ T, ∀ a, ((z v).step a).sub3 u ≤ (z v).step a) (a:ℝ) (q:ℕ) :
    (((dPoints T z R).saturatedFil.step a).b q).sub3 u ≤ ((dPoints T z R).saturatedFil.step a).b q := by
  refine (stepNe _ u fun v b => ?_).2.1 _ q
  simp only [dPoints, roundedTruncation, L2F.inlEqStep, L2F.stepE]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact iffSubEnd.1 fun _ hx =>
      SMS.Sub.subIff3.2 (funext fun i => by rw [SMS.Sub.subIff3.1 hx]; exact map_zero _)
/-- 用b控制sub3 -/
theorem valBdBd4 (T:Finset (OnePoint K)) (z:OnePoint K → M.F) (f:ℕ) (u:M.toSMS.saEnd)
    (hu: ∀ v ∈ T, ∀ a, ((z v).step a).sub3 u ≤ (z v).step a) (a:ℝ) (q:ℕ) :
    (((frobD (Frobenius.ofPerfectRing K p) T z f).saturatedFil.step a).b q).sub3 u ≤ ((frobD (Frobenius.ofPerfectRing K p) T z f).saturatedFil.step a).b q := by
  refine stepBd56 _ _ _ u (fun v hvAux b => ?_) a q
  simp only [Finset.mem_image] at hvAux
  obtain ⟨w, hw, rfl⟩ := hvAux
  rw [Frobenius.sId5, L2F.stepBd ((Frobenius.ofPerfectRing K p).starPos f).ne']
  exact hu w hw _
/-- 多项式估算证明distBd151 -/
theorem distBd151 (hM:M.mass = 1) {α α':M.F} (h:L2F.IsOpp α α') (ϱ f:ℕ) (b:SaturatedFil M) {t:ℝ≥0} (ht:t ≠ 0)
    {ε:ℝ} (hε:0 < ε): ∀ᶠ j in atTop, ∀ (e c:BinFm.TSmul M) (τ:ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0:ℝ) 1) →
      (∀ u:M.toSMS.saEnd, (∀ S, L2F.PairingsAt e.z e.z' S → S.sub3 u ≤ S) →
        ∀ a q, ((b.step a).b q).sub3 u ≤ (b.step a).b q) →
      L2F.stepCan e.z e.z' α → L2F.stepCan e.z e.z' α' → SuppStep e c (fun m => suppMonomial3 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (monEnd.sub12 (t • b.sMonEnd3 (Frobenius.ofPerfectRing K p) f) j' (0:K) (suppMonomial3 p h j' 0 ϱ))
          ((suppMonomial3 p h j' 0 ϱ).valPolyLe.mapF (monEnd.sub12 (t • b.sMonEnd3 (Frobenius.ofPerfectRing K p) f) j (0:K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((L2F.tendstoGtDist2 (t • b.sMonEnd3 (Frobenius.ofPerfectRing K p) f)).eventually_le_const
    (show 0 < ε/4 by positivity)).exists
  have hη:0 < ε/(4*(A+1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X:Set.range b.step =>
    sMonBd2 (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X:Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (distBd138 hM (η := (ε/(4*(A+1)))^2) (fun a => ?_) A).trans ?_
  · have step:(t • b.sMonEnd3 (Frobenius.ofPerfectRing K p) f).step a = monEnd2.gen _ f (b.step (a/t)) (b.deg _) := L2F.stepBd ht _ a
    have := hj' ⟨_, a/t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist151 (monEnd.matMatEq2 ..),
      dist151 (x := FMS.LaxHom.mapF ..) ((L2F.stepIdEq ..).trans (monEnd.matMatEq2 ..)),
      Real.sqrt_sq hη.le]
    have:2*(A:ℝ)*(ε/(4*(A+1))) ≤ ε/2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end APF.ResGeo.OpensIsOpen
end
end

/- P.M66834 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] [Infinite K] {M N:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 选取j₀控制距离 -/
theorem distGe4 (hM:M.mass = 1) (T:Finset (OnePoint K)) (z:OnePoint K → M.F) {α α':M.F}
    (h:L2F.IsOpp α α') (ϱ:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c:BinFm.TSmul M) (τ:ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0:ℝ) 1) →
      (∀ v ∈ T, L2F.stepCan e.z e.z' (z v)) → L2F.stepCan e.z e.z' α → L2F.stepCan e.z e.z' α' →
      SuppStep e c (fun m => suppMonomial3 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((sm34 p T z).sub12 j' (0:K) (suppMonomial3 p h j' 0 ϱ))
          ((suppMonomial3 p h j' 0 ϱ).valPolyLe.mapF ((sm34 p T z).sub12 j (0:K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendstoGtBd p T z)) (ε/3) (by positivity)).exists
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 (OpensIsOpen.distBd151 hM h ϱ f (frobD (Frobenius.ofPerfectRing K p) T z f).saturatedFil
    (inv_ne_zero ((Frobenius.ofPerfectRing K p).starPos f).ne') (show 0 < ε/3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hMulLeAdd j hj e c τ hτ
    (fun u hu => OpensIsOpen.valBdBd4 T z f u fun v hvAux a => hu _ (hz v hvAux a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((monEnd.distBd68 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((L2F.lipschitzWithA _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (monEnd.distBd68 ..).trans hf.le
/-- 选取ϱ控制距离 -/
theorem icoGe2 (hM:M.mass = 1) (T:Finset (OnePoint K)) (z:OnePoint K → M.F) {α α' β β':M.F}
    (H:ComapStep α α' β β') (hβ:L2F.IsOpp β' β) (hz: ∀ v ∈ T, L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') (z v)) {ε:ℝ}
    (hε:0 < ε) (j₀ real75:ℕ): ∃ ϱ ≥ real75, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0:ℝ) 1,
      dist ((sm34 p T z).sub12 j' (0:K) (suppMonomial3 p H.hValueEqZero_2 j' 0 ϱ))
        ((suppMonomial3 p H.hValueEqZero_2 j' 0 ϱ).valPolyLe.mapF ((sm34 p T z).sub12 j (0:K) (suppMonomial3 p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨hMulLeMulE, hStepBd⟩ := matNonposMat H.stepA3 H.hValueEqZero_2 H.comapBdL.1 H.comapBdL.2
  obtain ⟨hDistLeMulOfLe, hNeSm⟩ := matHnEq H.stepA3 H.hValueEqZero_2 (H.stepA3.iffStepComm.1 hMulLeMulE) (H.stepA3.iffStepComm.1 hStepBd)
  have hDistLeMulOfLe:L2F.IsOpp (APF.RMA.box α β) (APF.RMA.box α' β') := hDistLeMulOfLe
  have hDistLeMulOfLe_2 {x} (h₁:L2F.stepCan α α' x) (h₂:L2F.stepCan β β' x):L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') x :=
    hDistLeMulOfLe.iffStepComm.2 (hNeSm x (H.stepA3.iffStepComm.1 h₂) (H.hValueEqZero_2.iffStepComm.1 h₁))
  have fib (t):L2F.stepCan (APF.RMA.box α β) (APF.RMA.box α' β') ((sm34 p T z).rHBd t) := smId2 p T z t ▸ oneLab p T z t hDistLeMulOfLe hz
  obtain ⟨hFibre, J, hJA, opTgt⟩ := zLeMul hM H hβ (sm34 p T z) fib (0:K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := distGe4 (p := p) hM T z H.hValueEqZero_2 (max real75 hFibre) (half_pos hε)
  obtain ⟨e, c, comapBdL, -, normLeFn, sum⟩ := opTgt (max real75 hFibre) (le_max_right _ _) (max j₀ j₁)
  have:Nonempty (Fin J) := ⟨⟨0, hJA⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε/2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, valBd2⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hvAux t => comapBdL _ (hz v hvAux t))
    (fun t => comapBdL _ (hDistLeMulOfLe_2 H.hValueEqZero_2.constSmul hMulLeMulE t)) (fun t => comapBdL _ (hDistLeMulOfLe_2 H.hValueEqZero_2.constConst hStepBd t)) (normLeFn i)
  have pos:(0:ℝ) < J := Nat.cast_pos.2 hJA
  refine ⟨max real75 hFibre, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i:ℕ)/J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (lipschitzWith3 (suppMonomial3 p H.hValueEqZero_2 (max j₀ j₂) 0 (max real75 hFibre)).valPolyLe).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (valBd2 _ (le_max_right _ _)) cut).trans_eq (add_halves ε))
end APF.ResGeo
end
end

/- P.M88747 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type}
section NameKind
variable {I J:Finset MAI}
/-- 核验素幂滤过中的coordPart -/
private theorem valBd102 (I:Finset MAI):(PathP.F (coordPart I)).IsFilOn I := PathP.zeroLeOneMove le_rfl
/-- 推出(PathP.negStep⊤I).IsFilOn I -/
private theorem smCond64 (I:Finset MAI):(PathP.negStep ⊤ I).IsFilOn I := PathP.smCond2 le_top
/-- 逐点，将和写作PathP.F值 -/
private theorem add13 (I J:Finset MAI) :
    (PathP.F (coordPart I)).add (PathP.F (coordPart J)) = PathP.F (coordPart (I ∪ J)) := by
  funext t
  simp only [PathP.add, PathP.F, valBdE3]
  split_ifs <;> simp
/-- 反证，将和写作PathP.negStep值 -/
private theorem smCondId4 (I J:Finset MAI):(PathP.negStep ⊤ I).add (PathP.negStep ⊤ J) = PathP.negStep ⊤ (I ∪ J) := by
  funext t
  simp only [PathP.add, PathP.negStep, union7, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]
/-- 把entF化为APF.RMA.box -/
theorem smSzId2 (hd:Disjoint I J):entF W (smSz (I ∪ J)) = (APF.RMA.box (entF W (smSz I)) (entF W (smSz J))) :=
  (congrArg W.F (add13 I J)).symm.trans (W.add I J _ _ (valBd102 I) (valBd102 J) hd)
/-- 把negFil化为APF.RMA.box -/
theorem union2 (hd:Disjoint I J):negFil W (I ∪ J) = (APF.RMA.box (negFil W I) (negFil W J)) :=
  (congrArg W.F (smCondId4 I J)).symm.trans (W.add I J _ _ (smCond64 I) (smCond64 J) hd)
/-- 验证素幂滤过的L2F.IsOpp -/
theorem smSz3 (I:Finset MAI):L2F.IsOpp (entF W (smSz I)) (negFil W I) := W.valBd30 I
/-- 由同余性验证BindD -/
private theorem smSz25 {x:PathP MAI} (h:x.IsFilOn I) (hd:Disjoint I J) :
    BindD (entF W (smSz J)) (negFil W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.matEqZero14 h (valBd102 J) hd) (W.matEqZero14 h (smCond64 J) hd)).trans (add_zero 0)
/-- 把negFil W I化为APF.RMA.box -/
theorem unionE (hd:Disjoint I J):negFil W I = (APF.RMA.box (entF W (smSz J)) (negFil W (I ∪ J))) := by
  rw [union2 hd, boxMidEqL (entF W (smSz J))]
  exact (BindD.equivEqZero ((boxMidEqL _ _).trans (smSz3 J)) (smSz25 (smCond64 I) hd).symm).symm
/-- 把entF化为APF.RMA.box -/
theorem topEqSz (hd:Disjoint I J):entF W (smSz I) = (APF.RMA.box (entF W (smSz (I ∪ J))) (negFil W J)) := by
  rw [smSzId2 hd]
  exact (BindD.equivEqZero (smSz3 J) (smSz25 (valBd102 I) hd)).symm
/-- 推出(entF W (smSz I)).mom1=0 -/
private theorem topEqZero3 (I:Finset MAI):(entF W (smSz I)).mom1 = 0 := (W.normE ⟨I, valBd102 I⟩).1
/-- 构造L2F.PairingsAt所需见证 -/
theorem smSz10 {S:W.M.Sub Unit} (h:S ∈ W.M.genCl (stepSubspsOn PathP.FSF W.F I) Unit) :
    L2F.PairingsAt (entF W (smSz I)) (negFil W I) S := by
  refine FMS.subIffSubset (smSz3 I) (topEqZero3 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.valBd40 on (PathP.evalIff6 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [PathP.aevalIffEqX] at this
/-- 构造L2F.PairingsAt所需见证 -/
theorem smSz5 {S:W.M.Sub Unit} (h:StepIntg2 W I S):L2F.PairingsAt (entF W (smSz I)) (negFil W I) S := by
  refine FMS.subIffSubset (smSz3 I) (topEqZero3 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.valBd40 PathP.evalIff6 on hd a
  rwa [PathP.add_comm', PathP.aevalIffEqX] at this
/-- 构造L2F.stepCan所需见证 -/
theorem RenamingDisjoint.comapBdL [W.IsDense] {y:W.M.F} (h:RenamingDisjoint I y):L2F.stepCan (entF W (smSz I)) (negFil W I) y := by
  obtain ⟨α, h₀, h₁⟩ := GsGeo.IsDense.exists_ne_zero_ne_one (W := W)
  refine ((smSz3 I).sEqStep y).2 ((cl6 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, opTgt, -, unifEqRoot⟩ := distLeRange2 y (half_pos hε)
  obtain ⟨D, hd, hJA⟩: ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have topA := smSz3 (W := W) (I ∪ D)
  have cc := clProj topA
  have hz:BindD (entF W (smSz (I ∪ D))) (negFil W (I ∪ D)) z := (topA.sEqStep z).1 fun t =>
    smSz10 (FMS.impSubset (moveSubset hJA) (FMS.sMem3 (unifEqRoot t)))
  have top:L2F.stepCan (entF W (smSz D)) (negFil W D) (entF W (smSz (I ∪ D))) := by
    have := W.valBd40 (valBd102 D) (valBd102 I) hd.symm
    rwa [add13, Finset.union_comm] at this
  have neg:L2F.stepCan (entF W (smSz D)) (negFil W D) (negFil W (I ∪ D)) := by
    have := W.valBd40 (smCond64 D) (smCond64 I) hd.symm
    rwa [smCondId4, Finset.union_comm] at this
  have comapBd := FMS.projA3 h₀ h₁ (smSz3 D) (topEqZero3 D) topA top neg fun t => smSz5 (h.exMvPEval hd.symm t)
  rw [(smSz3 D).sEqStep] at top neg comapBd
  refine ⟨proj _ y, ?_, ((distBd14 cc y hz).trans opTgt).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, topEqSz hd, unionE hd, boxMidEqL (entF W (smSz D))]
  exact (matHnEq ((boxMidEqL _ _).trans (smSz3 D)) topA (BindD.symm top) (BindD.symm neg)).2 _ (BindD.symm comapBd)
    (projMem cc y)
end NameKind
namespace InrD
/-- 改写得B.top W=entF W Z -/
theorem Is.top {B:InrD} {Z:MSS → Γ} (h:B.Is Z):B.top W = entF W Z := by rw [InrD.top, ← h]; rfl
/-- 推出B.top W=B.g•entF W (smSz B.I) -/
theorem topEqSz (B:InrD):B.top W = B.g • entF W (smSz B.I) := by
  rw [entF, setoidE, move2 B.g ⟨_, valBd102 B.I⟩, PathP.move6]
  rfl
/-- 用setoidA13推出L2F.IsOpp -/
theorem topA (B:InrD):L2F.IsOpp (B.top W) (B.exAlgClos W) := by
  rw [topEqSz]
  exact setoidA13 B.g (smSz3 B.I)
/-- 由topEqSz推得moveEqTop -/
theorem moveEqTop (g:MixRen) (B:InrD):(B.move g).top W = g • B.top W ∧ (B.move g).exAlgClos W = g • B.exAlgClos W := by
  rw [topEqSz, topEqSz]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
/-- 逐点，将B.exAlgClos化为差 -/
private theorem subE113 (B:InrD) :
    B.exAlgClos W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.evalEqFderiv else ⊤ := by
  rw [InrD.exAlgClos, negFil, move2 B.g ⟨_, smCond64 B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [PathP.move, PathP.negStep, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
/-- 改写得B.exAlgClos W=B'.exAlgClos W -/
theorem subBackEq {B B':InrD} (h:B.evalEqFderiv = B'.evalEqFderiv):B.exAlgClos W = B'.exAlgClos W := by rw [subE113, subE113, h]
/-- 改写得B'.saMvP W y -/
private theorem saMvP.congr {B B':InrD} (h:B.exHt = B'.exHt) (h':B.evalEqFderiv = B'.evalEqFderiv) {y:W.M.F} (hy:B.saMvP W y) :
    B'.saMvP W y := by
  have back: ∀ {Y Y':SampPart MAI}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹*B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, SampPart.move_mul, e, ← SampPart.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := StepIntg.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
/-- 推出B.saMvP W y↔B'.saMvP W y -/
theorem iffTopSr {B B':InrD} (h:B.exHt = B'.exHt) (h':B.evalEqFderiv = B'.evalEqFderiv) (y:W.M.F) :
    B.saMvP W y ↔ B'.saMvP W y := ⟨saMvP.congr h h', saMvP.congr h.symm h'.symm⟩
/-- 构造B.sr3所需见证 -/
theorem srTop (B:InrD):B.sr3 (B.top W) ∧ B.sr3 (B.exAlgClos W) := by
  rw [InrD.sr3, InrD.sr3, topEqSz, InrD.exAlgClos, inv_smul_smul, inv_smul_smul]
  exact ⟨move4 (valBd102 B.I), move4 (smCond64 B.I)⟩
/-- 用核控制Y -/
private theorem yLeSetoid {g:MixRen} {Y:SampPart MAI} {Z:MSS → Γ} (h:Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (moveVar g⁻¹ Z) := by
  rw [← SampPart.moveIff g.1, setoidEqInr, ← SampPart.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
/-- 素幂滤过中有B.ArH B₂ B₁ -/
theorem ArH.symm {B B₁ B₂:InrD} (h:B.ArH B₁ B₂):B.ArH B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
/-- 构造B.top所需见证 -/
theorem ArH.topE {B B₁ B₂:InrD} (h:B.ArH B₁ B₂):B.top W = (APF.RMA.box (B₁.top W) (B₂.top W)) ∧
    B.exAlgClos W = (APF.RMA.box (B₁.exAlgClos W) (B₂.exAlgClos W)) ∧ B₁.exAlgClos W = (APF.RMA.box (B₂.top W) (B.exAlgClos W)) := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top: ∀ {B:InrD} {I}, B.exHt = (InrD.mk g I).exHt → B.top W = g • entF W (smSz I) := fun {B I} e => by
    rw [← topEqSz ⟨g, I⟩, InrD.top, InrD.top, e]
  have neg: ∀ {B:InrD} {I}, B.evalEqFderiv = (InrD.mk g I).evalEqFderiv → B.exAlgClos W = g • negFil W I := subBackEq
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← isoWithEq, ← isoWithEq, ← isoWithEq, ← smSzId2 hd, ← unionE hd,
    ← union2 hd]
  exact ⟨rfl, rfl, rfl⟩
/-- 由单调性得B.sr3 y -/
theorem ArH.on {B B₁ B₂:InrD} (h:B.ArH B₁ B₂) {y:W.M.F} (hy:B₁.sr3 y):B.sr3 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (srIff2 v c y).2 (RenamingDisjoint.mono ((srIff2 v₁ c₁ y).1 hy) Finset.subset_union_left)
/-- 由单调性得B₁.saMvP W y -/
theorem ArH.exMvPEval {B B₁ B₂:InrD} (h:B.ArH B₁ B₂) {y:W.M.F} (hy:B.saMvP W y):B₁.saMvP W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (iffTopSr v₁ c₁ y).2 (StepIntg.mono ((iffTopSr v c y).1 hy) Finset.subset_union_left)
/-- 验证条件集满足BoxSum -/
theorem cl4 (B:InrD):BoxSum {y | B.saMvP W y} ∧ IsClosed {y | B.saMvP W y} := by
  obtain ⟨cone, closed⟩ := cl5 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, InrD.saMvP, valEqZero4]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, InrD.saMvP, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, InrD.saMvP, isoWithEq]
    exact cone.box _ hx _ hy
/-- 改写传递L2F.stepCan条件 -/
private theorem top54 {B:InrD} {y:W.M.F}
    (h:L2F.stepCan (entF W (smSz B.I)) (negFil W B.I) (B.g⁻¹ • y)):L2F.stepCan (B.top W) (B.exAlgClos W) y := by
  have := indStep B.g h
  rwa [smul_inv_smul, ← topEqSz] at this
/-- 验证素幂滤过的L2F.stepCan -/
theorem lam4 {B:InrD} {y:W.M.F} (h:B.saMvP W y):L2F.stepCan (B.top W) (B.exAlgClos W) y :=
  top54 fun t => smSz5 (h t)
end InrD
variable [W.IsDense]
/-- 素幂滤过中有B₁.saMvP W y -/
theorem InrD.ArH.srIffMat {B B₁ B₂:InrD} (h:B.ArH B₁ B₂) {y:W.M.F} (hy:B₂.sr3 y):B₁.saMvP W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (InrD.iffTopSr v₁ c₁ y).2 (RenamingDisjoint.exMvPEval ((InrD.srIff2 v₂ c₂ y).1 hy) hd)
/-- 素幂滤过中有B.saMvP W y -/
theorem StabFix.exMvPEval {Z:MSS → Γ} {y:W.M.F} (h:StabFix Z y) {B:InrD} (hZImpl:B.LocSetoid Z):B.saMvP W y := by
  obtain ⟨A, hA⟩ := (hZImpl.1.locA B.g⁻¹).exElimInrSr
  have on:SampPart.IsSuppOn (Setoid.ker (moveVar B.g⁻¹ Z)) (A \ B.I) :=
    (valBd8 A B.I).le.trans (sup_le hA (InrD.yLeSetoid hZImpl.2))
  exact ((h.smul B.g⁻¹).renamingZ (dependsIffInr.2 on)).exMvPEval Finset.disjoint_sdiff
/-- 验证素幂滤过的L2F.stepCan -/
theorem InrD.topA3 {B:InrD} {y:W.M.F} (h:B.sr3 y):L2F.stepCan (B.top W) (B.exAlgClos W) y :=
  InrD.top54 (RenamingDisjoint.comapBdL h)
/-- 配对将box分解为和 -/
theorem InrD.matE74 {B:InrD} {x y:W.M.F} (hx:B.sr3 x) (hy:B.sr3 y) :
    cPair (B.top W) (APF.RMA.box x y) = cPair (B.top W) x+cPair (B.top W) y :=
  BindD.matE15 B.topA ((B.topA.sEqStep x).1 (InrD.topA3 hx)) ((B.topA.sEqStep y).1 (InrD.topA3 hy))
/-- 改写证配对将box分解为和 -/
theorem matE74 [Fintype Γ] {E:MSS → Γ} (hE:LocU E) {x y:W.M.F} (hx:StabFix E x) (hy:StabFix E y) :
    cPair (entF W E) (APF.RMA.box x y) = cPair (entF W E) x+cPair (entF W E) y := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  rw [← hB.top]
  exact InrD.matE74 (hx.on hB.ge) (hy.on hB.ge)
end APF.ResGeo
end
end

/- P.M25209 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 FMS
/-- 反证得r≤0 -/
theorem rNonpos {r D:ℝ} (h: ∀ N:ℕ, 0 < N → N*r ≤ D * √N):r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D/r)^2)
  have pos:(0:ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁:D < √N*r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 推出radius (succBoxMem z N)=c*√N -/
theorem mul533 {z:ℕ → X} {c:ℝ} (hc:0 ≤ c) (hn: ∀ i, radius (z i) = c)
    (h: ∀ N, cPair (succBoxMem z N) (z N) = 0) (N:ℕ):radius (succBoxMem z N) = c * √N := by
  have sq:radius (succBoxMem z N)^2 = c^2*N := by
    induction N with
    | zero => simp [succBoxMem]
    | succ N ih => rw [succBoxMem, powEqMat, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (valNN _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
/-- 对N归纳得succBoxMem z N∈𝒦 -/
theorem BoxSum.succBoxMem {𝒦:Set X} (h:BoxSum 𝒦) {z:ℕ → X} {N:ℕ} (hz: ∀ i < N, z i ∈ 𝒦):succBoxMem z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 化简得IsPolar x -/
theorem rNonposRoot {x:X} (g:ℕ → MixRen) (h: ∀ N, cPair (succBoxMem (fun i => g i • x) N) (g N • x) = 0):IsPolar x := by
  intro p hp
  refine rNonpos (D := radius p*radius x) fun N _ => ?_
  have hn: ∀ i, radius (g i • x) = radius x := fun i => by rw [radius, ← valEqZero4 (g i), dist_smul, radius]
  have h₁ := rangeLeMat p (fun i => g i • x) N
  have h₂: ∀ i, cPair p (g i • x) = cPair x p := fun i => by rw [← hp (g i), mat11, hp, matE]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← mul533 (valNN x) hn h]
  exact h₁.trans ((le_abs_self _).trans (matLeMul _ _))
/-- 用radius x*√N控制半径 -/
theorem mulBd63 {I σ J} (h:DepH ∅ I σ J) {x:X} (hN:IsPolar x) (hx:RenamingDisjoint I x) {N:ℕ}
    (pos:0 < N):radius (succBoxMem (fun i => σ i • x) N) ≤ radius x * √N := by
  have hN':(0:ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := distLePow17 h (u := x) (by simpa using hx) pos
  rw [projEqPolyIff hx, (matIffPolyIff x).1 hN, ← radius, spanList, val3, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (valNN _) (mul_nonneg (valNN _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone
variable {K:Type} [Field K] {W:GsGeo K} {ι:Type} [Fintype ι]
/-- 改写证线性组合得x.mom1=0 -/
theorem valEqZero92 {x:W.M.F} (h:IsPolar x):x.mom1 = 0 := by
  have inv: ∀ c, IsRenamingInv (L2F.const c:W.M.F) := fun c g =>
    L2F.const6 _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [matE, L2F.matEqMul] at h₁ h₂
  linarith
/-- 归纳时用stepSub控制和式 -/
theorem rangeBd48 (z:ℕ → W.M.F) (S:W.M.Sub ι) (N:ℕ) :
    ∑ i ∈ Finset.range N, stepSub (z i) S ≤ stepSub (succBoxMem z N) S := by
  induction N with
  | zero =>
    have e:stepSub3 (0:W.M.F) S = 0 := funext fun a => by
      rw [stepSub3, L2F.stepEqBot]; split_ifs <;> simp [FMS.rank_bot]
    simp [succBoxMem, stepSub, e]
  | succ N ih => rw [Finset.sum_range_succ, succBoxMem]; linarith [addBd190 (succBoxMem z N) (z N) S]
/-- 化简证作用保持stepSub -/
theorem act15 (g:MixRen) (x:W.M.F) (S:W.M.Sub ι):stepSub (g • x) ((W.act.hom g).app ι S) = stepSub x S := by
  simp only [stepSub, stepSub3, W.arLeftMat, W.stepEqAct, ← SMS.Hom.app11, ← SMS.Hom.appE, W.rank_act]
/-- 改写得RenamingDisjoint I (W.F x) -/
theorem move13 {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I):RenamingDisjoint I (W.F x) := fun g _ hg hd => by
  rw [W.arLeftMat, W.moveE g ⟨I, h⟩, h.moveEqX hg hd.symm]
/-- 选取I满足Disjoint -/
theorem actEqS {I:Finset MAI} {S:W.M.Sub ι} (hS:SMS.GeneratedBy (sub66 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g:MixRen) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two: ∀ {ι:Type} [Fintype ι] {A B:W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g:MixRen) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g:MixRen) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g:MixRen) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg hJA => congrArg (L2F.step · a) (move13 hx g J hg hJA)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => SMS.Hom.appEqBot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SMS.Hom.appE, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SMS.Hom.appE3, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SMS.Hom.app_map, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SMS.Hom.app_comap, h.2 g J hg hd]⟩
/-- 化简得stepSub x S≤0 -/
theorem valNonpos21 {I:Finset MAI} {x:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x) {S:W.M.Sub ι}
    (hS:SMS.GeneratedBy (sub66 W I) ι S):stepSub x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := actEqS hS
  obtain ⟨σ, J, hσ, hJA⟩ := intEqSum (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := mulNonneg S
  refine rNonpos (D := C*radius x) fun N pos => ?_
  have e: ∀ i, stepSub (σ i • x) S = stepSub x S := fun i => by
    rw [← act15 (σ i) x S,
      fix (σ i) _ (hσ.elimNeZero i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (hJA i).symm⟩)]
  have h₁ := rangeBd48 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (mulBd63 hσ hN hx pos) hC))
/-- 改写得stepSub x S=0 -/
theorem valEqZero304 {I:Finset MAI} {x:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x)
    (ind: ∀ U ∈ sub66 W I, cPair (L2F.ofLatEl U) x = 0) {S:W.M.Sub ι} (hS:SMS.GeneratedBy (sub66 W I) ι S) :
    stepSub x S = 0 :=
  valEqZero301 (valEqZero92 hN) (fun _ _ _ h => valNonpos21 hN hx h) (fun U hU => by rw [mat250, ind U hU]) hS
/-- 素幂滤过中有cPair x y=0 -/
theorem matEqZero31 {I:Finset MAI} {x y:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x)
    (ind: ∀ U ∈ sub66 W I, cPair (L2F.ofLatEl U) x = 0) (hy:StepIntg W I y):cPair x y = 0 :=
  matEqZero56 (valEqZero92 hN) (fun _ hS => valEqZero304 hN hx ind hS) hy
/-- 将cPair值化为rank U*x.mom1 -/
theorem matEqMul18 {U:W.M.Sub Unit} {x:W.M.F} (h: ∀ a, rank (U ⊓ x.step a) = rank U*rank (x.step a)) :
    cPair (L2F.ofLatEl U) x = rank U*x.mom1 := by
  have top:rank (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.mom1, ← L2F.matEqMul, ← L2F.topEqConst, L2F.stepE3, L2F.stepE3,
    ← integral_const_mul]
  simp only [subCardEq, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]
end APF.ResGeo
end
end

/- P.M52114 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section Exact
variable {L:Type*} [CRL L]
/-- 推出StepH z R↔z.LowS R -/
private theorem iffTopLeIffAnti {z:L2F L} {R:ℝ}:StepH z R ↔ z.LowS R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
/-- 由单调性得StepH z R' -/
theorem StepH.mono {z:L2F L} {R R':ℝ} (h:StepH z R) (hR:R ≤ R'):StepH z R' :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).mono hR)
/-- 由同余性证线性组合得0≤R -/
theorem StepH.szLePow {z:L2F L} {R:ℝ} (h:StepH z R) (hL:totalRank L = 1):0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [CRL.val_bot, ← totalRank, hL] at e
  exact one_ne_zero e
/-- 推出radius z≤R∧|z.mom1|≤R -/
theorem StepH.filterLeB {z:L2F L} {R:ℝ} (h:StepH z R) (hL:totalRank L = 1):radius z ≤ R ∧ |z.mom1| ≤ R :=
  have le := (iffTopLeIffAnti.1 h).filterLeB (h.szLePow hL) hL.le
  ⟨le, (L2F.sqEqNonnegLe hL z).trans le⟩
/-- 推出StepH (c•z) (c*R) -/
theorem StepH.smul {z:L2F L} {R:ℝ} (h:StepH z R) (c:ℝ≥0):StepH (c • z) (c*R) :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).smul c)
/-- 推出StepH (z.shift c) (R+|c|) -/
theorem StepH.natAbsA {z:L2F L} {R:ℝ} (h:StepH z R) (c:ℝ):StepH (z.shift c) (R + |c|) :=
  ⟨(iffTopLeIffAnti.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
/-- 推出StepH (APF.RMA.box y z) (R+R') -/
theorem StepH.box {y z:L2F L} {R R':ℝ} (h:StepH y R) (h':StepH z R') :
    StepH (APF.RMA.box y z) (R+R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := L2F.stepBd3 y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [L2F.stepEqIcc]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
/-- 推出StepH (z.truncate a) a -/
theorem stepH2 (a:ℝ≥0) (z:L2F L):StepH (z.truncate a) a := iffTopLeIffAnti.2 (z.lowEqLeft a)
/-- 阶梯滤过中有z.truncate a=z -/
theorem StepH.lamE2 {z:L2F L} {a:ℝ≥0} (h:StepH z a):z.truncate a = z := (iffTopLeIffAnti.1 h).lamE2
/-- 化简证dist y x同时作上界 -/
theorem distBd2 (hL:totalRank L = 1) (y:L2F L) {x:L2F L} (hx:x.mom1 = 0) :
    dist y.negShift x ≤ dist y x ∧ |y.mom1| ≤ dist y x := by
  have e:x.negShift = x := by rw [L2F.negShift, hx, neg_zero, L2F.natAbsEqX]
  exact ⟨by simpa only [e] using L2F.distBd2 hL y x, by simpa only [hx, sub_zero] using L2F.subLeDist2 hL y x⟩
/-- 用积控制幂 -/
private theorem maxLePow5 {a:ℝ} (ha:0 < a) {k:ℕ} (hk:1 ≤ k) (t:ℝ) :
    max (|t| - a) 0^2 ≤ a^2/a^(2*k)*t^(2*k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0^2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a^2/a^(2*(1+m))*(|t| ^ 2*a^(2*m)) := by field
    _ ≤ a^2/a^(2*(1+m))*(|t| ^ 2 * |t| ^ (2*m)) := by gcongr
    _ = _ := by ring
/-- 以乘a^2的积约束幂 -/
theorem IntgFac.dist15 {L:Type} [CRL L] {x:L2F L} (h:IntgFac x) {σ:ℝ} (hσ:radius x ≤ σ) {a:ℝ≥0} (ha:0 < a)
    {k:ℕ} (hk:1 ≤ k):dist x (x.truncate a)^2 ≤ a^2*(2*k*σ^2/a^2)^k := by
  have ha':(0:ℝ) < a := ha
  have fact:(Nat.doubleFactorial (2*k-1):ℝ) ≤ (2*k)^k := by exact_mod_cast doubleLePow k
  have := valNN x
  calc dist x (x.truncate a)^2 = ∫ t, max (|t| - a) 0^2 ∂x.rankMes := L2F.distEqMax a x
    _ ≤ ∫ t, a^2/a^(2*k)*t^(2*k) ∂x.rankMes :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (maxLePow5 ha' hk))
    _ ≤ a^2/a^(2*k)*((2*k)^k*σ^(2*k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2*k:ℝ), ← pow_mul, ← pow_mul]; ring
end Exact
section Model
variable {K:Type} [Field K] {W:GsGeo K}
/-- 化简得IntgFac (W.F x) -/
theorem lawReal {x:PathP MAI} (h:x.FSF):IntgFac (W.F x) := fun k => by
  have law:(W.F x).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm*z := by
    refine L2F.mesIciEq _ fun a => ?_
    rw [FMS.subCardEq, W.stepEqNorm h, gsReal, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.normE h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gsEqFac]
  exact ⟨(intgGtReal2 _).const_mul _, (mul_comm _ _).le⟩
/-- 推出(PathP.negStep⊤I).FSF -/
theorem smH (I:Finset MAI):(PathP.negStep ⊤ I).FSF := ⟨I, PathP.smCond2 le_top⟩
end Model
/-- 验证幂满足IntgFac -/
theorem powEqSz {K:Type} [Field K] {W:GsGeo K} (I:Finset MAI) :
    IntgFac (negFil W I) ∧ radius (negFil W I)^2 = H (smSz I) :=
  ⟨lawReal (smH I), by rw [(mat21 (smSz3 (W := W) I)).1, radiusentropy (smSz4 I).1]⟩
/-- 由同余性证明stepH6 -/
theorem stepH6 {L L':Type*} [CRL L] [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
    {u:L2F L} {δ R:ℝ}:(StepH u R → StepH (L2F.mapRank f hvAux ht u) R) ∧
      (StepStep u δ R → StepStep (L2F.mapRank f hvAux ht u) δ R) :=
  have range:StepH u R → StepH (L2F.mapRank f hvAux ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (L2F.bot2 f hvAux)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
/-- 核验阶梯滤过中的StepH -/
theorem stepH3 {K:Type} [Field K] {W:GsGeo K} (g:MixRen) {u:W.M.F} {δ R:ℝ} :
    (StepH u R → StepH (g • u) R) ∧ (StepStep u δ R → StepStep (g • u) δ R) :=
  stepH6 _ (W.rank_act g Unit) (W.act.hom g).appEqTop
end APF.ResGeo
end
end

/- P.M47178 -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace APF.FlatR.DensLeOneAbsLeMaxAbsAbs
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N] {I:Finset N} {x:PathP N}
/-- 转换数域得0≤partEnt I Y -/
private theorem valNonneg43 (I:Finset N) (Y:SampPart N):0 ≤ partEnt I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))
/-- 推出0≤PathP.entProfilePair I x x -/
private theorem valNonneg53 (I:Finset N) (x:PathP N):0 ≤ PathP.entProfilePair I x x :=
  intervalIntegral.integral_nonneg (valNonneg43 _ _) fun _ _ => mul_self_nonneg _
omit [DecidableEq N] in
/-- 由单调性得PathP.OnChain I x x -/
private theorem leImp (h:x.IsFilOn I):PathP.OnChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩
/-- 用外延性得(F x).mom1=0 -/
theorem valEqZero158 {K:Type} [Field K] {M:FMS.{u} K} {Q:PathP N → Prop} {F:PathP N → M.F}
    (h:HasGsLaw Q F) (hx:Q x) (hI:x.IsFilOn I):(F x).mom1 = 0 := by
  set p := √(PathP.entProfilePair I x x)
  have sq:p^2 = PathP.entProfilePair I x x := Real.sq_sqrt (valNonneg53 I x)
  have law:(F x).rankMes = (gaussianReal 0 1).map fun z => p*z := L2F.mesIciEq _ fun a => by
    have corner := h I x x hx hx (leImp hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have distBd4:{z:ℝ × ℝ | a ≤ p*z.1 ∧ a ≤ p*z.1+0*z.2} = {z | a ≤ p*z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, bivariateTail, distBd4, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, FMS.subCardEq, corner]
    rfl
  rw [L2F.mom1, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]
end APF.FlatR.DensLeOneAbsLeMaxAbsAbs
end
end
