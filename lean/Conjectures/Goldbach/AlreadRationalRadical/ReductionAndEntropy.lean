import Conjectures.Goldbach.AlreadRationalRadical.CoordinateMasks
import Conjectures.Goldbach.AlreadRationalRadical.FiniteFieldIndexSplitting
import Conjectures.Goldbach.AlreadRationalRadical.PermutationReduction
import Conjectures.Goldbach.AlreadRationalRadical.SamplePathDecomposition

/-! 将有理模型的子模约化到其他域，比较增广整数矩阵对应的熵量。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType84 {T:Sort*} (_:T) := T

/- P.M53721 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PowModel
variable (Z:PowModel)
/-- LocAux含R及act -/
structure LocAux (ℓ:ℕ) where
  R:ClZero PathP.FSF (Z.Δ ℓ)
  act:R.T.Action (renamingGroup MAI)
  hActEqMove: ∀ (g:renamingGroup MAI) x, x.FSF → act.app g (R.U x) = R.U (x.move g.1)
  grpPrimes2:ClPure Z.M R.T
  hGrpOver3: ∀ x b, x.FSF → grpPrimes2.grpOver ((Z.F x).step b) = R.mvPEqLam x b
/-- 用外延性，把值域化为sub65 -/
theorem range114:Set.range (sub62 PathP.FSF Z.F) = sub65 PathP.FSF Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩
/-- 改写证Z.LocAux ℓ非空 -/
theorem psEqMvP {ℓ:ℕ} (hℓ:ℓ.Prime):Nonempty (Z.LocAux ℓ) := by
  have hf := Z.model.letIBGt hℓ
  obtain ⟨R⟩ := uZero evalIffMap Z.model hf
  obtain ⟨a, ha⟩ := R.subEqApp evalIffMap hf.bGt
  have hp := Z.hxModel hℓ R
  obtain ⟨b, hb⟩ := exAtomF Z.M Z.rep.mass R.T (sub62 PathP.FSF Z.F) (fun p => R.mvPEqLam p.1.1 p.2)
    (fun ι _ => by rw [Z.range114]; exact Z.gen ι)
    (fun p => (R.norm6 evalIffMap hf.bGt hp p.1.2 p.2).1)
    ⟨(⟨_, evalIffMap.zero⟩, 0), by
      change (Z.F PathP.zero).step 0 = ⊤
      rw [Z.rep.zero]
      exact ite_eq_left le_rfl, (R.evalIffEqBot2 evalIffMap hf.bGt hp 0).trans (ite_eq_left le_rfl)⟩
    fun v a => Z.inrEqStep hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩
namespace LocAux
variable {Z} {ℓ:ℕ} (hℓ:ℓ.Prime) (D:Z.LocAux ℓ)
include hℓ
/-- 推出D.R.T.SMSSub ℓ -/
theorem sgProd:D.R.T.SMSSub ℓ := D.R.sgProd hℓ evalIffMap Z.model
/-- 由同余性求D.act.app的值 -/
theorem act2 (g:renamingGroup MAI) {ι:Type} [Fintype ι] (S:Z.M.Sub ι) :
    D.act.app g (D.grpPrimes2.grpOver S) = D.grpPrimes2.grpOver ((Z.massRep.act.hom g).app ι S) := by
  refine D.grpPrimes2.act2 Z.rep.mass Z.massRep.act Z.massRep.rank_act D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e:(Z.massRep.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.massRep.act_step_eq_step_move g x b hx
  refine Eq.trans ?_ (congrArg D.grpPrimes2.grpOver e).symm
  rw [D.hGrpOver3 x b hx, D.hGrpOver3 _ b (hx.move g.2)]
  exact D.R.appEqMove evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) D.act D.hActEqMove g hx b
end LocAux
end PowModel
end APF
end
end

/- P.M01327 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PowModel
/-- 用外延性，把Z.J化为mom1 -/
private theorem starEqAbs (Z:PowModel) {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) (β β':ℝ) :
    Z.J (FCS.starE x β x' β') = ((Z.F x).shift β ⊔ (Z.F x').shift β').mom1 := by
  have units:GsReal (FCS.starE x β x' β').v := (FCS.starAdm hx hx' β β').2
  rw [← Z.rep.deg _ (FCS.starAdm hx hx' β β'), diteEqLeftFintypeGt, stepEq2 Z.rep.mass units]
  refine congrArg _ (L2F.ext (funext fun b => ?_))
  rw [step14, sms5, SMS.Sub.scalarIm4]
  exact congrArg₂ _ (SMS.Sub.smsEqU _) (SMS.Sub.smsEqU _)
namespace LocAux
variable {Z:PowModel} {ℓ:ℕ} (hℓ:ℓ.Prime) (D:Z.LocAux ℓ)
include hℓ
/-- 由RangeStep3推得model18 -/
private theorem model18 {x:PathP MAI} (hx:x.FSF):D.grpPrimes2.RangeStep3 (Z.F x) (D.R.U x) := by
  simpa only [ClPure.RangeStep3, D.hGrpOver3 x _ hx] using
    D.R.rangeGt4 evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx
/-- 改写证核对logIdx与mom1相等 -/
private theorem intEqAbs {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) (β β':ℝ) :
    D.R.T.toLatSys.logIdx (D.R.T.scale (-β) (D.R.U x) ⊔ D.R.T.scale (-β') (D.R.U x')) =
      ((Z.F x).shift β ⊔ (Z.F x').shift β').mom1 := by
  rw [← Z.starEqAbs hx hx', Z.model.colFun.starEqAdd hx hx', ← Z.withLpE hℓ D.R hx hx',
    ← (Z.model.letIBGt hℓ).bGt.starEqAdd hx hx', ← D.R.value _ (FCS.starAdm hx hx' β β'), SMS.Sub.scalarIm4]
  exact congrArg _ (congrArg₂ _ (SMS.Sub.smsEqU _).symm (SMS.Sub.smsEqU _).symm)
/-- 用并控制grpOver -/
private theorem stepBd43 {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) (b b' t:ℝ) :
    D.grpPrimes2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.sub76 x b t ⊔ D.R.sub76 x' b' t := by
  have pos := Real.exp_pos t
  have plus: ∀ {y:PathP MAI}, y.FSF → (y.dilate (Real.exp t)).FSF := fun hy => evalIffMap.scale hy pos
  have step: ∀ {y:PathP MAI}, y.FSF → ∀ a,
      ((Z.F (y.dilate (Real.exp t))).shift (-(Real.exp t*a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne:(⟨Real.exp t, pos.le⟩:ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale:Z.F (y.dilate (Real.exp t)) = _ := Z.rep.evalIffEqRoots evalIffMap Z.model hy ne
    rw [L2F.natAbsEqStep, scale, L2F.stepBd ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.model18 hℓ (plus hx)).natAbsA (-(Real.exp t*b))).stepBd15 Z.rep.mass
    ((D.model18 hℓ (plus hx')).natAbsA (-(Real.exp t*b'))) (D.intEqAbs hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le
/-- 由U_zero推得atTopGt5 -/
private theorem atTopGt5 {x:PathP MAI} (hx:x.FSF) (b φ:ℝ) :
    D.R.T.toMSys.SuccH atTop (D.R.sub76 x b) fun _ => D.R.T.subA φ (D.R.mvPEqLam x b) := by
  refine (CSys.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.scaleC _ _ (D.R.mem _ ?_)))
    (D.R.antitone6 evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ evalIffMap.zero
  · exact evalIffMap.scale hx (Real.exp_pos t)
/-- 证明grpOver保持并 -/
theorem step28 {x x':PathP MAI} (hx:x.FSF) (hx':x'.FSF) (b b':ℝ) :
    D.grpPrimes2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.grpPrimes2.grpOver ((Z.F x).step b) ⊔ D.grpPrimes2.grpOver ((Z.F x').step b') := by
  have mem: ∀ S:Z.M.Sub Unit, D.grpPrimes2.grpOver S ∈ D.R.T.C Unit := fun S => (D.grpPrimes2.pure S).1.1
  refine le_antisymm (CSys.sBd (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.grpPrimes2.grpOver.mono.le_map_sup _ _)
  rw [D.hGrpOver3 x b hx, D.hGrpOver3 x' b' hx', CSys.subA, sup_sup_distrib_right]
  exact D.R.T.toCMS.eLeDeg (((D.atTopGt5 hℓ hx b φ).smEqTop (D.atTopGt5 hℓ hx' b' φ)).mono
    (.of_forall (D.stepBd43 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))
/-- 比较locRank第1个输入 -/
theorem smsId18 {m:ℕ} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ)
    (x:κ → Fin m → PathP MAI) (a:κ → ℝ) (h: ∀ i j, (x i j).IsFilOn (c.I j)) :
    D.R.T.locRank (SMS.Sub.isUnitGtElim v fun i => D.R.mvPEqLam (c.pow (x i)) (a i)) =
      D.R.T.locRank (SMS.Sub.isUnitGtElim v fun i => D.R.mvPEqLam (PathP.listSum (List.ofFn (x i))) (a i)) := by
  have key := D.R.sms9 evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R)
    (infPlace := {y:Fin m → PathP MAI // ∀ j, (y j).IsFilOn (c.I j)}) (fun y => PathP.listSum (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.ofFnA y.2).2) (fun y => (c.ofFnA y.2).1)
    ⟨⟨fun _ => PathP.zero, fun _ => PathP.evalIff6⟩, c.evalIff4.2, c.evalIff4.1⟩ 1 one_pos
    (fun v y ξ β hξ hvAux => by
      simpa only [one_mul, (c.evalIff9 (hξ _) _).1, (c.evalIff9 (hξ _) _).2] using
        Z.powerInvariant_prime ℓ hℓ c v (fun i j => ((y i).1 j).dilate (ξ i)) β hvAux fun i j => ((y i).2 j).evalIff (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end LocAux
end PowModel
end APF
end
end

/- P.M53035 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace SupLeSupLeLeft
open SMS SMS.Sub
section Closed
variable {T:CSys} {ρ:Type} [Fintype ρ]
/-- 推出U.colImage v∈T.C ρ -/
theorem scalarImMem (v:ρ → ℤ) {U:T.Sub Unit} (h:U ∈ T.C Unit):U.colImage v ∈ T.C ρ := T.map_mem_C _ U h
/-- 改写得T.o∈T.C Unit -/
theorem hSSIdMem:T.o ∈ T.C Unit := by
  have h:T.o.pow Unit ∈ T.C Unit := CSys.hSSIdMem
  rwa [nId] at h
/-- 把缩放化为colImage -/
theorem scalarIm2 (t:ℝ) (v:ρ → ℤ) {U:T.Sub Unit} (h:U ∈ T.C Unit) :
    T.scale t (U.colImage v) = (T.scale t U).colImage v := CSys.mapEqUnits t _ h
/-- 线性组合核对T.rel的等式 -/
theorem rel64 {P P' V:T.Sub ρ} (hP:T.IsPure P) (hP':T.IsPure P') (hV:V ∈ T.C ρ) (hVo:V ≤ T.o.pow ρ)
    {φ ϑ:ℝ} (hφ:0 ≤ φ) (hValuePos_4:0 ≤ ϑ):T.rel P' (T.subA ϑ (P ⊔ V)) =
      T.rel (T.scale φ P') (P ⊔ (T.scale φ V ⊔ T.scale (φ+ϑ) (T.o.pow ρ))) := by
  have ho:T.o.pow ρ ∈ T.C ρ := CSys.hSSIdMem
  have hLeSupOfLeRight := T.scaleC ϑ _ ho
  have hMidE:P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX:T.scale φ V ⊔ T.scale (φ+ϑ) (T.o.pow ρ) ≤ T.scale φ (T.o.pow ρ) :=
    sup_le ((CSys.monotoneA φ hV ho).2 hVo) (CSys.subNonnegLe (by linarith) ho)
  have e:(P ⊔ (T.scale φ V ⊔ T.scale (φ+ϑ) (T.o.pow ρ))) ⊓ T.scale φ (T.o.pow ρ) = T.scale φ (T.subA ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, CSys.subA, CSys.supMemHSEq φ hMidE hLeSupOfLeRight,
      CSys.supMemHSEq φ hP.1 hV, CSys.singleEqMul φ ϑ ho]
    ac_rfl
  have hle:T.scale φ P' ≤ T.scale φ (T.o.pow ρ) := (CSys.monotoneA φ hP'.1 ho).2 hP'.2.1
  have hIcoInclusion:T.subA ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem hMidE hLeSupOfLeRight
  rw [← CSys.relEqReal φ hP'.1 hIcoInclusion, ← e]
  refine T.toMSys.rel3 ?_
  rw [inf_comm _ (T.scale φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]
/-- 用并定义low -/
def low {n:ℕ} (P:T.Sub ρ) (V:Fin n → T.Sub ρ) (ϑ:ℝ):T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i:Fin n => T.scale (ϑ*((i:ℕ)+1)) (V i)) ⊔ T.scale (ϑ*(n+1)) (T.o.pow ρ)
/-- 用T.rel控制和式 -/
theorem relBd41 {n:ℕ} {P:ℕ → T.Sub ρ} {V:Fin n → T.Sub ρ} (hP: ∀ k, T.IsPure (P k))
    (mono: ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV: ∀ i, V i ∈ T.C ρ) (hAddBd24: ∀ i:Fin n, V i ≤ P (i+1))
    {ϑ:ℝ} (hValuePos_4:0 ≤ ϑ) {B:T.Sub ρ} (hB: ∀ k ≤ n, T.scale (ϑ*k) (P k) ≤ B) :
    ∑ i:Fin n, T.rel (P (i+1)) (T.subA ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho:T.o.pow ρ ∈ T.C ρ := CSys.hSSIdMem
  have hVo: ∀ i, V i ≤ T.o.pow ρ := fun i => (hAddBd24 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A:ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k+1)).sup fun i => T.scale (ϑ*i) (P i)
  have hA:Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up: ∀ i:Fin n, A i ≤ P i ⊔ (T.scale (ϑ*((i:ℕ)+1)) (V i) ⊔
      T.scale (ϑ*((i:ℕ)+1)+ϑ) (T.o.pow ρ)) := fun i => by
    have signE: ∀ m:ℕ, (i:ℕ) < m → T.scale (ϑ*(m+1)) (T.o.pow ρ) ≤ T.scale (ϑ*((i:ℕ)+1)+ϑ) (T.o.pow ρ) :=
      fun m hm => CSys.subNonnegLe (by
        have:((i:ℕ):ℝ)+1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (signE n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.scale_le _ (by positivity) _ (hV k)).trans ((hAddBd24 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((CSys.monotoneA _ (hV k) ho).2 (hVo k)).trans (signE k h)))
    · exact (T.scale_le _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term: ∀ i:Fin n, T.rel (P (i+1)) (T.subA ϑ (P i ⊔ V i)) ≤ T.rel (A (i+1)) (A i) := fun i => by
    rw [rel64 (hP i) (hP (i+1)) (hV i) (hVo i) (φ := ϑ*((i:ℕ)+1)) (by positivity) hValuePos_4]
    refine (T.toMSys.relBd _ (up i)).trans (T.toMSys.relBd3 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k:ℕ => T.scale (ϑ*k) (P k)) (Finset.self_mem_range_succ (i+1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i:Fin n, T.rel (A (i+1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i+1)) (A i)), rangeEqRel T.toMSys hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toMSys.relBd _ le_sup_left).trans <| T.toMSys.relBd3
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toMSys.rel7 B N
/-- 用b.grpOver控制colImage -/
theorem grpBd6 {M:FMS.{0} ℚ} (b:ClPure M T) (v:ρ → ℤ) (U:M.Sub Unit) :
    (b.grpOver U).colImage v ≤ b.grpOver (U.colImage fun j => (v j:ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed
variable {Z:PowModel} {ℓ:ℕ} (hℓ:ℓ.Prime) (D:Z.LocAux ℓ) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
/-- 把Z.J s化为jd -/
theorem repDegGt {s:FCS MAI ρ κ} (hs:s.IsAdmissible PathP.FSF):Z.J s = jd s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (diteEqLeftFintypeGt Z.F s)
include hℓ in
/-- 选取B控制缩放 -/
theorem grpEqReal {s:FCS MAI ρ κ} (hs:s.IsAdmissible PathP.FSF): ∃ B:D.R.T.Sub ρ,
    (∀ a, D.R.T.scale (-a) (D.grpPrimes2.grpOver (sub19 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s-Z.Δ ℓ s) := by
  have hvAux:GsReal s.v := hs.2
  have hrk:(fun a => D.R.T.locRank (D.grpPrimes2.grpOver (sub19 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ:ℝ) else 0) = stepCard s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [step12, (D.grpPrimes2.pure _).2]
  obtain ⟨B, hAlgMap8, hB, hvol⟩ := CSys.rangeEqCard
    (A := fun a => D.grpPrimes2.grpOver (sub19 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.grpPrimes2.pure _).1)
    (fun _ _ h => D.grpPrimes2.grpOver.monotone (antitone9 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact intg2 Z.rep.mass hvAux _ _)
  have hupAux := fun a => hB.2.1 _ ⟨a, rfl⟩
  have presheaf2: ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.fMemMem (hs.1 i)
  have hn := D.R.T.toLatSys.smsMem (matApply3 hvAux) fun i => CSys.hSTendstoMem (-s.β i) (presheaf2 i)
  have hle:(isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ≤ B := atomBd fun i => by
    have hU := D.R.T.L_le_C _ (presheaf2 i)
    have hsup := D.R.rangeGt4 evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) (hs.1 i)
    have hB' := D.R.T.scaleC (s.β i) _ hB.1
    have h₁:D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.scale (s.β i) B).comap (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_comap_mem_C _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (comapSmIff.1 ?_)
      have hb := (D.grpPrimes2.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.grpPrimes2.pure (sub19 s.v (fun i => Z.F (s.x i)) s.β (a+s.β i))).1.1
      have h₂:(D.grpPrimes2.grpOver ((Z.F (s.x i)).step a)).colImage (fun j => s.v j i) ≤
          D.grpPrimes2.grpOver (sub19 s.v (fun i => Z.F (s.x i)) s.β (a+s.β i)) := by
        refine (grpBd6 D.grpPrimes2 _ _).trans (D.grpPrimes2.grpOver.monotone ?_)
        simpa only [add_sub_cancel_right] using stepBd18 s.v (fun i => Z.F (s.x i)) s.β (a+s.β i) i
      calc colImage (fun j => s.v j i) (D.R.T.scale (-a) (D.R.mvPEqLam (s.x i) a))
          = D.R.T.scale (-a) ((D.grpPrimes2.grpOver ((Z.F (s.x i)).step a)).colImage fun j => s.v j i) := by
            rw [scalarIm2 _ _ hb, D.hGrpOver3 _ _ (hs.1 i)]
        _ ≤ D.R.T.scale (-a) (D.grpPrimes2.grpOver (sub19 s.v (fun i => Z.F (s.x i)) s.β (a+s.β i))) :=
            (CSys.monotoneA _ (scalarImMem _ hb) hS).2 h₂
        _ = D.R.T.scale (s.β i) (D.R.T.scale (-(a+s.β i)) _) := by
            rw [← CSys.singleEqMul _ _ hS]
            congr 1
            ring
        _ ≤ _ := (CSys.monotoneA _ (D.R.T.scaleC _ _ hS) hB.1).2 (hupAux _)
    have h₃:(D.R.U (s.x i)).colImage (fun j => s.v j i) ≤ D.R.T.scale (s.β i) B := comapSmIff.2 (h₁.trans inf_le_right)
    rw [← scalarIm2 _ _ hU]
    refine ((CSys.monotoneA _ (scalarImMem _ hU) hB').2 h₃).trans_eq ?_
    rw [← CSys.singleEqMul _ _ hB.1, neg_add_cancel, CSys.sId hB.1]
  refine ⟨B, hupAux, ?_⟩
  have hidx := CSys.comapNeEqInt hAlgMap8 hn
  rw [CSys.comapNe, D.R.T.rel_eq_zero_of_le hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← jd,
    ← repDegGt hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B hAlgMap8).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toMSys.relBd2 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]
end SupLeSupLeLeft
end APF
end
end

/- P.M58771 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace SupLeSupLeLeft
open SMS SMS.Sub
variable {ρ:Type} [Fintype ρ] [DecidableEq ρ] {n:ℕ}
/-- 同步伸缩标号与偏移量 -/
def liEqInl (x:ρ → PathP MAI) (b:ρ → ℝ) (v:Matrix ρ (Fin n) ℤ) (ξ ϑ:ℝ):FCS MAI ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).dilate ξ) fun _ => PathP.zero, rootA n b ξ ϑ⟩
/-- 以Real.exp t为首项构造expPos3 -/
def expPos3 (t:ℝ):ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩
/-- 高斯模型中expPos3 t非零 -/
theorem valNeZero227 (t:ℝ):expPos3 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'
variable {Z:PowModel} {x:ρ → PathP MAI} (hx: ∀ j, (x j).FSF) {b:ρ → ℝ} {v:Matrix ρ (Fin n) ℤ}
  {S:ℕ → Z.M.Sub ρ} (h:MatInt (fun j => Z.F (x j)) b v S) {ϑ:ℝ} (hValuePos_4:0 < ϑ)
omit [Fintype ρ] in
include hx in
/-- 由scale推得expAdm -/
theorem expAdm (t:ℝ):(liEqInl x b v (Real.exp t) ϑ).IsAdmissible PathP.FSF := by
  refine ⟨?_, matCols2 v⟩
  rintro (j | i)
  · exact evalIffMap.scale (hx j) (Real.exp_pos t)
  · exact evalIffMap.zero
omit [Fintype ρ] in
include hx in
/-- 逐点，把指数化为elim74 -/
theorem exp87 (t:ℝ) :
    (fun i => Z.F ((liEqInl x b v (Real.exp t) ϑ).x i)) = elim74 n (fun j => Z.F (x j)) (expPos3 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.evalIffEqRoots evalIffMap Z.model (hx j) (valNeZero227 t)
  · exact Z.rep.zero
section Local
variable {ℓ:ℕ} (hℓ:ℓ.Prime) (D:Z.LocAux ℓ)
/-- 用有限和定义relOver10 -/
def relOver10 (D:Z.LocAux ℓ) (v:Matrix ρ (Fin n) ℤ) (S:ℕ → Z.M.Sub ρ) (ϑ:ℝ):ℝ≥0∞ :=
  ∑ i:Fin n, D.R.T.rel (D.grpPrimes2.grpOver (S (i+1)))
    (D.R.T.subA ϑ (D.grpPrimes2.grpOver (S i) ⊔ colImage (fun j => v j i) D.R.T.o))
/-- 用求和定义relA11 -/
def relA11 (D:Z.LocAux ℓ) (x:ρ → PathP MAI) (b:ρ → ℝ) (φ t:ℝ):ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.sub76 (x j) (b j) t) (D.R.T.subA φ (D.R.mvPEqLam (x j) (b j)))
omit [DecidableEq ρ] in
include hx hℓ in
/-- 改写证极限为零 -/
theorem tendstoRel (φ:ℝ):Tendsto (relA11 D x b φ) atTop (𝓝 0) := by
  have one: ∀ j, Tendsto (fun t => D.R.T.rel (D.R.sub76 (x j) (b j) t) (D.R.T.subA φ (D.R.mvPEqLam (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (CSys.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem hSSIdMem (D.R.T.scaleC _ _
      (D.R.T.L_le_C _ (D.R.fMemMem (evalIffMap.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone6 evalIffMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim
omit [DecidableEq ρ] in
/-- 证明和式的收敛性 -/
theorem tendstoGt18:Tendsto (relOver10 D v S) atTop (𝓝 (∑ i:Fin n, D.R.T.rel (D.grpPrimes2.grpOver (S (i+1)))
    (D.grpPrimes2.grpOver (S i) ⊔ colImage (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (CSys.tendstoGtRel2 (D.grpPrimes2.pure (S (i+1))).1.1
    ((D.R.T.C ρ).sup_mem (D.grpPrimes2.pure (S i)).1.1 (scalarImMem _ hSSIdMem))).congr fun φ => ?_
  rw [CSys.subA, sup_comm]
  exact D.R.T.toMSys.rel9 le_sup_right _
include hx h in
/-- 用relA11控制指数 -/
theorem relBd58 (hValuePos_4:0 ≤ ϑ) (t:ℝ) :
    D.R.T.rel ((isUnitGtElim (liEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(liEqInl x b v (Real.exp t) ϑ).β i)
        (D.R.U ((liEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.grpPrimes2.grpOver (S 0)) (fun i:Fin n => colImage (fun j => v j i) D.R.T.o) ϑ) ≤ relA11 D x b (ϑ*(n+1)) t := by
  set Y:D.R.T.Sub ρ := Finset.univ.sup fun i:Fin n =>
    D.R.T.scale (ϑ*((i:ℕ)+1)) (colImage (fun j => v j i) D.R.T.o) with hY
  have hYAct:Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.scale_le _ (by positivity) _ (scalarImMem _ hSSIdMem)).trans (scalarBd _ _)
  have e:(isUnitGtElim (liEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(liEqInl x b v (Real.exp t) ϑ).β i)
      (D.R.U ((liEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ isUnitGtElim 1 fun j => D.R.sub76 (x j) (b j) t := by
    simp only [liEqInl, matEqInl, rootA, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have mvP12:(isUnitGtElim v fun i:Fin n => D.R.T.scale (ϑ*((i:ℕ)+1)) D.R.T.o) = Y := by
      simp only [hY, scalarIm2 _ _ hSSIdMem, isUnitGtElim]
    rw [mvP12, sup_comm, sup_inf_assoc_of_le _ hYAct, mat334]
    rfl
  have hTrId:Y ≤ low (D.grpPrimes2.grpOver (S 0)) (fun i:Fin n => colImage (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toMSys.rel9 hTrId]
  refine (relBd22 _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toMSys.relBd _ ?_) (D.R.T.toMSys.relBd5 _ _ _)
  rw [CSys.subA, SMS.Sub.subSubmodules, nId]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.hGrpOver3 _ _ (hx j)]
    refine (grpBd6 D.grpPrimes2 _ _).trans (D.grpPrimes2.grpOver.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (scalarBd2 (1:Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (colImage · _) (matE419 v j)
  · rw [CSys.univSupEq _ hSSIdMem]
    exact scalarBd _ _
include hx h hValuePos_4 hℓ in
/-- 用指数控制relOver10 -/
theorem eNNRealBd34 (t:ℝ):relOver10 D v S ϑ ≤
    ENNReal.ofReal (Z.J (liEqInl x b v (Real.exp t) ϑ)-Z.Δ ℓ (liEqInl x b v (Real.exp t) ϑ)) +
      relA11 D x b (ϑ*(n+1)) t := by
  obtain ⟨B, hB, hrel⟩ := grpEqReal hℓ D (expAdm hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [exp87 hx] at hB
  have hpure := fun k => (D.grpPrimes2.pure (S k)).1
  have h₁ := relBd41 (P := fun k => D.grpPrimes2.grpOver (S k))
    (V := fun i:Fin n => colImage (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.grpPrimes2.grpOver.monotone (h.mono hik hk)) (fun i => scalarImMem _ hSSIdMem) (fun i => ?_) hValuePos_4.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toMSys.relBd2 _ _ _).trans (add_le_add ?_ (relBd58 hx h D hValuePos_4.le t)))
    exact (D.R.T.toMSys.relBd7 _ _ _).trans hrel.le
  · have ho:D.grpPrimes2.grpOver (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.grpPrimes2.subE2 Z.rep.mass).trans (nId _)
    rw [← ho]
    exact (grpBd6 D.grpPrimes2 _ _).trans (D.grpPrimes2.grpOver.monotone (h.scalarLeAdd i))
  · have h₂ := hB (-(ϑ*k))
    rw [neg_neg] at h₂
    exact ((CSys.monotoneA _ (hpure k).1 (D.grpPrimes2.pure _).1.1).2
      (D.grpPrimes2.grpOver.monotone (h.matBd67 (valNeZero227 t) hValuePos_4 hk le_rfl))).trans h₂
  · exact (D.R.T.scale_le _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local
include hx h hValuePos_4 in
/-- 选取w控制对数和 -/
theorem eNNRealBd7 (D: ∀ ℓ:Nat.Primes, Z.LocAux ℓ) (P:Finset Nat.Primes) {ε:ℝ} (hε:0 < ε) :
    ∃ w ∈ mat370 (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FMS.rank ((Z.F (x j)).step (b j)))
        (fun i:Fin n => FMS.rank (S (i+1))-FMS.rank (S i)) k+ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ)*relOver10 (D ℓ) v S ϑ ≤
        ENNReal.ofReal (logEntropy (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) w)+ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have hMap_296: ∀ᶠ t in atTop, ∀ j, FMS.rank ((Z.F (x j)).step (b j-(ϑ*n+1)/Real.exp t)) ≤
      FMS.rank ((Z.F (x j)).step (b j))+ε := eventually_all.2 fun j =>
    (tendstoGtStep10 _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have hMap_303: ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ)*relA11 (D ℓ) x b (ϑ*(n+1)) t ≤
      ENNReal.ofReal (ε/2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendstoRel hx (b := b) ℓ.2 (D ℓ) (ϑ*(n+1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (hMap_296.and hMap_303).exists
  have hs := expAdm hx (b := b) (v := v) (ϑ := ϑ) t
  set s := liEqInl x b v (Real.exp t) ϑ with hsdef
  obtain ⟨sh, w, hsh, hw, hle⟩ := Z.model.primeDefectAxioms.star s hs
    (P.map ⟨fun ℓ:Nat.Primes => (ℓ:ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have hEDistinct: ∀ β', jd (Matrix.fromCols 1 v) (elim74 n (fun j => Z.F (x j)) (expPos3 t)) (rootA n b (expPos3 t) ϑ) +
      ∑ i, sh i*(β' i-rootA n b (expPos3 t) ϑ i) ≤
      jd (Matrix.fromCols 1 v) (elim74 n (fun j => Z.F (x j)) (expPos3 t)) β' := fun β' => by
    have:Z.J s + ∑ i, sh i*(β' i-s.β i) ≤ Z.J (s.withShifts β') := hsh β'
    rw [repDegGt hs, repDegGt (s := s.withShifts β') hs] at this
    rw [← exp87 hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, wMemMat hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.inlLeStep (valNeZero227 t) hValuePos_4 Z.rep.mass hEDistinct j).trans (h₁ j)
    · exact (h.inrLeAdd (valNeZero227 t) hValuePos_4 Z.rep.mass hEDistinct i).trans (le_add_of_nonneg_right hε.le)
  · have diffExp: ∀ ℓ:Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have hJA: ∀ ℓ:Nat.Primes, 0 ≤ Z.J s-Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.primeDefectAxioms.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ*(Z.J s-Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ)*relA11 (D ℓ) x b (ϑ*(n+1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (diffExp ℓ), ← mul_add]
          exact mul_le_mul_right (eNNRealBd34 hx h hValuePos_4 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (logEntropy s.v w+ε/2)+ENNReal.ofReal (ε/2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (diffExp ℓ) (hJA ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl
end SupLeSupLeLeft
end APF
end
end

/- P.M52081 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 选取w控制对数和 -/
theorem PowModel.matLeReal (Z:PowModel) (D: ∀ ℓ:Nat.Primes, Z.LocAux ℓ) {ρ:Type} [Fintype ρ] [DecidableEq ρ] (n:ℕ)
    (U:ρ → Z.M.Sub Unit) (v:Matrix ρ (Fin n) ℤ) (S:ℕ → Z.M.Sub ρ)
    (hU: ∀ j, U j ∈ Z.massRep.stepSubsps) (h0:S 0 = BinFm.piSp U)
    (hS: ∀ i:Fin n, S (i+1) = S i ⊔ SMS.Sub.colImage (fun j => (v j i:ℚ)) ⊤) (hn:S n = ⊤) :
    ∃ w, IsRowAllocation (Matrix.fromCols (1:Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FMS.rank (U j)) fun i:Fin n => FMS.rank (S (i+1))-FMS.rank (S i)) w ∧
      ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i:Fin n, (D ℓ).R.T.rel ((D ℓ).grpPrimes2.grpOver (S (i+1)))
        ((D ℓ).grpPrimes2.grpOver (S i) ⊔ SMS.Sub.colImage (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (logEntropy (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl:U = fun j => (Z.F (x j)).step (b j) := funext e
  have h:SupLeSupLeLeft.MatInt (fun j => Z.F (x j)) b v S := ⟨h0.trans (SupLeSupLeLeft.suppEqMat2 _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := SupLeSupLeLeft.eNNRealBd5 (A := Finset Nat.Primes × Set.Ioi (0:ℝ))
    (h.elimEqCard2 Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ)*SupLeSupLeLeft.relOver10 (D ℓ) v S a.2)
    fun a ε hε => SupLeSupLeLeft.eNNRealBd7 hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (SupLeSupLeLeft.tendstoGt18 (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ hValuePos_4 using le (P, ⟨ϑ, hValuePos_4⟩)
end APF
end
end

/- P.M48605 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- NumRk含res及red -/
structure NumRk (A:GsGeo ℚ) {T:CSys} (b:ClPure A.M T) (K:Type) [Field K] where
  res:GsGeo K
  red: ∀ {ι:Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  finrankBoundPolynomialIdentity: ∀ {ι} [Fintype ι] (S:A.M.Sub ι), FMS.rank (M := res.M) (red S) = FMS.rank S
  polynomialIdentityMemResidueField: ∀ (x:PathP MAI) a, x.FSF → red ((A.F x).step a) = (res.F x).step a
  polynomialIdentityEqFinrankBound: ∀ g ι [Fintype ι] (S:A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  poly3: ∀ {ι κ} [Fintype ι] [Fintype κ] (S:A.M.Sub ι) (S':A.M.Sub κ),
    red (S.directSum S':A.M.Sub (ι ⊕ κ)) = (red S).directSum (red S')
  polyIdBd: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:A.M.Sub ι),
    (red S).map (matZ _ t) ≤ red (S.map (matZ ℚ t)) ∧
    res.M.rel (red (S.map (matZ ℚ t))) ((red S).map (matZ _ t)) ≤
      T.rel (b.grpOver (S.map (matZ ℚ t))) ((b.grpOver S).map t)
end APF
end
end

/- P.M50916 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ClPure
variable {M:FMS.{0} ℚ} {T:CSys} (b:ClPure M T) {K:Type} [Field K] (r:T.DepDegDep K)
  {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 取polyE为r.ρ.comp b.grpOver -/
private def polyE:M.Sub ι →o r.M.Sub ι := r.ρ.comp b.grpOver
/-- 推出b.grpOver S∈T.C ι -/
private theorem zModIff (S:M.Sub ι):b.grpOver S ∈ T.C ι := (b.pure S).1.1
/-- 推出b.grpOver S≤T.o.pow ι -/
private theorem aboveBd (S:M.Sub ι):b.grpOver S ≤ T.o.pow ι := (b.pure S).1.2.1
/-- 核对polyE对秩的影响 -/
private theorem poly37 (S:M.Sub ι):FMS.rank (b.polyE r S) = FMS.rank S :=
  (r.hMem_5 _ (b.zModIff S) (b.aboveBd S)).trans (b.pure S).2
/-- 把b.polyE化为直和 -/
private theorem poly3 (S:M.Sub ι) (S':M.Sub κ) :
    b.polyE r (S.directSum S':M.Sub (ι ⊕ κ)) = (b.polyE r S).directSum (b.polyE r S') :=
  (congrArg r.ρ (b.dirSubmodules S S')).trans (r.hBBd3 _ (b.zModIff S) (b.aboveBd S) _ (b.zModIff S') (b.aboveBd S'))
/-- 由单调性证明polyIdBd -/
private theorem polyIdBd (t:Matrix κ ι ℤ) (S:M.Sub ι) :
    (b.polyE r S).map (matZ K t) ≤ b.polyE r (S.map (matZ ℚ t)) ∧
    r.M.rel (b.polyE r (S.map (matZ ℚ t))) ((b.polyE r S).map (matZ K t)) ≤
      T.rel (b.grpOver (S.map (matZ ℚ t))) ((b.grpOver S).map t) := by
  have e:(b.polyE r S).map (matZ K t) = r.ρ ((b.grpOver S).map t) := (r.mat369 t _ (b.zModIff S) (b.aboveBd S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel46 (b.zModIff _) (b.aboveBd _) (T.map_mem_C t _ (b.zModIff S)) ((b.map t S).trans (b.aboveBd _))).trans_le
    (T.relBd _ le_sup_left)
/-- 核对polyE对秩的影响 -/
private theorem poly39 {S S':M.Sub ι} (h:b.grpOver (S ⊔ S') = b.grpOver S ⊔ b.grpOver S') :
    FMS.rank (b.polyE r S ⊓ b.polyE r S') = FMS.rank (S ⊓ S') := by
  have sup:b.polyE r (S ⊔ S') = b.polyE r S ⊔ b.polyE r S' :=
    (congrArg r.ρ h).trans (r.hMem_7 _ (b.zModIff S) (b.aboveBd S) _ (b.zModIff S') (b.aboveBd S'))
  have mod := FMS.rankinf (b.polyE r S) (b.polyE r S')
  rw [← sup, b.poly37, b.poly37, b.poly37] at mod
  linarith [FMS.rankinf S S']
/-- 把上确界化为局部秩 -/
private theorem smsSub24 (v:Matrix ι κ ℤ) (U:κ → M.Sub Unit) :
    FMS.rank (M := r.M) (⨆ i, SMS.Sub.colImage (fun j => matZ K v j i) (b.polyE r (U i))) =
      T.locRank (SMS.Sub.isUnitGtElim v fun i => b.grpOver (U i)) := by
  have mem := CSys.smsMem2 v fun i => b.zModIff (U i)
  have le:(SMS.Sub.isUnitGtElim v fun i => b.grpOver (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.aboveBd _)
  rw [← r.hMem_5 _ mem le, r.sms13 v fun i => ⟨b.zModIff _, b.aboveBd _⟩, FMS.sms7]
  rfl
end ClPure
namespace PowModel.LocAux
variable {Z:PowModel} {P:ℕ} [hP:Fact P.Prime] (D:Z.LocAux P) (r:D.R.T.DepDegDep (ZMod P))
/-- 用外延性证明act4 -/
private theorem act4 {a:FMS.AppD (renamingGroup MAI) r.M}
    (ha: ∀ g S, (a.hom g).app Unit (D.grpPrimes2.polyE r S) = D.grpPrimes2.polyE r ((Z.massRep.act.hom g).app Unit S)) :
    Z.massRep.SubTopPair r.M (D.grpPrimes2.polyE r) a where
  logAbs := D.grpPrimes2.poly37 r
  top := (congrArg r.ρ (D.grpPrimes2.subE2 Z.rep.mass)).trans r.top14
  act := ha
  pair _ _ hx hx' β β' := D.grpPrimes2.poly39 r (D.step28 hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩: ∃ w, matZ (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.grpPrimes2.smsSub24 r w _).trans (Eq.trans ?_ (D.grpPrimes2.smsSub24 r w _).symm)
    have pow := fun i => D.hGrpOver3 _ (β i) (c.ofFnA (hx i)).1
    have sum := fun i => D.hGrpOver3 _ (β i) (c.ofFnA (hx i)).2
    exact (congrArg (fun V => D.R.T.locRank (SMS.Sub.isUnitGtElim w V)) (funext pow)).trans
      ((D.smsId18 hP.out c w x β hx).trans (congrArg (fun V => D.R.T.locRank (SMS.Sub.isUnitGtElim w V)) (funext sum)).symm)
/-- 由同余性证NumRk非空 -/
theorem zMod81:Nonempty (NumRk Z.massRep D.grpPrimes2 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zMod_102 P (D.sgProd hP.out)
  obtain ⟨a, hZModIntCastSurjective, hZModIntCastSurjective_2⟩ := r.subEqApp ZMod.intCast_surjective D.act
  have act: ∀ g ι [Fintype ι] (S:Z.M.Sub ι),
      (a.hom g).app ι (D.grpPrimes2.polyE r S) = D.grpPrimes2.polyE r ((Z.massRep.act.hom g).app ι S) := fun g ι _ S =>
    (hZModIntCastSurjective_2 g ι _ (D.grpPrimes2.zModIff S) (D.grpPrimes2.aboveBd S)).trans (congrArg r.ρ (D.act2 hP.out g S))
  exact ⟨{ res := (D.act4 r (a := ⟨a, hZModIntCastSurjective⟩) fun g => act g Unit).cardE
           red := D.grpPrimes2.polyE r
           finrankBoundPolynomialIdentity := D.grpPrimes2.poly37 r
           polynomialIdentityMemResidueField _ _ _ := rfl
           polynomialIdentityEqFinrankBound g ι _ S := (act g ι S).symm
           poly3 := D.grpPrimes2.poly3 r
           polyIdBd := D.grpPrimes2.polyIdBd r }⟩
end PowModel.LocAux
end APF
end
end

/- P.M02538 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
variable {K K':Type} [Field K] [Field K'] [Algebra K K']
/-- 把代数映射化为matZ K' t -/
private theorem algMap139 {ι κ:Type} (t:Matrix κ ι ℤ):(matZ K t).map (algebraMap K K') = matZ K' t := by
  ext k i
  simp
namespace FMS.BaseChange
variable {M:FMS.{0} K} {N:FMS.{0} K'} (B:FMS.BaseChange M N) {ι:Type} [Fintype ι]
/-- 以B.app ι为首项构造valIdL -/
private def valIdL (ι:Type) [Fintype ι]:M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩
/-- 将rel值化为M.rel S S' -/
private theorem rel62 (S S':M.Sub ι):N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [relEqReal2, RLat.rel, subCardEq, ← InfHomClass.map_inf, B.hSubGt]
end FMS.BaseChange
variable [Algebra.IsAlgebraic K K']
/-- 由同余性验证A.SubTopPair -/
private theorem GsGeo.val51 (A:GsGeo K) {N:FMS.{0} K'} (B:FMS.BaseChange A.M N)
    {b:FMS.AppD (renamingGroup MAI) N}
    (hb: ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubTopPair N (B.valIdL Unit) b where
  logAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i:κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PathP.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id
/-- 由单调性证NumRk A b K'非空 -/
theorem NumRk.appEqRel {A:GsGeo ℚ} {T:CSys} {b:ClPure A.M T} (r:NumRk A b K) :
    Nonempty (NumRk A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (r.res.val51 B fun g => ha g Unit).cardE
            red := (B.valIdL _).comp r.red
            finrankBoundPolynomialIdentity S := (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField x c hx := congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound g ι _ S := (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            poly3 S S' := (congrArg (B.app _) (r.poly3 S S')).trans (B.app9 _ _)
            polyIdBd t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.polyIdBd t S
  have e := B.kroneckerMapApplyOneApplyEq (matZ K t) (r.red S)
  rw [algMap139] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel62 _ _).trans_le rel)⟩
end APF
end
end

/- P.M80899 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 高斯模型中NumRk非空 -/
theorem PowModel.LocAux.surjEqCone {Z:PowModel} (P:Nat.Primes) (D:Z.LocAux P) :
    Nonempty (NumRk Z.massRep D.grpPrimes2 (AlgClosZMod P)) :=
  haveI:Fact P.1.Prime := ⟨P.2⟩
  D.zMod81.elim fun r => r.appEqRel (K' := AlgebraicClosure (ZMod P.1))
end APF
end
end

/- P.M72843 -/
section
namespace APF.DCB.CompVar
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType84实例 -/
local instance gi683x15x0:projectionType84 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
/-- 要求存在σ满足各项条件 -/
def LinCard7 (N v h s a:ℕ) {X:Type} (P:(X → F) → sm3):Prop :=
  ∀ (I Kv:Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (grpOverEqSpan:Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ:(I × Kv → F) → Equiv.Perm I,
      (∀ x, mvP2 (fun p => fldNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧ InrInl7 s a (cardLeFac σ) P
/-- 验证二进循环的LinCard7 -/
lemma toLex3 {N τ:ℕ} (v h:ℕ) (hN:N ≤ 2^τ) :
    LinCard7 N v h (N*(5*(h+τ)+3)) (N*τ) (PrA (J := Fin (2*N)) (smEnd := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ grpOverEqSpan hI hvAux => equivGtAdd grpOverEqSpan hI hN hvAux
variable {G B β L h n b s₁ a₁ s₂ a₂:ℕ} {Kv X₁ X₂:Type} {P₁:(X₁ → F) → sm3} {P₂:(X₂ → F) → sm3}
/-- 由cardLeFac构造toLex5 -/
def toLex5 (σ:(valSr (2^h+B) β × valSr8 L h Kv → F) → Equiv.Perm (valSr (2^h+B) β))
    (x:toLexA G B β × valSr8 L h Kv → F) (y:toLexA G (2^h+B) β × valSr8 L h Kv):F :=
  cardLeFac σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)
/-- 通过a构造toLex2 -/
def toLex2 {W:Type} (a:toLexA G B β × W → F) (z:Bd G B × Fin (β+1) × W):F := a (toLex (z.1, z.2.1), z.2.2)
/-- 由cardLeFac构造toLex4 -/
def toLex4 {W:Type} (π:(Bd G B × Fin (β+1) × W → F) → Equiv.Perm (Bd G B)) (a:toLexA G B β × W → F)
    (y:toLexA G B β × W):F := cardLeFac π (toLex2 a) (y.1.1, y.1.2, y.2)
/-- 用外延性传递InrInl7条件 -/
lemma toLex6 {σ:(valSr (2^h+B) β × valSr8 L h Kv → F) → Equiv.Perm (valSr (2^h+B) β)}
    (H:InrInl7 s₁ a₁ (cardLeFac σ) P₁) :
    InrInl7 ((G+1)*s₁) ((G+1)*a₁) (toLex5 (G := G) σ) (exCardVal (Fin (G+1)) P₁) := by
  refine (((SmCard10.inlMemInr (Fin (G+1)) H).mono (by simp) (by simp)).comp
    (fun (x:toLexA G B β × valSr8 L h Kv ⊕ toLexA G (2^h+B) β × valSr8 L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(constA8 g i).suppAlg Sum.inl, .exHt _]
  · simp only [exCardVal, prodId, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact propextExactsEq ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩
/-- 由同余性传递InrInl7条件 -/
lemma toLex8 {W:Type} {π:(Bd G B × Fin (β+1) × W → F) → Equiv.Perm (Bd G B)}
    (H:InrInl7 s₂ a₂ (cardLeFac π) P₂):InrInl7 s₂ a₂ (toLex4 π) P₂ := by
  refine (SmCard10.comp H (fun (x:toLexA G B β × W ⊕ toLexA G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .exHt _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact propextExactsEq ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩
variable [Fintype Kv]
/-- 以乘(G+1)的积约束基数 -/
lemma cardLeAdd11 (hb:L*h+card Kv+1 ≤ b) (hB:B+1 ≤ n) :
    card (toLexA G B β × valSr8 L h Kv) ≤ (G+1)*n*(β+1)*b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega
/-- 选取函数Φ满足SmCard10 -/
lemma zMod_140 (H₁:LinCard7 (n*(β+1)) b h s₁ a₁ P₁) (H₂:LinCard7 ((G+1)*n) ((β+1)*b) h s₂ a₂ P₂)
    (hb:L*h+card Kv+1 ≤ b) (r:ℕ):r ≤ L → ∀ B, B+1+r*2^h ≤ n →
    ∃ Φ:(toLexA G B β × valSr8 L h Kv → F) → sm3,
      SmCard10 (10^7*((G+1)*n*(β+1)*b)+r*((G+1)*s₁+s₂))
        (r*(2*((G+1)*n*(β+1)*b)+((G+1)*a₁+a₂))) Φ
        (exCardVal (Fin r) (evalEqZero (exCardVal (Fin (G+1)) P₁) P₂)) ∧
      ∀ x, InrInlH2 (r ≤ ·.1.1) x.curry → Φ x = adjTop (InrInlH x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := curryE (I := toLexA G B β) (smEnd := Fin L × Fin h) (Kv := Kv)
    have := cardLeAdd11 (G := G) (β := β) hb (show B+1 ≤ n by omega)
    have e:card (toLexA G B β)*(card (Fin L × Fin h)+card Kv+1) = card (toLexA G B β × valSr8 L h Kv) := by
      rw [Fintype.card_prod (toLexA G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (SmCard10.srMap h1 h2 fun _ => by simp [exCardVal]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, i1A, i2A⟩ := ih (by omega) (2^h+B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (valSr (2^h+B) β) (valSr8 L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Bd G (2^h+B)) (Fin (β+1) × valSr8 L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := cardLeAdd11 (G := G) (β := β) hb (show 2^h+B+1 ≤ n by omega)
    refine ⟨_, ((toLex6 s2).use ((toLex8 p2).use i1A)).elimA.logGtRec.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P:ValLex ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => toLex5 σ x (toLex (u, i), t))
        (π (toLex2 (toLex5 σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (toLex2 (toLex5 σ x))⟩
    exact (i2A (toLex4 π (toLex5 σ x)) (P.spec.2 hx)).trans (propextExactsEq P.spec.1)
variable {J smEnd:Type} [Fintype J] [Fintype smEnd]
/-- 用elim定义cardLeMul2 -/
def cardLeMul2 (f:toLexA G B β → Option J) (f':Fin L × Fin h → Option smEnd) (x:J × (smEnd ⊕ Kv) ⊕ Unit → F)
    (y:toLexA G B β × valSr8 L h Kv):F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))
omit [Fintype Kv] [Fintype J] [Fintype smEnd] in
/-- 展开得CompH (cardLeMul2 f f' · y) -/
lemma unfoldDsimp2 (f:toLexA G B β → Option J) (f':Fin L × Fin h → Option smEnd) (y:toLexA G B β × valSr8 L h Kv) :
    CompH (cardLeMul2 f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold cardLeMul2
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .exHt _]
  exacts [.const _, .exHt _]
omit [Fintype Kv] [Fintype J] [Fintype smEnd] in
/-- 将adjTop值化为DeductionA x -/
lemma elimEqDeduction {f:toLexA G B β → Option J} {f':Fin L × Fin h → Option smEnd} (hf: ∀ j, ∃ p, f p = some j)
    (hf':f'.Surjective) (x:J × (smEnd ⊕ Kv) → F):adjTop (InrInlH (cardLeMul2 f f' (Sum.elim x 0)).curry) = DeductionA x := by
  have tag: ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine propextExactsEq ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, cardLeMul2, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, cardLeMul2]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j
/-- 构造SmCard10所需见证 -/
lemma deductionA (H₁:LinCard7 (n*(β+1)) b h s₁ a₁ P₁) (H₂:LinCard7 ((G+1)*n) ((β+1)*b) h s₂ a₂ P₂)
    (hJA:card J ≤ (G+1)*(B+1)*(β+1)) (hvAux:card smEnd+1 ≤ L*h) (hb:L*h+card Kv+1 ≤ b)
    (hn:B+1+L*2^h ≤ n) :
    SmCard10 (1+(10^7*((G+1)*n*(β+1)*b)+L*((G+1)*s₁+s₂)))
      (1+L*(2*((G+1)*n*(β+1)*b)+((G+1)*a₁+a₂))) (DeductionA (J := J) (smEnd := smEnd) (Kv := Kv))
      (exCardVal (Fin L) (evalEqZero (exCardVal (Fin (G+1)) P₁) P₂)) := by
  obtain ⟨Φ, i1A, i2A⟩ := zMod_140 (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := toLexA G B β) (by simpa using hJA)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option smEnd) (β := Fin L × Fin h) (by simpa using hvAux)
  refine (i1A.mvPEqMap3 _ (unfoldDsimp2 (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [i2A _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (elimEqDeduction (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm
end
end APF.DCB.CompVar
end

/- P.M32845 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 选取col满足sm4 -/
theorem inlStrictBd2 (J smEnd Kg:Type) [Fintype J] [Fintype smEnd] [Fintype Kg] (σ η:ℕ) (hJA:card J ≤ 2^σ) (hη:η ≤ σ) :
    ∃ col:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J × Fin η → F,
      sm4 (10^12*card J*(card smEnd+card Kg+σ+1)^5) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrH (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ:Kg → F) (m:Fin η → F) (ρ:F),
          2^η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t}+2^η :=
  let ⟨col, inlGt, h⟩ := GalIsDom.inlStrictBd (smEnd := smEnd) (Kg := Kg) hJA η
  ⟨col, GalIsDom.sm198 inlGt (GalIsDom.powBd345 hη), h⟩
/-- 验证二进循环的SmCard4 -/
theorem card61 (T η:ℕ) (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv]
    (hJA:card J ≤ 2^(2*η)) :
    SmCard4 (10^15*card Q*2^(2*η)*(card Kv+(card smEnd+η+1)^5)) 0
      (20*card Q*2^(2*η)*(card Kv+card smEnd+η+1)) (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (smEnd := Fin η) (Kv := Kv)) :=
  MinInfDist.cardSm4 inlStrictBd2 T η Q J smEnd Kv hJA
/-- 验证二进循环的SmCard4 -/
theorem cardA55 (T N:ℕ) (J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv] (hT:10^8 ≤ T)
    (hJA:card J ≤ N) (h1:2^(T/2+1) ≤ N) (h2:N*(card smEnd+T)^8 ≤ 2^T) :
    SmCard4 (100*N*(card Kv+(card smEnd+T)^12)) (N*(card smEnd+T)^10) (100*N*(card Kv+card smEnd+T))
      (sm93 (T := T) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Fin 3) (J := Fin (16*N)) (smEnd := Fin T) (Kv := Kv)) :=
  MinInfDist.cardA54 inlStrictBd2 T N J smEnd Kv hT hJA h1 h2
end
end APF.DCB
end

/- P.M07977 -/
section
namespace APF.DCB.ClogLeClog
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
/-- 参数选择中有0<logAbs w -/
lemma valPos49 (w:ℕ):0 < logAbs w := pow_pos (Nat.succ_pos _) 3
/-- 比较logAbs在w和w'处 -/
lemma powSucc {w w':ℕ} (e:w ≤ w'):logAbs w ≤ logAbs w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3
/-- 分情形得logAbs (2*w)≤8*logAbs w -/
lemma mulBd92 (w:ℕ):logAbs (2*w) ≤ 8*logAbs w := by
  have:Nat.log 2 (2*w) ≤ Nat.log 2 w+1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc logAbs (2*w) ≤ (2*(Nat.log 2 w+1))^3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8*logAbs w := by rw [mul_pow, logAbs]; norm_num
/-- 整数运算得2^Nat.clog 2 a≤2*a -/
lemma clogLeMul {a:ℕ} (h:0 < a):2^Nat.clog 2 a ≤ 2*a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self 2 e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega
variable [V:Val] {frameA:Frame} {T h i:ℕ} {p q:AddBoxD} {W N τ u W' N' τ' u' k b η m:ℕ}
/-- 推出HFH frameA T h i q W N τ u -/
lemma frame40 (H:HFH frameA T h i p W N τ u) (e:p.Le q) (hF:frameA.Flat i (i+q.epA) h):HFH frameA T h i q W N τ u :=
  fun Q J smEnd Kv _ _ _ _ a b c d => (H Q J smEnd Kv a b c d).mono e hF
/-- 推出XB frameA T h i q N τ u -/
lemma frame33 (H:XB frameA T h i p N τ u) (e:p.Le q) (hF:frameA.Flat i (i+q.epA) h):XB frameA T h i q N τ u :=
  fun J smEnd Kv _ _ _ b c d => (H J smEnd Kv b c d).mono e hF
/-- 推出HFH frameA T h i p W' N' τ' u' -/
lemma frame27 (H:HFH frameA T h i p W N τ u) (a:W' ≤ W) (b:N' ≤ N) (c:τ' ≤ τ) (d:u' ≤ u) :
    HFH frameA T h i p W' N' τ' u' :=
  fun Q J smEnd Kv _ _ _ _ a' b' c' d' => H Q J smEnd Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)
/-- 用detLog推出HFH -/
lemma frame54 (hN:N ≤ 2^k) (hb:τ+u+2*k+4 ≤ b) :
    HFH frameA T h i ⟨0, 0, W*(1002*(N*b*(k+1)^2)), 0, 0⟩ W N τ u := by
  intro Q J smEnd Kv _ _ _ _ hQ hJA hτ hu
  refine Box.srMap ?_ fun x => SignExacts.inlMemInr fun g => SignExacts.inlMemInr fun q => SignExacts.adjTop _
  let := Val.aevalEqZero_2
  have one:sm14 (1002*(N*b*(k+1)^2)) (PrA (J := J) (smEnd := smEnd) (Kv := Kv)) := sm126 hJA hN (by omega)
  exact StarCastGtH.detLog (sm27 (smGtProd fun q:Q => smGt5 one (q, ·)) (Nat.mul_le_mul_right _ hQ))
/-- 由单调性传递HFH条件 -/
lemma frame38 (hN:N ≤ 2^(2*η)) (hu:(τ+η+1)^5 ≤ u) (hm:W*2^(2*η)*u ≤ m)
    (H:HFH frameA T h i p (W*(2*2^η)) (3*2^η) η u) :
    HFH frameA T h i (p+⟨0, 40*m, 2*10^15*m+40*m, 0, 0⟩) W N τ u := by
  intro Q J smEnd Kv _ _ _ _ hQ hJA hτ hvAux
  have h5:(card smEnd+η+1)^5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1:card smEnd+η+1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have isMaxAux12:card Q*2^(2*η)*u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((card61 T η Q J smEnd Kv (hJA.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ hvAux)
  · calc 10^15*card Q*2^(2*η)*(card Kv+(card smEnd+η+1)^5)
        ≤ 10^15*card Q*2^(2*η)*(2*u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*10^15*(card Q*2^(2*η)*u) := by ring
      _ ≤ 2*10^15*m := Nat.mul_le_mul_left _ isMaxAux12
  · calc 20*card Q*2^(2*η)*(card Kv+card smEnd+η+1)
        ≤ 20*card Q*2^(2*η)*(2*u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40*(card Q*2^(2*η)*u) := by ring
      _ ≤ 40*m := Nat.mul_le_mul_left _ isMaxAux12
  · simpa [zMod] using hQ
  · simp [zMod]
  · simp
/-- 由单调性验证XB -/
lemma frame48 (hT:10^8 ≤ T) (hN:N ≤ N') (h1:2^(T/2+1) ≤ N') (hu:(τ+T)^12 ≤ u) (hm:N'*u ≤ m)
    (hm':m ≤ 2^T) (H:HFH frameA T h i p 3 (16*N') T u) :
    XB frameA T h i (p+⟨0, 200*m, 200*m+200*m, N'*(τ+T)^11, 0⟩) N τ u := by
  intro J smEnd Kv _ _ _ hJA hτ hvAux
  have rkEqSm: ∀ e ≤ 12, (card smEnd+T)^e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have dimA: ∀ r ≤ u, 100*N'*(card Kv+r) ≤ 200*m := fun r hr =>
    calc 100*N'*(card Kv+r) ≤ 100*N'*(2*u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200*(N'*u) := by ring
      _ ≤ 200*m := Nat.mul_le_mul_left _ hm
  refine Box.use ((cardA55 T N' J smEnd Kv hT (hJA.trans hN) h1 ?_).mono (dimA _ (rkEqSm 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) hvAux)
  · exact (Nat.mul_le_mul_left _ (rkEqSm 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact dimA _ (by simpa using rkEqSm 1 (by norm_num))
end
end APF.DCB.ClogLeClog
end

/- P.M92213 -/
section
namespace APF.DCB.ClogLeClog
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {V:Val} {frameA:Frame} {T h i N N' τ u v:ℕ}
/-- 选取W控制k -/
lemma exFrameFlat (hT:10^8 ≤ T) (hN:N ≤ N') (h1:2^(T/2+1) ≤ N') (h2:16*N' ≤ 2^T) (hu:(τ+T)^12 ≤ u)
    (hvAux:N'*u ≤ v) (hv':v ≤ 2^T): ∃ W k, k ≤ T/4+4 ∧ W*2^k ≤ 24576*N' ∧ ∀ p:AddBoxD,
      frameA.Flat i (i+p.epA) h → HFH frameA T h i p W (2^k) k u →
      XB frameA T h i (p+⟨0, 10^19*v, 10^19*v, N'*(τ+T)^11, 0⟩) N τ u := by
  have inlInr_2:0 < N' := (pow_pos two_pos _).trans_le h1
  obtain ⟨m, hm⟩: ∃ m, m = Nat.clog 2 (16*N') := ⟨_, rfl⟩
  have m1:16*N' ≤ 2^m := hm ▸ Nat.le_pow_clog one_lt_two _
  have prodEqMul:m ≤ T := hm ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 h2
  have maxLeMaxRightMap:2^m ≤ 32*N' := hm ▸ (clogLeMul (by omega)).trans (by omega)
  obtain ⟨η, hη⟩: ∃ η, η = (m+1)/2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩: ∃ θ, θ = (η+3)/2 := ⟨_, rfl⟩
  have e1:2^(2*η) ≤ 64*N' :=
    calc 2^(2*η) ≤ 2^(m+1) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ 64*N' := by rw [pow_succ]; omega
  have e2:3*(2*2^η)*2^(2*θ) ≤ 3072*N' :=
    calc 3*(2*2^η)*2^(2*θ) ≤ 3*(2*2^η)*2^(η+3) := by gcongr; omega
      _ = 48*2^(2*η) := by ring
      _ ≤ 3072*N' := by omega
  have tag: ∀ a ≤ T*T, a^5 ≤ u := fun a ha =>
    calc a^5 ≤ (T*T)^5 := Nat.pow_le_pow_left ha 5
      _ = T^10 := by ring
      _ ≤ (τ+T)^10 := Nat.pow_le_pow_left (by omega) 10
      _ ≤ (τ+T)^12 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ u := hu
  have sm26:3*T ≤ T*T := Nat.mul_le_mul_right _ (by omega)
  refine ⟨3*(2*2^η)*(2*2^θ), θ+2, by omega, ?_, fun p hF H => ?_⟩
  · calc 3*(2*2^η)*(2*2^θ)*2^(θ+2) = 8*(3*(2*2^η)*2^(2*θ)) := by ring
      _ ≤ 24576*N' := by omega
  have second := frame38 (η := θ) (N := 3*2^η) (τ := η) (m := 3072*v)
    (calc 3*2^η ≤ 2^(η+2) := by rw [pow_add]; omega
      _ ≤ 2^(2*θ) := Nat.pow_le_pow_right two_pos (by omega))
    (tag _ (by omega)) ((Nat.mul_le_mul_right u e2).trans (by rw [mul_assoc]; omega))
    (frame27 H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have first := frame38 (η := η) (N := 16*N') (τ := T) (m := 192*v)
    (m1.trans (Nat.pow_le_pow_right two_pos (by omega))) (tag _ (by omega))
    (calc 3*2^(2*η)*u ≤ 3*(64*N')*u := by gcongr
      _ = 192*(N'*u) := by ring
      _ ≤ 192*v := by omega) second
  refine frame33 (frame48 hT hN h1 hu hvAux hv' first) ⟨le_rfl, ?_, ?_, le_rfl, le_rfl⟩ hF
  · show p.cm+40*(3072*v)+40*(192*v)+200*v ≤ p.cm+10^19*v
    omega
  · show p.s+(2*10^15*(3072*v)+40*(3072*v))+(2*10^15*(192*v)+40*(192*v)) +
      (200*v+200*v) ≤ p.s+10^19*v
    omega
/-- 选取w满足u -/
lemma powBd320 {x C n L:ℕ} (hx:0 < x) (hT:2 ≤ T) (n0:0 < n) (hn:n ≤ T) (hL:L ≤ Nat.log 2 T+1)
    (hu:T^(2*x+C+10) ≤ u): ∃ w, n ∣ w ∧ u ≤ x^L*w ∧ x^L*w ≤ 2*u ∧ C*(2*T)^5 ≤ w := by
  have periodPairWeierstrassP_2:0 < x^L := pow_pos hx L
  have hpowA:x^L ≤ T^(2*x) :=
    calc x^L ≤ (2^x)^(Nat.log 2 T+1) :=
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le L).trans (Nat.pow_le_pow_right (by positivity) hL)
      _ = (2^Nat.log 2 T*2)^x := by rw [← pow_succ, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T*T)^x := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) hT) x
      _ = T^(2*x) := by rw [pow_mul, sq]
  have logBd: ∀ r ≤ T^(C+10), x^L*r ≤ u := fun r hr =>
    (Nat.mul_le_mul hpowA hr).trans (by rwa [← pow_add, ← add_assoc])
  have d0:0 < x^L*n := Nat.mul_pos periodPairWeierstrassP_2 n0
  have hd:x^L*n ≤ u := logBd n (hn.trans (Nat.le_self_pow (by omega) T))
  have e:x^L*((u/(x^L*n)+1)*n) = u/(x^L*n)*(x^L*n)+x^L*n := by ring
  have lo := Nat.lt_div_mul_add (a := u) d0
  have up := Nat.div_mul_le_self u (x^L*n)
  refine ⟨(u/(x^L*n)+1)*n, Dvd.intro_left _ rfl, by omega, by omega, ?_⟩
  refine Nat.le_of_mul_le_mul_left ((logBd _ ?_).trans (by omega)) periodPairWeierstrassP_2
  calc C*(2*T)^5 ≤ T^C*(T*T)^5 :=
        Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hT) 5)
    _ = T^(C+10) := by ring
end
end APF.DCB.ClogLeClog
end

/- P.M78704 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType84实例 -/
local instance gi658x17x0:projectionType84 @Val.aevalEqZero_2 := @Val.aevalEqZero_2
open CompVar
/-- 构造SmCard4所需见证 -/
theorem cardSm5 (T k:ℕ) (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv] (hJA:card J ≤ 2^k) :
    SmCard4 (card Q*card J*(card Kv+2*k+3)) 0 (card Q*card J*(card Kv+2*k+2))
      (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm148 (Q := Q) (J := J) (smEnd := Unit ⊕ smEnd) (Kv := Kv ⊕ Bool × Fin (k+1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := elim21 (J := J) (smEnd := smEnd) (Kv := Kv) hJA
  have H:SmCard10 _ _ PrA DeductionA := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .exHt _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.inlMemInr Q).prodGt18 T
/-- 由hw推得powBd657 -/
private lemma powBd657 {G β L n d b τ₁ τ₂:ℕ} (EvalEvalCondition:0 < G) (hValuePos_27:0 < β) (n0:0 < n) (hLNonneg:0 < L*d)
    (hb:L*d ≤ b) :
    1+(10^7*(G*n*β*b)+L*(G*(n*β*(5*(d+τ₁)+3))+G*n*(5*(d+τ₂)+3))) ≤
      10^8*(L+1)*(G*n*β)*(b+τ₁+τ₂) ∧
    1+L*(2*(G*n*β*b)+(G*(n*β*τ₁)+G*n*τ₂)) ≤ 10*L*(G*n*β)*(b+τ₁+τ₂) := by
  have L1:0 < L := Nat.pos_of_mul_pos_right hLNonneg
  have d1:d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have b1A:0 < b := by omega
  have v1:G*n ≤ G*n*β := Nat.le_mul_of_pos_right _ hValuePos_27
  have v0:0 < G*n*β := by positivity
  have e: ∀ t, G*(n*β*t) = G*n*β*t := fun t => by ring
  rw [e, e]
  generalize G*n*β = V at *
  generalize G*n = U at *
  obtain ⟨w, hw⟩: ∃ w, w = b+τ₁+τ₂ := ⟨_, rfl⟩
  have mvPA:1 ≤ V*w := Nat.mul_pos v0 (by omega)
  have k1A:V*b ≤ V*w := by gcongr; omega
  have k2A:V*(5*(d+τ₁)+3) ≤ V*(8*w) := by gcongr; omega
  have k3:U*(5*(d+τ₂)+3) ≤ V*(8*w) := by gcongr; omega
  have k4:V*τ₁ ≤ V*w := by gcongr; omega
  have k5:U*τ₂ ≤ V*w := by gcongr; omega
  have k6:V*w ≤ L*(V*w) := Nat.le_mul_of_pos_left _ L1
  have frameA6 := Nat.mul_le_mul_left L (show V*(5*(d+τ₁)+3)+U*(5*(d+τ₂)+3) ≤ 16*(V*w) by linarith)
  have frame7 := Nat.mul_le_mul_left L (show 2*(V*b)+(V*τ₁+U*τ₂) ≤ 4*(V*w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩
/-- 用mono推出SmCard4 -/
theorem cardSm6 {T G β L B n d b τ₁ τ₂:ℕ} (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv]
    (EvalEvalCondition:0 < G) (hValuePos_27:0 < β) (constZeroA:0 < B) (hJA:card J ≤ G*B*β) (hvAux:card smEnd+card Kv+1 ≤ L*d)
    (hb:L*d+card smEnd+card Kv+1 ≤ b) (hn:B+L*2^d ≤ n) (h1:n*β ≤ 2^τ₁) (h2:G*n ≤ 2^τ₂) :
    SmCard4 (10^8*(L+1)*card Q*(G*n*β)*(b+τ₁+τ₂)) 0
      (10*L*card Q*(G*n*β)*(b+τ₁+τ₂)) (sm148 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
      (both (sm87 (Q := Q × Fin L × Fin G) (J := Fin (2*(n*β))) (smEnd := Fin τ₁) (Kv := Fin b))
        (sm87 (Q := Q × Fin L) (J := Fin (2*(G*n))) (smEnd := Fin τ₂) (Kv := Fin (β*b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 EvalEvalCondition
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 hValuePos_27
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constZeroA
  have H := (deductionA (J := J) (smEnd := smEnd) (Kv := Kv) (toLex3 b d h1) (toLex3 ((β+1)*b) d h2) hJA (by omega)
    (by omega) hn).inlMemInr Q
  have H' := H.target (g' := evalEqZero (exCardVal Q (exCardVal (Fin L) (exCardVal (Fin (G+1)) PrA))) (exCardVal Q (exCardVal (Fin L) PrA)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .exHt _)
    fun y => by simp only [evalEqZero, exCardVal, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := evalEqZero (exCardVal (Q × Fin L × Fin (G+1)) PrA) (exCardVal (Q × Fin L) PrA))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .exHt _)
    fun y => by simp only [evalEqZero, exCardVal, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := powBd657 (τ₁ := τ₁) (τ₂ := τ₂) EvalEvalCondition hValuePos_27 (show 0 < n by omega)
    (show 0 < L*d by omega) (show L*d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).prodGt18 T
  simp only [evalEqZero, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))
end
end APF.DCB
end

/- P.M08845 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w:ℕ} {γ:ℝ} {J smEnd T:Type} [Fintype J] [Fintype smEnd] [Fintype T]
  (A:matSg x w) (IsOpenIsConnected:addSgSm J smEnd T x w) (c:J → Bool ⊕ smEnd → F)
/-- 按两类分支定义cutElim -/
abbrev cutElim (J smEnd:Type) (x w:ℕ) := J × ((Bool ⊕ smEnd) ⊕ addSg x w) ⊕ Bool × J × addSg x w
/-- 验证匹配的CutWt -/
def CutElim:Prop := ∀ h a m,
  CutWt (Sum.elim (fun q:Bool × (addSg x w ⊕ sm7 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
          fun q:Bool × addSg x w => q.1 == h)
    (x*w - ∑ c:Fin (x+2), (if m (h, c) = 1 then (c.1*w:ℝ) else 0)+2*w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
/-- 用差定义mvP4 -/
def mvP4 (x w:ℕ) (α:J × inl16 (x+1) → F):ℝ :=
  (x+2)*w*wt (fun r:J × Bool × Bool => α (r.1, .inl r.2))-wt α*w/4
/-- 验证积满足rangeRenaming -/
def RangeWt (γ:ℝ):Prop := ∀ (κ:Fin (x+2)) (c:J × (Bool ⊕ smEnd) → F), rangeRenaming (fun j k => c (j, k)) →
  ∀ α:J × inl16 (x+1) → F, CutWt (fun r:J × addSg κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true))*(κ.1*w/2+2*w)+γ+mvP4 x w α)
    fun z => ∑ y, adjTop (∀ j, y (j, .inl (.inl true)) = α j)*(IsOpenIsConnected κ (Sum.elim (Sum.elim c z) y)*PrA y)
/-- 用求和定义Core -/
def Core (m:J → midMat x → F) (α:mid6 x → J × inl16 (x+1) → F) (z:cutElim J smEnd x w → F):sm3 :=
  ∑ σ:J × sm7 x w → F, (∑ θ:J → dEqAdd x × Fin w → F, adjTop (∀ j, θ j = θ (fderivInl c j)) *
    poly2 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, adjTop (∀ j, Y (j, .inl (.inl true)) = α κ j)*(algIndepEqZero IsOpenIsConnected c m (fun j q => σ (j, q)) κ Y*PrA Y)
omit [Val] in
/-- 由单调性验证CutWt -/
lemma cutWtGt5 {Λ:Type} (sd:Λ → Bool) (r:Bool × addSg x w → Λ):CutWt sd (x*w) fun z => sm94 fun q => z (r q) :=
  ((CutWt.inlMemInr fun k => (CutWt.cutWtGt (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prodId _).symm
/-- 按左右分支定义topBd3 -/
def topBd3 (h:Bool):cutElim J smEnd x w ⊕ J × sm7 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
/-- 用和定义ncardCard -/
def ncardCard (h:Bool) (m:midMat x → F) (w:ℕ):ℝ :=
  x*w-(∑ c:Fin (x+2), if m (.inr (h, c)) = 1 then (c.1*w:ℝ) else 0)/2+w
/-- 由exMatTr构造sm408 -/
def sm408 (m:J → midMat x → F) (z:cutElim J smEnd x w ⊕ J × sm7 x w → F) (j:J) (θ:dEqAdd x × Fin w → F):sm3 :=
  exMatTr A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))
variable {A IsOpenIsConnected c} {π:J → J} {m:J → midMat x → F}
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 由单调性验证CutWt -/
lemma cutGtSm5 (h:Bool) {j:J} (a:c j (.inl true) ≠ 1) (z:m j = 0) :
    CutWt (topBd3 c h) (ncardCard h (m j) w) fun y => ∑ θ, sm408 A c m y j θ := by
  refine (((CutWt.inlMemInr fun q => CutWt.detLog (T := fun y => adjTop (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cutWtGt5 (topBd3 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [ncardCard, z])).congr fun y => ?_
  have e: ∀ θ:dEqAdd x × Fin w → F, Sum.elim (0:midMat x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [sm408, exMatTr, a, z, ite_false, e, ← mul11, mul_assoc, sum4, prodId,
    funext_iff (g := (0:sm7 x w → F)), Pi.zero_apply]
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 验证积满足CutWt -/
lemma cutGtSm (h0:ElimAct A) (h2:CutElim A) (h:Bool) {j j':J} (k:c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e:m j = m j') :
    CutWt (topBd3 c h) (ncardCard h (m j) w+ncardCard h (m j') w) fun y => ∑ θ, sm408 A c m y j θ*sm408 A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).suppAlg (flag2 := topBd3 c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [topBd3, k])).mul
    (cutWtGt5 (topBd3 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [ncardCard, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [sm408, exMatTr, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl
omit [Val] [Fintype smEnd] in
/-- 验证积满足CutWt -/
lemma cutGtInl3 (h3:RangeWt IsOpenIsConnected γ) (h:Bool) (κ:mid6 x) (v:rangeRenaming fun j k => mat23 c (fun j => m j (.inr κ)) (j, k))
    (α:J × inl16 (x+1) → F):CutWt (topBd3 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ))*(κ.2.1*w/2+2*w)+γ+mvP4 x w α else 0)
      fun y => ∑ Y, adjTop (∀ j, Y (j, .inl (.inl true)) = α j)*(algIndepEqZero IsOpenIsConnected c m (fun j q => y (.inr (j, q))) κ Y*PrA Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).suppAlg (flag2 := topBd3 c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [topBd3, e, mat23]
  · refine CutWt.detLog false fun y y' o => ?_
    have: ∀ q:J × addSg κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [topBd3, e])
    simp only [algIndepEqZero, this]
omit [Val] in
/-- 用和控制基数和 -/
lemma ncardLeCard (h:Bool) (z: ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, ncardCard h (m j) w + ∑ κ:Fin (x+2), (wt (fun j => m j (.inr (h, κ))):ℝ)*(κ.1*w/2+2*w) ≤
      card J*(x*w)+3*card J*w := by
  have b2A: ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← sum79 fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_:j ∈ univ) => z j
  have b3A: ∑ κ:Fin (x+2), (wt (fun j => m j (.inr (h, κ))):ℝ)*(κ.1*w) =
      ∑ j, ∑ κ:Fin (x+2), if m j (.inr (h, κ)) = 1 then (κ.1*w:ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at b2A
  simp only [ncardCard, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, b3A, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right b2A w.cast_nonneg]
omit [Fintype smEnd] in
omit [Val] in
/-- 构造CutWt所需见证 -/
lemma cutEqCard (h0:ElimAct A) (h2:CutElim A) (h3:RangeWt IsOpenIsConnected γ) (v:rangeRenaming c) (z: ∀ j, ActInr (c j (.inl true)) (m j))
    (e: ∀ j, m j = m (fderivInl c j)) (α:mid6 x → J × inl16 (x+1) → F) (h:Bool) :
    CutWt (Sum.elim (fun _ => false) fun q:Bool × J × addSg x w => q.1 == h)
      (card J*(x*w)+3*card J*w+(x+2)*γ + ∑ κ, mvP4 x w (α (h, κ))) (Core A IsOpenIsConnected c m α) := by
  have hi := fderiv4 c v
  have one: ∀ j:{j // InlH c j}, CutWt (topBd3 c h)
      (ncardCard h (m j) w+if fderivInl c j = j then 0 else ncardCard h (m (fderivInl c j)) w)
      fun y => ∑ θ, sm408 A c m y j θ*if fderivInl c j = j then 1 else sm408 A c m y (fderivInl c j) θ := fun ⟨j, a⟩ => by
    by_cases n:fderivInl c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using cutGtSm5 h (inlNeOne hi n) ((z j).1 (inlNeOne hi n))
    · simpa only [n, ite_false] using cutGtSm h0 h2 h (inlE16 hi n a) (e j)
  refine ((CutWt.mprA _ ((CutWt.inlMemInr one).mul (CutWt.inlMemInr fun κ =>
    cutGtInl3 h3 h κ (iffRangeMat (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := ncardLeCard (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (inlCondIff hi) fun j => ncardCard h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← cardEqMap (inlCondIff hi) fun j θ => sm408 A c m (Sum.elim y σ) j θ]
    rfl
end
end APF.DCB.CompVal
end

/- P.M66759 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
/-- 取值为J ⊕ mid6 x×J×Bool -/
abbrev dualNum (J:Type) (x:ℕ) := J ⊕ mid6 x × J × Bool
/-- 按两类分支定义smMat10 -/
abbrev smMat10 (J:Type) (x w:ℕ) := J × (mat45 x w ⊕ sm7 x w) ⊕ Bool × dualNum J x
/-- 由mid6构造smMat4 -/
abbrev smMat4 (J T:Type) (x w:ℕ) := mid6 x × sm75 J T x w ⊕ Bool × dualNum J x
/-- 按两类分支定义addSg5 -/
abbrev addSg5 (J smEnd T:Type) (x w:ℕ) := (cutElim J smEnd x w ⊕ smMat10 J x w) ⊕ smMat4 J T x w
/-- 由Option构造ideal4 -/
abbrev ideal4 (J:Type) (x:ℕ) := Option (dEqAdd x) × J ⊕ mid6 x × J × inl16 (x+1)
/-- 按两类分支定义mat2 -/
abbrev mat2 (J smEnd:Type) (x:ℕ) :=
  (J × (Bool ⊕ smEnd) ⊕ J × midMat x) ⊕ mid6 x × J × inl16 (x+1) ⊕ Bool × dualNum J x ⊕ Bool × dualNum J x
variable {x w D i s u m:ℕ} {p:AMAlgD} {J smEnd T T':Type} [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T']
  (A:matSg x w) (IsOpenIsConnected:addSgSm J smEnd T x w) (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (e:(Option (dEqAdd x) ⊕ mid6 x) ⊕ T ↪ T')
/-- 由q.2.elim构造filter4 -/
def filter4 (c:J → Bool ⊕ smEnd → F) (m:J → midMat x → F) (q:Bool × dualNum J x):F :=
  q.2.elim (fun j => m j (.inl (.inl q.1))*c j (.inl false)) fun _ => 0
/-- 用积定义exNumFld2 -/
def exNumFld2 (Y:mid6 x → sm75 J T x w → F) (q:Bool × dualNum J x):F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
/-- 由adjTop构造sm165 -/
def sm165 (z:cutElim J smEnd x w → F) (a:smMat10 J x w → F):sm3 :=
  adjTop ((fun q => a (.inr q)) = filter4 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
/-- 用积定义hcoordInl -/
def hcoordInl (z:cutElim J smEnd x w → F) (a:smMat10 J x w → F):sm3 :=
  sm165 z a*hcoordEach A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
/-- 用积定义pAux -/
def pAux (z:addSg5 J smEnd T x w → F):sm3 :=
  adjTop ((fun q => z (.inr (.inr q))) = exNumFld2 fun κ k => z (.inr (.inl (κ, k)))) *
    (sm165 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      InjCat A IsOpenIsConnected (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
/-- 由q.1.elim构造elimEtaleLam -/
def elimEtaleLam (z:addSg5 J smEnd T x w → F) (q:ideal4 J x × ((Bool ⊕ T) ⊕ Fin w)):F :=
  q.1.elim (fun o => finNeIsInt etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
/-- 由toRHEqRank构造rangeInc -/
def rangeInc (z:addSg5 J smEnd T x w → F):ideal4 J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  toRHEqRank e (Sum.map Prod.fst Prod.fst) (elimEtaleLam etaleLam em z)
/-- 按左右分支定义matSg2 -/
def matSg2:mat2 J smEnd x → addSg5 J smEnd T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))
omit [Val] [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 把PrA化为IsLeftH -/
lemma rangeEqLam (z:addSg5 J smEnd T x w → F):PrA (rangeInc etaleLam em e z) = IsLeftH etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := inlE36 e _
omit [Val] [Fintype smEnd] in
/-- 将wt化为积 -/
lemma filterEqInl (c:J → Bool ⊕ smEnd → F) (m:J → midMat x → F) (b:Bool) :
    wt (fun j => filter4 c m (b, j)) = wt fun j => m j (.inl (.inl b))*c j (.inl false) := by
  rw [inl9]; exact congrArg (_ + ·) valEqZero103
omit [Val] [Fintype T] in
/-- 将权重展开为求和 -/
lemma sum154 (Y:mid6 x → sm75 J T x w → F) (b:Bool):wt (fun j => exNumFld2 Y (b, j)) = ∑ κ, trLePow2 (Y κ) b := by
  have k: ∀ a b:F, a*b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [inl9, smMem15]
  simp only [exNumFld2, Sum.elim_inl, Sum.elim_inr, valEqZero103, zero_add]
  simp only [wt, trLePow2, k]
variable {A}
omit [Val] [Fintype smEnd] in
/-- 用sum10推出FilterExp2 -/
lemma inlGt3 (h0:ElimAct A) (h1:ElimH A) (h2:AddElim A D i p) :
    FilterExp2 D i p (card J) 0 (fun z:cutElim J smEnd x w → F => PrA (fun j => z (.inl j)) *
      adjTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (hcoordInl A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine inrGt4 (f' := fun (z:cutElim J smEnd x w → F) v => hcoordEach A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z:cutElim J smEnd x w → F) v => filter4 (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (condNeInl fun z => ?_)
  refine (smId46 h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [sm94, prodId, Prod.forall (α := J)]; rfl
  · simp only [filterEqInl]
    exact sum10 fun v:J → mat45 x w ⊕ sm7 x w → F =>
      adjTop ((fun b => wt fun j => v j (maxIdealMem b)*z (.inl (j, .inl (.inl false)))) = k)*hcoordEach A _ _ _ v
omit [Val] [Fintype smEnd] [Fintype T'] in
/-- 用sum10推出FilterExp2 -/
lemma elimGt18 (h1:ElimH A) (hA: ∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s))
    (h3:RangeSg IsOpenIsConnected D (i+1) p u m) :
    FilterExp2 D (i+1) p (card (mid6 x)*u) (card J*(2*s)+card (mid6 x)*m)
      (fun z:(cutElim J smEnd x w → F) × (smMat10 J x w → F) => hcoordInl A z.1 z.2)
      (fun z a => pAux A IsOpenIsConnected (Sum.elim (Sum.elim z.1 z.2) a)*PrA (rangeInc etaleLam em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [pAux, rangeEqLam, mul_assoc]
  refine inrGt4 (f' := fun (z:(cutElim J smEnd x w → F) × (smMat10 J x w → F)) (Y:mid6 x × sm75 J T x w → F) => sm165 z.1 z.2 *
    (InjCat A IsOpenIsConnected (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k))*IsLeftH etaleLam em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => exNumFld2 fun κ k => Y (κ, k)) (condNeInl fun z => ?_)
  refine ((addGtMul2 (m' := 0) (cardGtSum IsOpenIsConnected etaleLam em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => sm165 z.1 z.2)
    (fun _ => (SignExacts.adjTop _).epA) fun _ => by simpa [sm165] using oneBd3 _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [sum154]
  exact sum10 fun Y:mid6 x → sm75 J T x w → F => adjTop ((fun b => ∑ κ, trLePow2 (Y κ) b) = k) *
    (sm165 z.1 z.2*(InjCat A IsOpenIsConnected _ _ _ _ _ Y*IsLeftH etaleLam em _ _ Y))
omit [Val] [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 构造rangeEqInl的见证 -/
lemma rangeEqInl (z z':addSg5 J smEnd T x w → F) (h:(fun q => z (matSg2 q)) = fun q => z' (matSg2 q)) :
    (∀ j, rangeInc etaleLam em e z (j, .inl (.inl true)) = rangeInc etaleLam em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]
end
end APF.DCB.CompVal
end

/- P.M61990 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w:ℕ} {γ:ℝ} {J smEnd T T':Type} [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T']
  {A:matSg x w} (IsOpenIsConnected:addSgSm J smEnd T x w) (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (e:(Option (dEqAdd x) ⊕ mid6 x) ⊕ T ↪ T')
/-- 要求存在ρ满足非等条件 -/
def RangeElim2:Prop := ∀ (κ:Fin (x+2)) (c:J × (Bool ⊕ smEnd) → F), rangeRenaming (fun j k => c (j, k)) →
  ∃ ρ:J × Bool × Bool → F, ∀ z y, IsOpenIsConnected κ (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0 →
    ∀ r:J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r
/-- 按左右分支定义sa2 -/
def sa2 (m:J → midMat x → F) (θ:J → dEqAdd x × Fin w → F) (σ:J × sm7 x w → F) (f:Bool × dualNum J x → F):smMat10 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
/-- 按左右分支定义mvPMvP2 -/
def mvPMvP2 (Y:mid6 x → sm75 J T x w → F) (f:Bool × dualNum J x → F):smMat4 J T x w → F := Sum.elim (fun q => Y q.1 q.2) f
omit [Val] in
/-- 逐项证交换两重求和次序 -/
lemma sumEqSA (G:(smMat10 J x w → F) → sm3): ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (sa2 m θ σ f) := by
  rw [sumEqElim]
  refine (sum10 fun v:J → mat45 x w ⊕ sm7 x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [elimGt4, elimGt4]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum10 fun σ:J → sm7 x w → F => ∑ θ, ∑ f, G (sa2 m θ (fun q => σ q.1 q.2) f)).symm
omit [Val] in
/-- 把求和化为二重和 -/
lemma sum336 (G:(smMat4 J T x w → F) → sm3): ∑ a, G a = ∑ Y, ∑ f, G (mvPMvP2 Y f) := by
  rw [sumEqElim]
  exact sum10 fun Y:mid6 x → sm75 J T x w → F => ∑ f, G (mvPMvP2 Y f)
omit [Val] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 由pAux推得inlEqMonomial -/
lemma inlEqMonomial (h1:ElimH A) (z:addSg5 J smEnd T x w → F):pAux A IsOpenIsConnected z*PrA (rangeInc etaleLam em e z) =
    adjTop ((fun q => z (.inr (.inr q))) = exNumFld2 fun κ k => z (.inr (.inl (κ, k)))) *
    (sm165 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (adjTop (rangeRenaming (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (fderivInl (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      poly2 A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, algIndepEqZero IsOpenIsConnected (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        PrA fun k => z (.inr (.inl (κ, k))))) := by
  rw [pAux, rangeEqLam, mul_assoc, mul_assoc, etaleEqRenaming IsOpenIsConnected etaleLam em h1]
/-- 要求MidRange含ok及eq -/
structure MidRange (c:J → Bool ⊕ smEnd → F) (m:J → midMat x → F) (Y:mid6 x → sm75 J T x w → F) (f₁ f₂:Bool × dualNum J x → F) :
    Prop where
  vandermondeEqProd:rangeRenaming c
  ok: ∀ j, ActInr (c j (.inl true)) (m j)
  eq: ∀ j, m j = m (fderivInl c j)
  one:f₁ = filter4 c m
  two:f₂ = exNumFld2 Y
  tr: ∃ σ, ∀ κ, algIndepEqZero IsOpenIsConnected c m σ κ (Y κ)*PrA (Y κ) ≠ 0
omit [Val] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 构造MidRange所需见证 -/
lemma inlGtInr2 (h1:ElimH A) {z:addSg5 J smEnd T x w → F} (h:pAux A IsOpenIsConnected z*PrA (rangeInc etaleLam em e z) ≠ 0) :
    MidRange IsOpenIsConnected (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [inlEqMonomial IsOpenIsConnected etaleLam em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(prodIndep c).1, fun j => (valEqZero219 h1 d j).1, fun j => funext fun k => congrFun ((prodIndep c).2 j) (.inl k),
    prodIndep b, prodIndep a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩
omit [Val] [Fintype J] [Fintype smEnd] [Fintype T] in
/-- 用外延性得f₂=exNumFld2 Y' -/
lemma MidRange.twoFderivEq (h4:RangeElim2 IsOpenIsConnected) {c:J → Bool ⊕ smEnd → F} {m:J → midMat x → F} {Y Y':mid6 x → sm75 J T x w → F}
    {f₁ f₂} (h:MidRange IsOpenIsConnected c m Y f₁ f₂) {σ} (h': ∀ κ, CompVal.algIndepEqZero IsOpenIsConnected c m σ κ (Y' κ)*PrA (Y' κ) ≠ 0)
    (a: ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))):f₂ = exNumFld2 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (iffRangeMat (L := Unit) (fderiv4 c h.vandermondeEqProd) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)
omit [Val] [Fintype T'] in
/-- 逐项，把二重和化为积 -/
lemma elimEqInl4 (h1:ElimH A) (h4:RangeElim2 IsOpenIsConnected) {z₀:addSg5 J smEnd T x w → F} (h:pAux A IsOpenIsConnected z₀*PrA (rangeInc etaleLam em e z₀) ≠ 0)
    (z:cutElim J smEnd x w → F) :
    ∑ a₁, ∑ a₂, adjTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matSg2 q)) = fun q => z₀ (matSg2 q)) *
      (pAux A IsOpenIsConnected (Sum.elim (Sum.elim z a₁) a₂)*PrA (rangeInc etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) =
    adjTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A IsOpenIsConnected (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := inlGtInr2 IsOpenIsConnected etaleLam em e h1 h
  have nm: ∀ m θ σ f₁ (Y:mid6 x → sm75 J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (sa2 m θ σ f₁)) (mvPMvP2 Y f₂) (matSg2 q)) = fun q => z₀ (matSg2 q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × midMat x), Sum.forall (α := J × _), Sum.forall (α := mid6 x × _),
      Sum.forall (α := Bool × dualNum J x), Prod.forall (α := J), Prod.forall (α := mid6 x), matSg2, sa2, mvPMvP2, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sumEqSA, sum336, nm]
  simp only [inlEqMonomial IsOpenIsConnected etaleLam em e h1, Sum.elim_inl, Sum.elim_inr, sa2, mvPMvP2, sm165]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc:(fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, valEqZero75, zero_mul, sum_const_zero]
  simp only [hc, ← mul11, mul_assoc, ← mul_sum, sum4, one4, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum8, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1:(∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (fderivInl c j)) (θ (fderivInl c j))) ↔ ∀ j, θ j = θ (fderivInl c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => adjTop _), prodId, one2 L.one, one2 L.vandermondeEqProd, propextExactsEq e1]
  by_cases a: ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [valEqZero9 a, zero_mul, mul_zero]
  by_cases n: ∏ κ, algIndepEqZero IsOpenIsConnected c m (fun j k => σ (j, k)) κ (Y κ)*PrA (Y κ) = 0
  · simp only [n, mul_zero]
  rw [one2 (L.twoFderivEq IsOpenIsConnected h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring
omit [Val] [Fintype T'] in
/-- 验证积满足CutWt -/
lemma elimGt20 (h0:ElimAct A) (h1:ElimH A) (h2:CutElim A) (h3:RangeWt IsOpenIsConnected γ) (h4:RangeElim2 IsOpenIsConnected) (ν:mat2 J smEnd x → F)
    (h:Bool):CutWt (Sum.elim (fun _ => false) fun q:Bool × J × addSg x w => q.1 == h)
      (card J*(x*w)+3*card J*w+(x+2)*γ + ∑ κ, mvP4 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z:cutElim J smEnd x w → F => ∑ a₁, ∑ a₂, adjTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matSg2 q)) = ν) *
        (pAux A IsOpenIsConnected (Sum.elim (Sum.elim z a₁) a₂)*PrA (rangeInc etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n: ∃ z₀:addSg5 J smEnd T x w → F, (fun q => z₀ (matSg2 q)) = ν ∧ pAux A IsOpenIsConnected z₀*PrA (rangeInc etaleLam em e z₀) ≠ 0
  swap
  · refine CutWt.aevalIff.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, prodIndep (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := inlGtInr2 IsOpenIsConnected etaleLam em e h1 n
  have loc:CutWt (Sum.elim (fun _ => false) fun q:Bool × J × addSg x w => q.1 == h) 0 fun z:cutElim J smEnd x w → F =>
      adjTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutWt.detLog false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cutEqCard h0 h2 h3 L.vandermondeEqProd L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (elimEqInl4 IsOpenIsConnected etaleLam em e h1 h4 n)
end
end APF.DCB.CompVal
end

/- P.M23871 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w N τ C₁ s:ℕ} {J smEnd:Type} [Fintype J] [Fintype smEnd]
omit [Val] in
/-- 化简得card (mid6 x)=2*(x+2) -/
lemma cardEqAdd4:card (mid6 x) = 2*(x+2) := by simp
omit [Val] in
/-- 整数运算得card (midMat x)=3*x+7 -/
lemma cardEqAdd8:card (midMat x) = 3*x+7 := by simp; omega
omit [Val] in
/-- 化简得card (mat45 x w)≤2*(x+2)*w -/
lemma cardLeAdd17 (h:3*x+7 ≤ w):card (mat45 x w) ≤ 2*(x+2)*w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x*w)]
omit [Val] in
/-- 化简得card (sm7 x w)≤2*(x+2)^2*w -/
lemma cardLePow49:card (sm7 x w) ≤ 2*(x+2)^2*w := by
  have := sum_le_card_nsmul (univ:Finset (Fin (x+2))) (fun c => c.1*w) ((x+2)*w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
omit [Val] in
/-- 推出card (dualNum J x)≤5*(x+2)*N -/
lemma cardLeAdd7 (hN:card J ≤ N):card (dualNum J x) ≤ 5*(x+2)*N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x*N)]
omit [Val] in
/-- 用20*(x+2)^2*N控制基数 -/
lemma cardLePow39 (hN:card J ≤ N):card (mid6 x × J × inl16 (x+1)) ≤ 20*(x+2)^2*N := by
  have:card (inl16 (x+1)) ≤ 10*(x+2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, cardEqAdd4]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
omit [Val] in
/-- 用100*(x+2)^2*N控制基数 -/
lemma cardLePow26 (hN:card J ≤ N):card (ideal4 J x) ≤ 100*(x+2)^2*N := by
  have := cardLePow39 (x := x) hN
  have:card (Option (dEqAdd x) × J) ≤ 2*(x+2)^2*N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x+2)^2*N)]
omit [Val] in
/-- 推出x+2≤(x+2)^2 -/
lemma addLePow25:x+2 ≤ (x+2)^2 := Nat.le_self_pow two_ne_zero _
omit [Val] in
/-- 以乘100的积约束和 -/
lemma cardLePow25 (hN:card J ≤ N) (h:3*x+7 ≤ w) (h':τ+C₁+2 ≤ w) :
    card (smMat10 J x w)+card (smMat4 J (Fin (τ+C₁)) x w) ≤ 100*(x+2)^2*N*w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((cardLeAdd17 h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 addLePow25)))
    (cardLePow49 (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((cardLeAdd7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 addLePow25)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (cardLePow39 (x := x) hN)
    (show card ((Bool ⊕ Fin (τ+C₁)) ⊕ Fin w) ≤ 2*w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := mid6 x × _), Fintype.card_prod J, Fintype.card_sum (α := mat45 x w),
    Fintype.card_prod Bool (dualNum J x), Fintype.card_prod (mid6 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x+2)^2*N*w)]
omit [Val] in
/-- 以乘100的积约束基数 -/
lemma cardLePow23 (hN:card J ≤ N) (hT:card smEnd ≤ τ):card (mat2 J smEnd x) ≤ 100*(x+2)^2*N*(τ+1) := by
  have t:1 ≤ τ+1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ smEnd) ≤ (x+2)^2*(τ+1) by
    have := Nat.mul_le_mul_right (τ+1) (addLePow25 (x := x)); simp; nlinarith [Nat.zero_le (x*τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (midMat x) ≤ 4*(x+2)^2 by
    have := addLePow25 (x := x); rw [cardEqAdd8]; omega)) t
  have a3 := Nat.mul_le_mul (cardLePow39 (x := x) hN) t
  have a4A := Nat.mul_le_mul ((cardLeAdd7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 addLePow25))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := mid6 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (midMat x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x+2)^2*N*(τ+1))]
omit [Val] in
/-- 以乘2000的积约束和 -/
lemma cardLePow (hN:card J ≤ N) (h:3*x+7 ≤ w):card (Bool × dualNum J x)+(card (Bool × dualNum J x) +
    (card J*(200*(s+x*w+card (mat45 x w)+card (sm7 x w)))+card (mid6 x)*(C₁*N*(s+w)))) ≤
    2000*(x+2)^2*(C₁+1)*N*(s+w) := by
  have q := addLePow25 (x := x)
  have a1:s+x*w+card (mat45 x w)+card (sm7 x w) ≤ 5*(x+2)^2*(s+w) := by
    have := cardLeAdd17 h; have := cardLePow49 (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x*s)]
  have a2 := Nat.mul_le_mul ((cardLeAdd7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s+w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, cardEqAdd4]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁*N*(s+w)) q, Nat.zero_le ((x+2)^2*N*(s+w)),
    Nat.zero_le ((x+2)^2*(C₁*N*(s+w)))]
omit [Val] in
/-- 线性组合证积同时作上界 -/
lemma filterLeDist2 (hN:card J ≤ N):card J*(2*s)+card (mid6 x)*(C₁*N*(s+w)) ≤
    2000*(x+2)^2*(C₁+1)*N*(s+w) ∧ card J*(2*s)+card (mid6 x)*(N*((x+1)*w)) ≤
    2000*(x+2)^2*(C₁+1)*N*(s+w) := by
  have q := addLePow25 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2*s ≤ (x+2)^2*(s+w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2*(x+2)*N) (show (x+1)*w ≤ (x+2)*(s+w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [cardEqAdd4]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁*N*(s+w)) q, Nat.zero_le ((x+2)^2*N*(s+w)),
    Nat.zero_le ((x+2)^2*(C₁*N*(s+w))), Nat.zero_le ((x+2)*(C₁*N*(s+w)))]
end
end APF.DCB.CompVal
end

/- P.M25109 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w:ℕ} {J smEnd T T':Type} [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T']
  {A:matSg x w} (IsOpenIsConnected:addSgSm J smEnd T x w) (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (e:(Option (dEqAdd x) ⊕ mid6 x) ⊕ T ↪ T')
/-- 用2*trLePow2 y b控制权重 -/
def RangeElim:Prop := ∀ (κ:Fin (x+2)) (c:J × (Bool ⊕ smEnd) → F), rangeRenaming (fun j k => c (j, k)) →
  ∀ z y, IsOpenIsConnected κ (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0 →
    ∀ b, wt (fun r:J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2*trLePow2 y b
omit [Val] [Fintype smEnd] in
/-- 以乘2的积约束wt b -/
lemma inlBd6 {c:J → Bool ⊕ smEnd → F} {π:J → J} (h:IsAlgInlIdCond c π) {b:J → F}
    (z: ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e: ∀ j, b j = b (π j)) :
    wt b ≤ 2*wt fun j => b j*c j (.inl false) := by
  have k: ∀ a b:F, a*b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k': ∀ a b:F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have: #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => castEqOne.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega
variable {IsOpenIsConnected} {c:J → Bool ⊕ smEnd → F} {m:J → midMat x → F} {Y:mid6 x → sm75 J T x w → F} {f₁ f₂:Bool × dualNum J x → F}
omit [Fintype T] in
omit [Val] [Fintype smEnd] in
/-- 逐项比较两侧和式 -/
lemma MidRange.inlLeCard4 (h:MidRange IsOpenIsConnected c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J+(x+1)*(2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a: ∑ j, hvAux (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [hvAux, h.one, filterEqInl, mul_sum]
    rw [sum79 fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => inlBd6 (fderiv4 c h.vandermondeEqProd) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← sum79 fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)
omit [Fintype smEnd] in
omit [Val] [Fintype T] in
/-- 由sum_comm推得inlLeSum -/
lemma MidRange.inlLeSum (h5:RangeElim IsOpenIsConnected) (h:MidRange IsOpenIsConnected c m Y f₁ f₂) :
    ∑ κ, wt (fun r:J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, sum154, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (iffRangeMat (L := Unit) (fderiv4 c h.vandermondeEqProd) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [sum41, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega
omit [Val] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 按定义，将wt化为和 -/
lemma rangeEqInl2 (z:addSg5 J smEnd T x w → F):wt (fun j => rangeInc etaleLam em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [inl9, smMem15, smMem15, Fintype.sum_option]
  rfl
omit [Val] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 由rangeEqInl2推得cardBd101 -/
lemma cardBd101 (h1:ElimH A) (h5:RangeElim IsOpenIsConnected) {N:ℕ} (hN:card J ≤ N) {z:addSg5 J smEnd T x w → F}
    (h:pAux A IsOpenIsConnected z*PrA (rangeInc etaleLam em e z) ≠ 0) :
    ∑ h, (card J*(x*w)+3*card J*w+(x+2)*(N*w/(2*(x+2))) +
      ∑ κ, mvP4 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2*(card J*(x*w))+9*N*w-wt (fun j => rangeInc etaleLam em e z (j, .inl (.inl true)))*w/4+2*(x+2)*w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j)))))+wt fun j => z (.inr (.inr (c, j))):ℕ) := by
  have L := inlGtInr2 IsOpenIsConnected etaleLam em e h1 h
  have b1A := L.inlLeCard4
  have b2A := L.inlLeSum h5
  have b3A := eNNRealLeMul fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have b4A:((x+2)*(N*w/(2*(x+2))):ℝ) = N*w/2 := by field_simp
  rw [rangeEqInl2, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    mvP4 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), b4A, sum_add_distrib (M := ℕ)]
  simp only [mvP4, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at b1A b2A b3A hN
  push_cast
  have finsuppStrictBd:(0:ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right b1A finsuppStrictBd, mul_le_mul_of_nonneg_right b3A finsuppStrictBd, mul_le_mul_of_nonneg_right hN finsuppStrictBd,
    mul_le_mul_of_nonneg_left b2A (show (0:ℝ) ≤ (x+2)*w by positivity),
    (by positivity:(0:ℝ) ≤ x*w*n₁), (by positivity:(0:ℝ) ≤ w*n₁), (by positivity:(0:ℝ) ≤ N*w)]
end
end APF.DCB.CompVal
end

/- P.M45687 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w D i s s':ℕ} {J smEnd T T' ι:Type} [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T']
  {A:matSg x w} {IsOpenIsConnected:addSgSm J smEnd T x w} (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (e:(Option (dEqAdd x) ⊕ mid6 x) ⊕ T ↪ T')
/-- 化简验证sm14 -/
lemma smGt85 (r:Bool × addSg x w → ι):sm14 (x*w) fun z:ι → F => sm94 fun q => z (r q) := by
  simpa [sm94] using smGt fun k:addSg x w => smGt2 (.exHt (r (false, k))) (.exHt (r (true, k))) (.exHt (r (true, k)))
    fun a b _ => a = b
omit [Fintype smEnd] in
/-- 用exHt推出sm14 -/
lemma smCard16 (hA: ∀ b, sm14 s (A b)) (c:Bool ⊕ smEnd → ι) (u:mat45 x w → ι) (σ:sm7 x w → ι) (y:addSg x w → ι)
    (t:Bool × addSg x w → ι):sm14 (200*(s+x*w+card (mat45 x w)+card (sm7 x w))) fun z:ι → F =>
      exMatTr A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have:Nonempty ι := ⟨c (.inl true)⟩
  have a: ∀ b, sm14 s fun z:ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .exHt _)
  exact sm27 (sm8 (.exHt _) (sm8 (.exHt _) (a _) ((a _).mul (smGt85 t)))
    ((smGt3 (smGt8 (fun _ => .exHt _) fun _ => .const _) (smGt8 (fun _ => .exHt _) fun _ => .const _)).mul (smGt85 t)))
    (by omega)
/-- 构造sm14所需见证 -/
lemma smGt92 {Q:Type} [Fintype Q] (f:Q → ι) {g:(ι → F) → Q → F}
    (h: ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a*z b) :
    sm14 (card Q) fun z => adjTop ((fun q => z (f q)) = g z) := by
  refine (smGt (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => propextExactsEq funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [smGt2 (.exHt (f q)) (.exHt (f q)) (.exHt (f q)) fun a _ _ => a = 0,
    smGt2 (.exHt (f q)) (.exHt a) (.exHt b) fun a b c => a = b*c]
omit [Fintype T] in
omit [Fintype smEnd] in
/-- 用exHt推出sm14 -/
lemma smCard9 (hA: ∀ b, sm14 s (A b)) (hL: ∀ κ, sm14 s' (IsOpenIsConnected κ)) :
    sm14 (card (Bool × dualNum J x)+(card (Bool × dualNum J x) +
      (card J*(200*(s+x*w+card (mat45 x w)+card (sm7 x w)))+card (mid6 x)*s'))) (pAux A IsOpenIsConnected) := by
  refine (smGt92 _ ?_).mul ((smGt92 (ι := addSg5 J smEnd T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((smGtProd fun j => smCard16 (ι := addSg5 J smEnd T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (smGtProd fun κ:mid6 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .exHt _
omit [Val] [Fintype smEnd] [Fintype T] in
/-- CoeffSupp对幂的封闭性 -/
lemma addLeCard9 (hA: ∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s))
    (hL: ∀ κ y, CoeffSupp (i+1) (i+1+1) (IsOpenIsConnected κ y) ∧ idealEqLog D (IsOpenIsConnected κ y) ≤ 2^s') (z:addSg5 J smEnd T x w → F) :
    CoeffSupp i (i+2) (pAux A IsOpenIsConnected z) ∧ idealEqLog D (pAux A IsOpenIsConnected z) ≤ 2^(card J*(2*s)+card (mid6 x)*s') := by
  refine ⟨(SignExacts.adjTop _).epA.mul ((SignExacts.adjTop _).epA.mul (((polyLeCard4 hA _ _).1.mono le_rfl (by omega)).mul
    (CoeffSupp.inlMemInr fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [pAux, mul_comm, sm165, mul_comm (adjTop _), pow_add]
  exact mulLeR3 (mulLeR3 (mulLeCard.trans (mul_le_mul (polyLeCard4 hA _ _).2 (prodLeCard2 fun κ => (hL ..).2)
    (valNN ..) (by positivity))) _) _
omit [Val] [Fintype J] [Fintype smEnd] [Fintype T] [Fintype T'] in
/-- 用exHt推出CompH -/
lemma rangeIncGt (q:ideal4 J x × ((Bool ⊕ T') ⊕ Fin w)):CompH fun z:addSg5 J smEnd T x w → F => rangeInc etaleLam em e z q := by
  have:Nonempty (addSg5 J smEnd T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine detBdGt e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .exHt _
    | exact CompH.diteTrueFalseGt (fun _ => .exHt _) fun _ => .const _
end
end APF.DCB.CompVal
end

/- P.M77574 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 按两类分支定义sm16 -/
abbrev sm16 (J smEnd:Type) (x w:ℕ) := J × ((Bool ⊕ smEnd) ⊕ addSg x w) ⊕ Bool × J × addSg x w
/-- 要求存在A₁满足有界条件 -/
def CardMat (D i:ℕ) (p:AMAlgD) (x w s C:ℕ):Prop := ∀ (J smEnd:Type) [Fintype J] [Fintype smEnd] (N k τ:ℕ),
  card J ≤ N → N ≤ 2^k → card smEnd ≤ τ → 2*k ≤ τ → C*(τ+1) ≤ w →
  ∃ (A₁ A₂ J' dualNum mat2:Type) (_:Fintype A₁) (_:Fintype A₂) (_:Fintype J') (_:Fintype dualNum) (_:Fintype mat2)
    (F₁:(sm16 J smEnd x w → F) → (A₁ → F) → sm3) (IsOpenIsConnected:((sm16 J smEnd x w ⊕ A₁) ⊕ A₂ → F) → sm3)
    (r:((sm16 J smEnd x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ+C)) ⊕ Fin w) → F)
    (f₁:Bool → dualNum → A₁) (f₂:Bool → dualNum → A₂) (nm:((sm16 J smEnd x w ⊕ A₁) ⊕ A₂ → F) → mat2 → F),
    card A₁+card A₂ ≤ C*N*w ∧ card J' ≤ 100*(x+2)^2*N ∧ card dualNum ≤ C*N ∧ card mat2 ≤ C*N*(τ+1) ∧
    sm14 (C*N*(s+w)) IsOpenIsConnected ∧ (∀ z, CoeffSupp i (i+2) (IsOpenIsConnected z) ∧ idealEqLog D (IsOpenIsConnected z) ≤ 2^(C*N*(s+w))) ∧
    (∀ j, CompH (r · j)) ∧
    FilterExp2 D i p N (C*N*w) (fun z:sm16 J smEnd x w → F => PrA (fun j => z (.inl j)) *
      adjTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    FilterExp2 D (i+1) p (C*N) (C*N*(s+w)) (fun z:(sm16 J smEnd x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => IsOpenIsConnected (Sum.elim (Sum.elim z.1 z.2) a)*PrA (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b:Bool → ℝ, (∀ h, CutWt (Sum.elim (fun _ => false) fun q:Bool × J × addSg x w => q.1 == h) (b h)
        fun z:sm16 J smEnd x w → F => ∑ a₁, ∑ a₂, adjTop (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (IsOpenIsConnected (Sum.elim (Sum.elim z a₁) a₂)*PrA (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → IsOpenIsConnected z*PrA (r z) ≠ 0 → b false+b true ≤ 2*(card J*(x*w))+9*N*w -
        wt (fun j => r z (j, .inl (.inl true)))*w/4+2*(x+2)*w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j))))+wt fun j => z (.inr (f₂ c j)):ℕ)
open CompVal in
omit [Val] in
/-- 选取C满足CardMat -/
theorem exVal (x C₁:ℕ): ∃ C, ∀ (_V:Val) (D i:ℕ) (p:AMAlgD) (w s:ℕ), AddSm3 D i p x w s →
    (∀ x' ≤ x+1, FlipCl D (i+1) p (x+1) x' w s (2*(x+2)) C₁) → CardMat D i p x w s C := by
  refine ⟨2000*(x+2)^2*(C₁+1),
    fun V D i p w s ⟨A, r1, r2, addBound, zMod_4, hbdaryEq, hideal⟩ tr J smEnd _ _ N k τ hJA hN hT hk hw => ?_⟩
  have q := addLePow25 (x := x)
  have c1:3*x+8+C₁ ≤ 2000*(x+2)^2*(C₁+1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2:100*(x+2)^2 ≤ 2000*(x+2)^2*(C₁+1) := by nlinarith [Nat.zero_le ((x+2)^2*C₁)]
  have n1 := cardLePow (C₁ := C₁) (s := s) (x := x) (w := w) hJA
  have n2A := filterLeDist2 (C₁ := C₁) (s := s) (x := x) (w := w) hJA
  generalize 2000*(x+2)^2*(C₁+1) = C at *
  have w1A:C+τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose IsOpenIsConnected t1 t2 t3A using fun c:Fin (x+2) => tr c (Nat.le_of_lt_succ c.2) J smEnd N k τ hJA hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨etaleLam⟩ := Function.Embedding.nonempty_of_card_le (α := smEnd) (β := Fin (τ+C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := midMat x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (dEqAdd x) ⊕ mid6 x) ⊕ Fin (τ+C₁))
    (β := Fin (τ+C)) (by simp; omega)
  have algMap3:RangeWt IsOpenIsConnected (N*w/(2*(x+2))) := fun κ c v α => ((t3A κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [mvP4]; push_cast; ring))
  refine ⟨smMat10 J x w, smMat4 J (Fin (τ+C₁)) x w, ideal4 J x, dualNum J x, mat2 J smEnd x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcoordInl A, pAux A IsOpenIsConnected, rangeInc etaleLam em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (matSg2 q), (cardLePow25 hJA (by omega) (by omega)).trans (by gcongr), cardLePow26 hJA,
    (cardLeAdd7 hJA).trans (Nat.mul_le_mul_right _ (by omega)), (cardLePow23 hJA hT).trans (by gcongr),
    sm27 (smCard9 r1 t1) (n1 (by omega)), fun z => (addLeCard9 r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two n2A.1), rangeIncGt etaleLam em e, (inlGt3 addBound zMod_4 hbdaryEq).mono hJA (Nat.zero_le _),
    (elimGt18 IsOpenIsConnected etaleLam em e zMod_4 r2 fun κ c v => (t3A κ c v).1).mono ?_ n2A.2, rangeEqInl etaleLam em e, fun ν =>
    ⟨_, elimGt20 IsOpenIsConnected etaleLam em e addBound zMod_4 hideal algMap3 (fun κ c v => (t3A κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [cardEqAdd4, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := cardBd101 etaleLam em e zMod_4 (fun κ c v => (t3A κ c v).2.1) hJA h
    rw [Fintype.sum_bool, add_comm] at this
    exact this
end
end APF.DCB
end

/- P.M33568 -/
section
namespace APF.DCB.MatIsSymmCases
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 将权重展开为求和 -/
lemma smMem15 {A B:Type} [Fintype A] [Fintype B] (a:A × B → F):wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]
/-- 由单调性得Box frameA h i q f -/
lemma boxLePow [Val] {T:ℕ} {ι:Type} [Fintype ι] {frameA:Frame} {h i:ℕ} {p q:AddBoxD} {f:(zMod T → ι → F) → sm3}
    (H:Box frameA h i p f) (e:p.epA = q.epA) (h1:p.cm ≤ q.cm) (h2:p.s ≤ q.s) (h3:p.α ≤ q.α) (h4:p.S ≤ q.S) :
    Box frameA h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2^T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩
/-- 以乘2的积约束和式 -/
lemma sumLeCard25 {ValVal:Type} [Fintype ValVal] {b:ValVal → ℝ} {act fl:ValVal → ℕ} {S:ℝ} {N w x σ PrimrecPredEncCondition Δ ν:ℕ}
    (hb: ∀ t, b t ≤ 2*S+9*N*w-act t*w/4+2*(x+2)*w*fl t) (hact:64*PrimrecPredEncCondition ≤ ∑ t, act t)
    (hfl: ∑ t, fl t ≤ 4*σ) (hσ:8*(x+2)*σ ≤ PrimrecPredEncCondition) (hCardBd14:card ValVal*N ≤ PrimrecPredEncCondition) (hΔ:Δ ≤ PrimrecPredEncCondition*w)
    (hν:ν ≤ PrimrecPredEncCondition*w): ∑ t, b t ≤ 2*(card ValVal*S-Δ-ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1:2*(x+2)*(∑ t, fl t)*w ≤ PrimrecPredEncCondition*w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w hCardBd14
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith
variable {T:ℕ} {Q X A₁ A₂ Y:Type}
/-- 按左右分支定义smMem2 -/
def smMem2 (z:X → F) (a:A₁ ⊕ A₂ → F):(X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
/-- 按左右分支定义elimInl13 -/
def elimInl13 (e:Q → X → Y) (q:Q):(X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
/-- 逐点，把Sum.elim化为smMem2 -/
lemma elimEqSmMem (e:Q → X → Y) (q:Q) (y:Y → F) (u:Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (elimInl13 e q v)) = smMem2 (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl
/-- 按定义，将F展开为求和 -/
lemma sum365 {A:Type} [Fintype Q] [Fintype A] (f:(zMod T × Q → A → F) → sm3) :
    ∑ u:zMod T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl
/-- 用σ控制求和 -/
def Bd {ValVal A dualNum:Type} [Fintype ValVal] [Fintype dualNum] (fl:Bool × Bool → dualNum → A) (σ:ℕ) (y:ValVal → A → F):Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ
/-- 验证积满足ArgH -/
lemma inrGt13 [Val] [Fintype Q] {dualNum:Type} [Fintype dualNum] {s:ℕ} {IsOpenIsConnected:((X ⊕ A₁) ⊕ A₂ → F) → sm3} (h:sm14 s IsOpenIsConnected)
    (e:Q → X → Y) (fl:Bool × Bool → dualNum → A₁ ⊕ A₂) (σ:ℕ) (hT:card (Q × dualNum) ≤ 2^T) :
    ArgH (4*(10^5*(card (Q × dualNum)+(T+1)^2))+card Q*s) 0
      fun x:zMod T → Y ⊕ Q × (A₁ ⊕ A₂) → F => adjTop (Bd fl σ fun (t:zMod T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t:zMod T × Q, IsOpenIsConnected fun v => x t.1 (elimInl13 e t.2 v) := by
  refine ((StarCastGtH.inlMemInr fun c:Bool × Bool => StarCastGtH.srMap (sumGt7 (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p:Q × dualNum) => x (.inr (p.1, fl c p.2))) (fun _ => .exHt _) σ hT)).mul
    (StarCastGtH.detLog (smGtProd fun q => smGt5 h (elimInl13 e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prodId, Bd, smMem15, Fintype.sum_prod_type, Fintype.prod_prod_type]
/-- 将积展开为连乘 -/
lemma mulEqInl [Fintype Q] {J smEnd Kv S:Type} (z:zMod T → Q × J × ((Bool ⊕ smEnd) ⊕ Kv) → F) (a b:zMod T → Q × S → F) :
    sm87 z*adjTop (a = b) = ∏ t, PrA (fun j => isAlgMidFld3 (algIndepAlg z a b) t (.inl j)) *
      adjTop (∀ j, isAlgMidFld3 (algIndepAlg z a b) t (.inr (false, j)) = isAlgMidFld3 (algIndepAlg z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prodId, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (propextExactsEq ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)
/-- 由单调性传递Box条件 -/
theorem exCardVal [Val] {frameA:Frame} {h i x w s C E N k τ W σ m:ℕ} {p:AMAlgD} {p':AddBoxD}
    (HI:CardMat frameA.D i p x w s C) (hF:frameA.Flat i (i+3) h) (Q J smEnd:Type) [Fintype Q] [Fintype J] [Fintype smEnd]
    (hQ:card Q ≤ W) (hJA:card J ≤ N) (hN:N ≤ 2^k) (hK:card smEnd ≤ τ) (hk:2*k ≤ τ) (hC:C ≤ E)
    (hE:1 ≤ E) (hw:E*(τ+1) ≤ w) (hT:W*(E*N) ≤ 2^T) (hp:p.SignVec h (2^T*W*(E*N)) σ)
    (hσ:8*(x+2)*σ ≤ 2^T*W*N) (hΔ:frameA.Δ ≤ 2^T*W*N*w)
    (hm:W*(E*N*w+E*N*(s+w)+E*N*(p.m+2)) ≤ m)
    (inr2: ∀ (J':Type) [Fintype J'], card J' ≤ 100*(x+2)^2*N →
      ∃ ValH:(zMod T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64*N*W*2^T → ValH S) ∧
        Box frameA h (i+3) p' fun y:zMod T → Q × J' × ((Bool ⊕ Fin (τ+C)) ⊕ Fin w) → F =>
          adjTop (ValH fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true)))*sm87 y) :
    Box frameA h i (⟨3, m+W*(E*N*w), 4*(10^5*(W*(E*N)+(T+1)^2))+W*(E*N*(s+w)) +
      W*(E*N*w), 0, W*(N*(x*w))⟩+p') (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := addSg x w)) := by
  obtain ⟨A₁, A₂, J', dualNum, mat2, _, _, _, _, _, F₁, IsOpenIsConnected, r, f₁, f₂, nm, isAdicIdeal2, sr20, cF, cN, hL, hOneLeLog_2, hr, E₁, E₂, hnm, hCutEqMin⟩ :=
    HI J smEnd N k τ hJA hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨ValH, hG, hB⟩ := inr2 J' sr20
  choose b hb box32 using hCutEqMin
  have hCNImpl:C*N ≤ E*N := Nat.mul_le_mul_right _ hC
  have hImageEqCardImageOfInjective:card (A₁ ⊕ A₂) ≤ E*N*w := by simpa using isAdicIdeal2.trans (Nat.mul_le_mul_right _ hCNImpl)
  have cs:C*N*(s+w) ≤ E*N*(s+w) := Nat.mul_le_mul_right _ hCNImpl
  have hCard107:card (zMod T × Q) ≤ 2^T*W := by simpa using hQ
  have hCardEqMulLeMul_7:card (Q × dualNum) ≤ W*(E*N) := by simpa using Nat.mul_le_mul hQ (cF.trans hCNImpl)
  have real41: ∀ z, CoeffSupp 0 (i+2) (IsOpenIsConnected z*PrA (r z)) ∧ idealEqLog frameA.D (IsOpenIsConnected z*PrA (r z)) ≤ 2^(E*N*(s+w)) := fun z =>
    ⟨((hOneLeLog_2 z).1.mono (by omega) le_rfl).mul (SignExacts.adjTop _).epA, mulLeCard.trans ((mul_le_of_le_one_right
      (valNN _ _) (oneBd3 _)).trans ((hOneLeLog_2 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl:Bool × Bool → dualNum → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine boxLePow (Box.primesLeX (m := m) (e := 3) _ (fun y p => r (fun v => y (elimInl13 supId p.1 v)) p.2) (fun p => (hr p.2).suppAlg _)
    (inrGt13 hL supId fl σ (hCardEqMulLeMul_7.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine mulLeCard.trans ((mul_le_of_le_one_left (valNN _ _) (oneBd3 _)).trans ?_)
    refine (prodBd _ _).trans ((prod_le_prod₀ (fun _ _ => valNN _ _) fun _ _ => (hOneLeLog_2 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs hCard107).trans ?_)
    rw [mul_comm (2^T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun _ _ => (hOneLeLog_2 _).1.mono (by omega) (by omega))
  · have hc':c+card (zMod T × Q)*(E*N*w+E*N*(s+w)+E*N*(p.m+2))+frameA.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hCard107).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := frame57 (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono hCNImpl cs) (hF.midFldGt le_rfl (by omega) (by omega)) (m' := E*N*w)
      (by rw [card53, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) hImageEqCardImageOfInjective)) hc'
      (leLeLeft hp (Nat.mul_le_mul_right _ hCard107)) fun z => isAlgMidFld3 (algIndepAlg z.1 z.2.1 z.2.2)
    have R₂ := frameGtSum (T := T) (Q := Q) (c := c) (i := i+2) (hF.midFldGt (by omega) (by omega) le_rfl)
      (fun z a => IsOpenIsConnected (smMem2 z a)*PrA (r (smMem2 z a))) (fun z a => nm (smMem2 z a)) b (fun _ _ => real41 _)
      (m' := E*N*w) (by rw [card53, ZMod.card]; exact Nat.pow_le_pow_right two_pos hImageEqCardImageOfInjective)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sumEqElim _) (fun _ y => Bd fl σ y)
      (fun z y => ValH fun t => r (smMem2 (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y valLePow valSr2 nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => mulEqInl ..)
        fun z a a' => ?_
      · rw [elimGt4]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (propextExactsEq ?_) rfl
        rw [Bd, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum365]
        refine sum_congr rfl fun u _ => ?_
        simp only [sm87, elimEqSmMem, prod_mul_distrib, ← mul11, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (sumLeCard25 (Δ := frameA.Δ) (ν := card (zMod T × Q)*card mat2) (fun t => box32 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ hCard107) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) valSr2)
        rw [smMem15, show 64*N*W*2^T = 64*(2^T*W*N) by ring] at this
        simpa only [smMem15, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => valLePow c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul hCard107 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card53, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ hImageEqCardImageOfInjective) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ hImageEqCardImageOfInjective)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x*w) hJA)) _
end
end APF.DCB.MatIsSymmCases
end

/- P.M77479 -/
section
namespace APF.DCB.MatIsSymmCases
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 改写证整数运算得a≤2*b*(a/b) -/
lemma aLeMul4 {a b:ℕ} (hb:0 < b) (h:b ≤ a):a ≤ 2*b*(a/b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega
/-- 由SignVec推得oneLeLeTrans -/
lemma oneLeLeTrans {K x C C₀ C₀' β w h PrimrecPredEncCondition:ℕ} (hC:8*(x+2) ≤ C) (hw:1 ≤ w) (hN:C ≤ PrimrecPredEncCondition)
    (h1:256*C*h ≤ C₀*(PrimrecPredEncCondition*w)) (h2:512*C^2 ≤ C₀) (h3:256*C^2*(x+2)*(C₀+β) ≤ C₀') :
    (valA7 K (x+1) C₀ C₀' β w).SignVec h (C*PrimrecPredEncCondition) (PrimrecPredEncCondition/(8*(x+2))) := by
  have c1:1 ≤ C^2 := Nat.one_le_pow _ _ (by omega)
  have c2:32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := aLeMul4 (by omega) (hC.trans hN)
  have he := aLeMul4 (a := C₀*w) (b := 32) (by omega) (by nlinarith)
  have hζ := aLeMul4 (a := C₀'*w) (b := 32) (by omega) (by nlinarith)
  simp only [AMAlgD.SignVec, valA7]
  generalize PrimrecPredEncCondition/(8*(x+2)) = σ, C₀*w/32 = e, C₀'*w/32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048*(x+2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C*PrimrecPredEncCondition) hC
    have a4A := Nat.mul_le_mul (Nat.mul_le_mul_right PrimrecPredEncCondition h2) hw
    linarith
  · have a1:C^2*((C₀+β)*(PrimrecPredEncCondition*w)) ≤ 4*(ζ*σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256*(x+2) by omega)
      have b1A := Nat.mul_le_mul hζ hσ
      have b2A := Nat.mul_le_mul_right (w*PrimrecPredEncCondition) h3
      linarith
    have a2:4*h ≤ (C₀+β)*(PrimrecPredEncCondition*w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀+β)*(PrimrecPredEncCondition*w)) (show 1+4*(x+1)*C ≤ C^2 by nlinarith)
    linarith
/-- 推出AddSm3 D i p x w s' -/
lemma smLeRight [Val] {D i x w s s':ℕ} {p:AMAlgD} (h:AddSm3 D i p x w s) (e:s ≤ s'):AddSm3 D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => sm27 (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩
/-- 用exHt推出Box -/
lemma boxFrame3 [Val] {T:ℕ} {Q J smEnd Kv tuple2:Type} [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv] [Fintype tuple2]
    {frameA:Frame} {h i:ℕ} {p:AddBoxD} (hvAux:card Kv ≤ card tuple2)
    (H:Box frameA h i p (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := tuple2))) :
    Box frameA h i p (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hvAux
  refine (Box.use (SmCard4.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .exHt _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(CompH.exHt (q, j, .inl (.inl true))).map fun _ => 0, .exHt _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => propextExactsEq (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)
/-- 选取x控制乘100的积 -/
lemma powBd361 (e l:ℕ): ∃ x j:ℕ, 100*(x+2)^2 ≤ 2^j*64 ∧ (64*l^2*(j+1)^5)^e ≤ x := by
  obtain ⟨t₀, H⟩ := powGe (8*(64*l^2+1)) (5*e)
  have h := H (t₀+1) (by omega)
  generalize ht:t₀+1 = t at h
  refine ⟨2^t, 2*t+5, ?_, le_trans ?_ h⟩
  · have:1 ≤ 2^t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64*l^2 = B
    calc B*(2*t+5+1)^5 ≤ (B+1)^5*(8*t)^5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _
/-- 整数运算得(T+1)^2≤2*(W*u) -/
lemma idealLeBd {T C W u:ℕ} (hC:1 ≤ C) (hW:2^(T/2+C) ≤ W) (h0:1 ≤ T) (hT:T ≤ u) :
    (T+1)^2 ≤ 2*(W*u) := by
  have h1:T/2 < 2^(T/2) := Nat.lt_two_pow_self
  have h2:2^(T/2+1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T+1)^2 = (T+1)*(T+1) := sq _
    _ ≤ W*(2*u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
/-- 线性组合证U同时作上界 -/
lemma boxFrame2 {E R B C W N w s t U:ℕ} (hC:400000*(E+2)+E*(2*R+6)+5*B ≤ C) (hw:1 ≤ w) (hs:w ≤ s)
    (ht:t ≤ 2*(W*(N*w))) (hU:C*(W*N*s) = U) :
    W*(E*N*w+E*N*(R*(s+1)+w)+E*N*(s+2))+W*(E*N*w)+B*(W*N)*(2*w) ≤ U ∧
    4*(10^5*(W*(E*N)+t))+W*(E*N*(R*(s+1)+w))+W*(E*N*w) +
      (B*(W*N)*(3*w)+B*(W*N)*(2*w)) ≤ U := by
  have u1:W*N*w ≤ W*N*s := Nat.mul_le_mul_left _ hs
  have primrecGtUnpair:W*N ≤ W*N*s := Nat.le_mul_of_pos_right _ (by omega)
  have wittVec := (Nat.mul_le_mul_right (W*N*s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have hNLeT_2 := Nat.mul_le_mul_left E primrecGtUnpair
  have hSuppEqLeNsmul := Nat.mul_le_mul_left B u1
  have hAddEqProd := Nat.mul_le_mul_left (E*R) primrecGtUnpair
  constructor <;> linarith [(W*N*s).zero_le, (E*(W*N*s)).zero_le, (B*(W*N*s)).zero_le]
end
end APF.DCB.MatIsSymmCases
end
