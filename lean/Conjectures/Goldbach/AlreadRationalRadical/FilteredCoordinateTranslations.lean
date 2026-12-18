import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients
import Conjectures.Goldbach.AlreadRationalRadical.LabelledMatrixHulls

/-! 研究有限支撑坐标的平移如何作用于滤过截面，并检验取幂后的稳定性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M12741 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {κ:ℝ} {ζ:sr5 p m → M.F} {A A' N N':sr5 p m}
namespace SFSrModules
variable (h:SFSrModules m κ ζ)
include h
/-- 改写得L2F.IsOpp (ζ A) (ζ A') -/
theorem topA (hA:ModulesH A) (hA':ModulesH A') (c:IsCompl A A'):L2F.IsOpp (ζ A) (ζ A'):= by
  rw [L2F.IsOpp,h.mod A A' hA hA',c.sup_eq_top,c.inf_eq_bot,h.top,h.bot,boxEqTop]
/-- 构造L2F.stepCan所需见证 -/
theorem comapBdL (hA:A.FG) (hA':AtTopH4 A') (c:IsCompl A A') (hN:ModulesH N) (e:N = N ⊓ A ⊔ N ⊓ A') :
    L2F.stepCan (ζ A) (ζ A') (ζ N):= by
  refine ((h.topA (.inl hA) (.inr hA') c).sEqStep _).2 ?_
  obtain ⟨e₁,e₂⟩:= bot23 c e
  rcases hN with hN | hN
  · rw [h.hMatEqBot N A hN hA,h.matEqMul10 N A' hN hA',e₁,add_neg_cancel]
  · rw [matE,h.matEqMul10 A N hA hN,h.matEqTop N A' hN hA',e₂,neg_add_cancel]
/-- 用elim推出L2F.stepCan -/
theorem comapHA (hA:A.FG) (hA':AtTopH4 A') (c:IsCompl A A') (hN:ModulesH N) (e:N ≤ A ∨ N ≤ A') :
    L2F.stepCan (ζ A) (ζ A') (ζ N):= by
  refine h.comapBdL hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)
/-- 分情形验证L2F.stepCan -/
theorem comapHA2 (hA:A.FG) (hA':AtTopH4 A') (c:IsCompl A A') (hN:ModulesH N) (e:A ≤ N ∨ A' ≤ N) :
    L2F.stepCan (ζ A) (ζ A') (ζ N):= by
  refine h.comapBdL hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e,inf_comm, ← sup_inf_assoc_of_le _ e,c.sup_eq_top,top_inf_eq]
  · rw [inf_eq_right.2 e,sup_comm,inf_comm, ← sup_inf_assoc_of_le _ e,c.symm.sup_eq_top,top_inf_eq]
/-- 将box值化为ζ (N⊔N') -/
theorem modHNEq (hN:ModulesH N) (hN':ModulesH N') (e:Disjoint N N'):(APF.RMA.box (ζ N) (ζ N')) = ζ (N ⊔ N'):= by
  rw [h.mod N N' hN hN',e.eq_bot,h.bot,boxEqTop]
/-- 将box值化为ζ (N⊓N') -/
theorem modHNEq_2 (hN:ModulesH N) (hN':ModulesH N') (e:Codisjoint N N'):(APF.RMA.box (ζ N) (ζ N')) = ζ (N ⊓ N'):= by
  rw [h.mod N N' hN hN',e.eq_top,h.top,boxMidEqL,boxEqTop]
/-- 推出radius (ζ N)^2=κ*logbSg N⊥ -/
theorem powEqBot (hN:N.FG):radius (ζ N)^2 = κ*logbSg N ⊥ := by
  rw [← matEqPow,h.hMatEqBot N N hN hN,inf_idem]
/-- 构造L2F.TopConst所需见证 -/
theorem spanGt3 (g:stabPow p m):L2F.TopConst (fun l => ζ (.span _ {ResGeo.column g l})) fun l => ζ (hyp g l) where
  topA l:= h.topA (.inl (Submodule.fg_span_singleton _)) (.inr (filterNeTop g l)) (isComplSpan g l)
  comapBdL l l':= by
    have k:= fun {N} => h.comapHA (N:= N) (Submodule.fg_span_singleton _) (filterNeTop g l) (isComplSpan g l)
    have k':= fun {N} => h.comapHA2 (N:= N) (Submodule.fg_span_singleton _) (filterNeTop g l) (isComplSpan g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl),k (.inr (filterNeTop g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l',ne.symm,rfl⟩))),
        k' (.inr (filterNeTop g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l,ne,rfl⟩)))⟩
end SFSrModules
namespace SFFlatModules
variable (h:SFFlatModules m κ ζ)
include h
/-- 按定义得SubEqCases (ζ N) -/
theorem normalGen (hN:ModulesH N):SubEqCases (ζ N) :=
  let ⟨g,hg⟩:= hN.fEqCoeff
  h.normal g _ (.gen ⟨N,hg,rfl⟩)
/-- 适配基中rankMes为零 -/
theorem subA2 (hN:ModulesH N) (h0:ζ N ≠ 0) (a:ℝ):(ζ N).rankMes {a} = 0:= (h.normalGen hN).subA2 h0 a
end SFFlatModules
end APF.PPM
end
end

/- P.M86633 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.IncludeEquiv
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] (g:stabPow p m)
/-- 定义finsuppEqAdd -/
abbrev finsuppEqAdd:sr5 p m:= .span _ {ResGeo.column g 0,ResGeo.column g 1}
omit [Fact (Nat.Prime p)] in
/-- 改写得(finsuppEqAdd g).FG -/
theorem smIsCompl:(finsuppEqAdd g).FG:= by
  rw [finsuppEqAdd,smId29]
  exact smSup g _
omit [Fact (Nat.Prime p)] in
/-- 用congrArg推出IsCompl -/
theorem isComplSpan2:IsCompl (finsuppEqAdd g) (signE g 2):= by
  convert isComplGtAdd g 2 using 1
  rw [finsuppEqAdd,smId29]
  exact congrArg (wittVec3 g) (funext fun l => by fin_cases l <;> rfl)
/-- 计算logbSg在底元处的值 -/
theorem botEqAdd:logbSg (finsuppEqAdd g) ⊥ = 2*m+2:= by
  rw [finsuppEqAdd,smId29,botEqSum (Fin.forall_fin_two.2 ⟨le_rfl,le_rfl⟩),Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
/-- 用finsuppEqAdd控制span -/
theorem spanBd18 (s:ZMod (p^(m+1))):(.span _ {ResGeo.column g 0+s • ResGeo.column g 1}:sr5 p m) ≤ finsuppEqAdd g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1,s,by rw [one_smul]⟩)
omit [Fact p.Prime] in
/-- 改写得sr63 g s≤finsuppEqAdd g -/
theorem srBd14 (s):sr63 g s ≤ finsuppEqAdd g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1,s,by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0,p,by rw [zero_smul,zero_add]⟩))
/-- 适配基中有(sr63 g s).FG -/
theorem sr314 (s):(sr63 g s).FG:= leLowIff (smIsCompl g) (srBd14 g s)
/-- 化简得logbSg (sr63 g s)⊥=2*m+1 -/
theorem srEqAdd2 (s):logbSg (sr63 g s) ⊥ = 2*m+1:= by
  obtain ⟨g', -, -, e⟩:= add117 g s
  rw [e,botEqSum (Fin.forall_fin_two.2 ⟨le_rfl,Nat.le_succ m⟩),Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  ring
omit [Fact (Nat.Prime p)] in
/-- 用e₀推出IsCompl -/
theorem isComplSm (s:ZMod (p^(m+1))):IsCompl (.span _ {ResGeo.column g 0+s • ResGeo.column g 1}) (hyp g 0):= by
  obtain ⟨g',e₀,e, -⟩:= add117 g s
  have statement_eq_proof_type:hyp g' 0 = hyp g 0:= congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ statement_eq_proof_type ▸ isComplSpan g' 0
omit [Fact p.Prime] in
/-- 整数运算得signE g 2≤hyp g 0 -/
theorem signIdBd:signE g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl:2 ≤ l) => show l ≠ 0 by omega)
omit [Fact (Nat.Prime p)] in
/-- 化简验证Codisjoint -/
theorem codisjointA:Codisjoint (hyp g 0) (finsuppEqAdd g) :=
  (isComplSpan g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
omit [Fact (Nat.Prime p)] in
/-- 化简证核对交与span相等 -/
theorem spanEqEval:hyp g 0 ⊓ finsuppEqAdd g = .span _ {ResGeo.column g 1}:= by
  have le:(.span _ {ResGeo.column g 1}:sr5 p m) ≤ hyp g 0:= Submodule.span_mono (by rintro _ rfl; exact ⟨1,by simp,rfl⟩)
  rw [finsuppEqAdd,Set.pair_comm,Submodule.span_insert,inf_comm,sup_inf_assoc_of_le _ le,(isComplSpan g 0).inf_eq_bot,
    sup_bot_eq]
variable {M:FMS.{0} (PFC p)} {κ:ℝ} {ζ:sr5 p m → M.F} (h:SFSrModules m κ ζ)
include h
/-- 环化简，把幂化为积 -/
theorem srEqAdd (s):radius (APF.RMA.box (ζ (finsuppEqAdd g)) (ζ (sr63 g s)))^2 = (8*m+5)*κ:= by
  rw [powEqMat,h.powEqBot (smIsCompl g),h.powEqBot (sr314 g s),h.hMatEqBot _ _ (smIsCompl g) (sr314 g s),
    inf_eq_right.2 (srBd14 g s),botEqAdd,srEqAdd2]
  ring
/-- 改写证核对ζ与APF.RMA.box相等 -/
theorem span100:ζ (.span _ {ResGeo.column g 1}) = (APF.RMA.box (ζ (hyp g 0)) (ζ (finsuppEqAdd g))):= by
  rw [h.modHNEq_2 (.inr (filterNeTop g 0)) (.inl (smIsCompl g)) (codisjointA g),spanEqEval]
/-- 验证适配基的L2F.IsOpp -/
theorem sign6:L2F.IsOpp (ζ (finsuppEqAdd g)) (ζ (signE g 2)) :=
  h.topA (.inl (smIsCompl g)) (.inr (filterGeTop g 2)) (isComplSpan2 g)
/-- 验证适配基的L2F.IsOpp -/
theorem spanZMod (s:ZMod (p^(m+1))):L2F.IsOpp (ζ (.span _ {ResGeo.column g 0+s • ResGeo.column g 1})) (ζ (hyp g 0)) :=
  h.topA (.inl (Submodule.fg_span_singleton _)) (.inr (filterNeTop g 0)) (isComplSm g s)
/-- 验证适配基的L2F.stepCan -/
theorem sign5 {N:sr5 p m} (le:N ≤ finsuppEqAdd g):L2F.stepCan (ζ (finsuppEqAdd g)) (ζ (signE g 2)) (ζ N) :=
  h.comapHA (smIsCompl g) (filterGeTop g 2) (isComplSpan2 g) (.inl (leLowIff (smIsCompl g) le)) (.inl le)
/-- 验证适配基的L2F.stepCan -/
theorem sign4:L2F.stepCan (ζ (finsuppEqAdd g)) (ζ (signE g 2)) (ζ (hyp g 0)) :=
  h.comapHA2 (smIsCompl g) (filterGeTop g 2) (isComplSpan2 g) (.inr (filterNeTop g 0)) (.inr (signIdBd g))
/-- 用(8*m+5)*κ控制幂 -/
theorem smLeAdd5 :
    radius (sm34 p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))))^2 ≤
      (8*m+5)*κ:= by
  have topA:= spanZMod g h 0
  have comapBdL:= sign5 g h (spanBd18 g 0)
  rw [zero_smul,add_zero] at topA comapBdL
  rw [span100 g h, ← srEqAdd g h 1]
  exact pow_le_pow_left₀ (valNN _)
    (cardNeLe (sign6 g h) comapBdL (sign5 g h (srBd14 g 1)) (sign4 g h) topA) 2
/-- 用(8*m+5)*κ控制幂 -/
theorem smLeAdd4 :
    radius (sm34 p (oneMod3 p) (oneMod8 (ζ (sr63 g 0)) (ζ (.span _ {ResGeo.column g 0+ResGeo.column g 1})) (ζ (.span _ {ResGeo.column g 1}))))^2 ≤
      (8*m+5)*κ:= by
  have topA:= spanZMod g h 1
  have comapBdL:= sign5 g h (spanBd18 g 1)
  rw [one_smul] at topA comapBdL
  rw [span100 g h, ← srEqAdd g h 0]
  exact pow_le_pow_left₀ (valNN _)
    (cardNeLe2 (sign6 g h) (sign5 g h (srBd14 g 0)) comapBdL (sign4 g h) topA) 2
end APF.PPM.IncludeEquiv
end
end

/- P.M61607 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo FMS
variable {p m:ℕ} [Fact p.Prime] {Ω M:FMS.{0} (PFC p)} (φ:Ω.toSMS.Hom M.toSMS)
  (h: ∀ A:Ω.Sub Unit,rank (M:= M) (φ.app Unit A) = rank A)
/-- 推出radius (mapF φ h x)=radius x -/
theorem distEqEq (x:Ω.F):radius (mapF φ h x) = radius x:= by
  rw [radius, ← FMS.coneEqZero φ h,(isoCone φ h).dist_eq,radius]
/-- 用SubEqCases x刻画SubEqCases -/
theorem coneIff2 {x:Ω.F}:SubEqCases (mapF φ h x) ↔ SubEqCases x:= by
  rw [SubEqCases,SubEqCases,FMS.cone3,distEqEq]
/-- 归纳得Cone vEqAdd (mapF φ h y) -/
theorem Cone.coneAuxL {gen:Set Ω.F} {vEqAdd:Set M.F} (e: ∀ y ∈ gen,mapF φ h y ∈ vEqAdd) {y:Ω.F} (hy:Cone gen y) :
    Cone vEqAdd (mapF φ h y):= by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [FMS.coneEqZero]; exact .zero
  | box _ _ a b => rw [FMS.coneE]; exact .box a b
  | smul c _ a => rw [FMS.cone2]; exact .smul c a
/-- 逐点，把mapF化为oneMod8 -/
theorem cone45 (a b c:Ω.F) :
    (fun v => mapF φ h (oneMod8 a b c v)) = oneMod8 (mapF φ h a) (mapF φ h b) (mapF φ h c):= by
  funext v
  simp only [oneMod8,apply_ite (mapF φ h)]
/-- 改写得sm34 p N z=sm34 p N z' -/
theorem suppInjEq {N:Finset (OnePoint (PFC p))} {z z':OnePoint (PFC p) → Ω.F}
    (e:sm34 p N (fun v => mapF φ h (z v)) = sm34 p N fun v => mapF φ h (z' v)):sm34 p N z = sm34 p N z' :=
  BinFm.monEnd.sMonStepEq _ _ fun s => (isoCone φ h).injective <| by
    rw [smId2,smId2, ← appRange, ← appRange, ← smId2, ← smId2,e]
omit [Fact p.Prime] in
/-- 验证张成空间满足ModulesH -/
theorem smSpan15 {s:Set (VecPow p m)} (hs:s.Finite):ModulesH (Submodule.span _ s:sr5 p m) :=
  .inl (Submodule.fg_span hs)
omit [Fact p.Prime] in
/-- 推出ModulesH (sr63 g s) -/
theorem sr248 (g:stabPow p m) (s:ZMod (p^(m+1))):ModulesH (sr63 g s):= smSpan15 (Set.toFinite _)
variable {κ:ℝ} {isOfOrder8:sr5 p m → Ω.F} {ζ:sr5 p m → M.F} (e: ∀ N,ModulesH N → mapF φ h (isOfOrder8 N) = ζ N)
include e
/-- 改写得SFSrModules m κ isOfOrder8 -/
theorem SFSrModules.pull (mass:Ω.mass = M.mass) (z:SFSrModules m κ ζ):SFSrModules m κ isOfOrder8 where
  mass:= mass.trans z.mass
  pos:= z.pos
  bot:= (isoCone φ h).injective (by rw [e _ (.inl Submodule.fg_bot),z.bot,FMS.coneEqZero])
  top:= (isoCone φ h).injective (by rw [e _ (.inr ofForallUpwards),z.top,FMS.coneEqZero])
  mod N N' a b:= (isoCone φ h).injective <| by
    rw [FMS.coneE,FMS.coneE,e _ a,e _ b,e _ (a.smEqTop b),e _ (a.degLeN b),z.mod N N' a b]
  hMatEqBot N N' a b:= by rw [← FMS.mat20 φ h,e _ (.inl a),e _ (.inl b),z.hMatEqBot N N' a b]
  matEqMul10 N N' a b:= by rw [← FMS.mat20 φ h,e _ (.inl a),e _ (.inr b),z.matEqMul10 N N' a b]
  matEqTop N N' a b:= by rw [← FMS.mat20 φ h,e _ (.inr a),e _ (.inr b),z.matEqTop N N' a b]
/-- 按定义传递Cone条件 -/
theorem cone28 (g:stabPow p m) {y:Ω.F} (hy:Cone (isOfOrder8 '' {N | ArH g N}) y) :
    Cone (ζ '' {N | ArH g N}) (mapF φ h y) :=
  hy.coneAuxL φ h (by rintro _ ⟨N,hN,rfl⟩; exact ⟨N,hN,(e N hN.inlInr11).symm⟩)
/-- 推出SFFlatModules m κ isOfOrder8 -/
theorem SFFlatModules.pull (mass:Ω.mass = M.mass) (z:SFFlatModules m κ ζ):SFFlatModules m κ isOfOrder8 where
  toSFSrModules:= z.toSFSrModules.pull φ h e mass
  flat g :=
    { zero:= .zero
      smul:= fun a _ hx => .smul a hx
      box:= fun _ hx _ hy => .box hx hy
      add:= fun x hx y hy w hw => by
        rw [← FMS.mat20 φ h, ← FMS.mat20 φ h w x, ← FMS.mat20 φ h w y,FMS.coneE]
        exact (z.flat g).add _ (cone28 φ h e g hx) _ (cone28 φ h e g hy) _ (cone28 φ h e g hw) }
  normal g y hy:= (coneIff2 φ h).1 (z.normal g _ (cone28 φ h e g hy))
  base g:= by
    refine suppInjEq φ h ?_
    rw [cone45,cone45,e _ (sr248 g 0),e _ (sr248 g 1),e _ (smSpan15 (Set.finite_singleton _)),
      e _ (smSpan15 (Set.finite_singleton _)),e _ (smSpan15 (Set.finite_singleton _))]
    exact z.base g
  zMod_43 g s:= by
    refine (isoCone φ h).injective ?_
    rw [← appRange,cone45,FMS.coneE,e _ (sr248 g _),e _ (sr248 g _),
      e _ (smSpan15 (Set.finite_singleton _)),e _ (smSpan15 (Set.finite_singleton _)),
      e _ (smSpan15 (Set.toFinite _))]
    exact z.zMod_43 g s
end APF.PPM
end
end

/- P.M06831 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.MesGeLeDual
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime]
/-- 用并定义sr141 -/
abbrev sr141 (p m:ℕ):sr5 p m:= isHomMap (bVec 0) m ⊔ isHomMap (bVec 1) 1
omit [Fact (Nat.Prime p)] in
/-- 适配基中有(sr141 p m).FG -/
theorem sr167:(sr141 p m).FG:= (smSingleton _ _).sup (smSingleton _ _)
omit [Fact p.Prime] in
/-- 用span控制isHomMap a i -/
theorem spanBd20 (a:VecPow p m) (i:ℕ):isHomMap a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))
omit [Fact p.Prime] in
/-- 用hyp 1 b控制isHomMap -/
theorem spanSmLe {a b:ℕ} (h:a ≠ b) (i:ℕ):isHomMap (bVec a:VecPow p m) i ≤ hyp 1 b :=
  (spanBd20 _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (SupportedFrange.sgModIff2.2 (by simp [h])))
omit [Fact (Nat.Prime p)] in
/-- 由单调性证明disjoint6 -/
theorem disjoint6 (i i':ℕ):Disjoint (isHomMap (bVec 0:VecPow p m) i) (isHomMap (bVec 1) i') :=
  (isComplSpan (1:stabPow p m) 0).disjoint.mono (spanBd20 _ i) (spanSmLe one_ne_zero i')
omit [Fact (Nat.Prime p)] in
/-- 由le_antisymm推得zEqSr3 -/
theorem zEqSr3:isHomMap (bVec 0:VecPow p m) (m+1) ⊔ isHomMap (bVec 0+(p^m:ZMod (p^(m+1))) • bVec 1) (m+1) =
    sr141 p m ⊔ isHomMap (bVec 0) (m+1):= by
  rw [sr141,sup_right_comm,sup_eq_right.2 (powDvdModLe _ m.le_succ),addEqSpan,addEqSpan,isHomMap,Nat.add_sub_cancel]
  have self:= fun v:VecPow p m => Submodule.mem_span_singleton_self (R:= ZMod (p^(m+1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))
/-- 由le_antisymm推得zEqSr2 -/
theorem zEqSr2:isHomMap (bVec 0:VecPow p m) (m+1) ⊓ isHomMap (bVec 0+(p^m:ZMod (p^(m+1))) • bVec 1) (m+1) =
    sr141 p m ⊓ isHomMap (bVec 0) (m+1):= by
  rw [sr141,sup_inf_assoc_of_le _ (powDvdModLe _ m.le_succ),(disjoint6 (m+1) 1).symm.eq_bot,sup_bot_eq]
  refine le_antisymm ?_ (le_inf (powDvdModLe _ m.le_succ) ?_)
  · rw [addEqSpan,addEqSpan]
    rintro _ ⟨hw,hw'⟩
    obtain ⟨c,rfl⟩:= Submodule.mem_span_singleton.1 hw'
    have one:(p:ZMod (p^(m+1)))^m*c = 0:= by
      have off:= SupportedFrange.sgModIff2.1 (spanSmLe zero_ne_one (m+1) (addEqSpan (bVec 0:VecPow p m) ▸ hw))
      rw [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e,rfl⟩:= (AddIsComplIff.zModIff2 le_rfl m c).1 (AddIsComplIff.zModIff3.2 one)
    rw [smul_add,smul_smul,mul_comm _ (_^m),one,zero_smul,add_zero,mul_comm,mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [addEqSpan,isHomMap,Nat.add_sub_cancel_left,pow_one,Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add,smul_smul, ← pow_succ',AddIsComplIff.zEqZero le_rfl,zero_smul,add_zero]
variable {M:FMS.{0} (PFC p)} {κ:ℝ} {ζ:sr5 p m → M.F} (h:SFSrModules m κ ζ)
include h
/-- 将box值化为ζ (sr141 p m) -/
theorem sr16:(APF.RMA.box (ζ (isHomMap (bVec 0) m)) (ζ (isHomMap (bVec 1) 1))) = ζ (sr141 p m) :=
  h.modHNEq (.inl (smSingleton _ _)) (.inl (smSingleton _ _)) (disjoint6 _ _)
/-- 改写证整理box中的数乘项 -/
theorem zEqSr:(APF.RMA.box (ζ (isHomMap (bVec 0) (m+1))) (ζ (isHomMap (bVec 0+(p^m:ZMod (p^(m+1))) • bVec 1) (m+1)))) =
    (APF.RMA.box (ζ (sr141 p m)) (ζ (isHomMap (bVec 0) (m+1)))):= by
  rw [h.mod _ _ (.inl (smSingleton _ _)) (.inl (smSingleton _ _)),h.mod _ _ (.inl sr167) (.inl (smSingleton _ _)),zEqSr3,
    zEqSr2]
/-- 用sup_le_sup推出L2F.stepCan -/
theorem sr149 {l:ℕ} (hl:l = 0 ∨ l = 1) :
    L2F.stepCan (ζ (isHomMap (bVec l) (m+1))) (ζ (hyp 1 l)) (ζ (sr141 p m)):= by
  rw [addEqSpan]
  refine h.comapBdL (Submodule.fg_span_singleton _) (filterNeTop 1 l) (isComplSpan 1 l) (.inl sr167)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (spanBd20 _ _)) (le_inf le_sup_right (spanSmLe one_ne_zero _))
  · rw [sup_comm (sr141 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (spanSmLe zero_ne_one _)) (le_inf le_sup_right (spanBd20 _ _))
end APF.PPM.WittGeo.MesGeLeDual
end
end

/- P.M73559 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
  {σ:Type} [Fintype σ] [DecidableEq σ] {j:σ → ℕ} {E:σ × Bool → MSS → ZMod (p^n)}
/-- 逐分支定义smZMod57 -/
def smZMod57 (z:σ → ℤ) (E:σ × Bool → MSS → ZMod (p^n)):σ × Bool → MSS → ZMod (p^n)
  | (β,false) => E (β,false)+(z β:ZMod (p^n)) • E (β,true)
  | (β,true) => E (β,true)
/-- 按条件分段定义smZMod56 -/
def smZMod56 (n:ℕ) (j:σ → ℕ) (s t:σ → ℝ≥0):(σ × Bool) × Fin n → ℝ≥0:= fun q =>
  if (q.2:ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
/-- 通过ζ构造fractionSr -/
def fractionSr (ζ:Ultralimits.BotCases W n) (j:σ → ℕ) (E:σ × Bool → MSS → ZMod (p^n)) (z:σ → ℤ) (s t:σ → ℝ≥0):W.M.F :=
  ζ (smZMod57 z E) (smZMod56 n j s t)
omit [NeZero p] [DecidableEq σ] in
/-- 按定义求fractionSr的值 -/
private theorem smMod27 (z:σ → ℤ) (s t:σ → ℝ≥0):fractionSr ζ j E z s t = ζ (smZMod57 z E) (smZMod56 n j s t):= rfl
/-- CardSubMemH含ex及lt -/
structure CardSubMemH (ζ:Ultralimits.BotCases W n) (κ:ℝ) (j:σ → ℕ) (E:σ × Bool → MSS → ZMod (p^n)) where
  ex:ValMvP ζ κ
  lt: ∀ β,j β < n
  valE2:LocU fun ω α => E α ω
  b:SmModules ζ κ j E
omit [NeZero p] in
/-- 验证适配基的L2F.IsOpp -/
theorem smSF44 {m:ℕ} {Ω:FMS.{0} (PFC p)} (X:SFModules m Ω κ):L2F.IsOpp (X.ζ (isHomMap (bVec 1) (m+1))) (X.ζ (hyp 1 1)) :=
  addEqSpan (p:= p) (bVec 1) ▸ (X.bGt.toSFSrModules.spanGt3 1).topA 1
section Plane
variable {m:ℕ}
omit [Fact (Nat.Prime p)] [NeZero p] in
/-- 验证适配基的ModulesH -/
private theorem spanSr (v:VecPow p m):ModulesH (.span _ {v}:sr5 p m):= .inl (Submodule.fg_span_singleton v)
omit [Fact (Nat.Prime p)] [NeZero p] in
/-- 验证适配基的ModulesH -/
private theorem sr294 (l:ℕ):ModulesH (hyp 1 l:sr5 p m):= .inr (filterNeTop 1 l)
omit [Fact (Nat.Prime p)] [NeZero p] in
/-- bVec l属于hyp 1 l':sr5 p m -/
private theorem smSr2 {l l':ℕ} (ne:l ≠ l'):bVec l ∈ (hyp 1 l':sr5 p m) :=
  Submodule.subset_span ⟨l,ne,rfl⟩
omit [Fact (Nat.Prime p)] [NeZero p] in
/-- 构造IsCompl所需见证 -/
private theorem isComplSpan2 (w:ZMod (p^(m+1))) :
    IsCompl (.span _ {bVec 0+w • bVec 1}:sr5 p m) (hyp 1 0):= by
  obtain ⟨g,zero,off, -⟩:= add117 (1:stabPow p m) w
  have statement_eq_proof_type:hyp g 0 = hyp 1 0:= congrArg (Submodule.span _) (Set.image_congr off)
  have:= isComplSpan g 0
  rwa [zero,statement_eq_proof_type] at this
end Plane
namespace CardSubMemH
variable (d:CardSubMemH ζ κ j E)
/-- 用映射定义prod5 -/
def prod5 (β:σ) (z:ZMod (p^(j β+1))):MatMod W.M:= ((d.b.X β).finsuppEqAdd z).map (d.b.logAbs β)
/-- 用映射定义uEqLex -/
def uEqLex (β:σ):MatMod W.M:= MatMod.map (d.b.logAbs β) ⟨_,_,smSF44 (d.b.X β)⟩
/-- 要求ZClip含comapBdL等字段 -/
structure ZClip (C:MsSpaceCell (srA σ) (W.M.Sub Unit)):Prop where
  hCellEqProd: ∀ β a,C.cell {ω | a ≤ (ω β).1} = (d.prod5 β 0).up.step a
  hCellEqProd2: ∀ β a,C.cell {ω | a ≤ -(ω β).1} = (d.prod5 β 0).degEv.step a
  hCellEqStep: ∀ β a,C.cell {ω | a ≤ (ω β).2} = (d.uEqLex β).up.step a
  hCellEqStep_2: ∀ β a,C.cell {ω | a ≤ -(ω β).2} = (d.uEqLex β).degEv.step a
  comapBdL: ∀ S,(∀ β,(d.prod5 β 0).MsSetCell S ∧ (d.uEqLex β).MsSetCell S) → C.MsSetCell S
/-- 由isHomA构造Z -/
private abbrev Z (β:σ) (N:sr5 p (j β)):W.M.F:= isHomA (d.b.logAbs β) ((d.b.X β).ζ N)
/-- 把up化为d.Z -/
private theorem prodIdentityEqSpanP2211 (β:σ) (w:ZMod (p^(j β+1))) :
    (d.prod5 β w).up = d.Z β (.span _ {bVec 0+w • bVec 1}):= by
  rw [← addEqSpan]
  exact congrArg (isHomA (d.b.logAbs β)) ((d.b.X β).algEqRk w)
/-- 把up化为d.Z -/
private theorem prodIdentityEqSpan_2P2211 (β:σ):(d.prod5 β 0).up = d.Z β (.span _ {bVec 0}):= by
  rw [prodIdentityEqSpanP2211,zero_smul,add_zero]
/-- 按定义，把degEv化为d.Z -/
private theorem prod3 (β:σ) (w:ZMod (p^(j β+1))):(d.prod5 β w).degEv = d.Z β (hyp 1 0):= rfl
/-- 按定义，把up化为d.Z -/
private theorem span116 (β:σ):(d.uEqLex β).up = d.Z β (.span _ {bVec 1}):= by
  rw [← addEqSpan]
  rfl
/-- 按定义，把degEv化为d.Z -/
private theorem zetaEq (β:σ):(d.uEqLex β).degEv = d.Z β (hyp 1 1):= rfl
/-- 改写传递L2F.stepCan条件 -/
private theorem coneMatE {β:σ} {A A' N:sr5 p (j β)} (o:L2F.IsOpp ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h:L2F.stepCan ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    L2F.stepCan (d.Z β A) (d.Z β A') (d.Z β N):= by
  refine ((FMS.cone5 _ _ o).sEqStep _).2 ?_
  rw [FMS.mat43,FMS.mat43]
  exact (o.sEqStep _).1 h
/-- 改写验证L2F.stepCan -/
private theorem suppHA {β β':σ} (ne:β ≠ β') {A A':sr5 p (j β)} {N:sr5 p (j β')} (hA:ModulesH A)
    (hA':ModulesH A') (hN:ModulesH N) (o:L2F.IsOpp (d.Z β A) (d.Z β A')) :
    L2F.stepCan (d.Z β A) (d.Z β A') (d.Z β' N):= by
  refine (o.sEqStep _).2 ?_
  rw [d.b.suppE β' β N A ne.symm hN hA,d.b.suppE β' β N A' ne.symm hN hA',add_zero]
/-- 由suppHA推得prod62 -/
private theorem prod62 {β β':σ} (ne:β ≠ β') (w:ZMod (p^(j β+1))) {N:sr5 p (j β')} (hN:ModulesH N) :
    (d.prod5 β w).DifferentiableIcc (d.Z β' N):= by
  have o:= (d.prod5 β w).topA
  rw [MatMod.DifferentiableIcc,prodIdentityEqSpanP2211,prod3] at *
  exact d.suppHA ne (spanSr _) (sr294 0) hN o
/-- 由coneMatE推得prod63 -/
private theorem prod63 (β:σ) (w:ZMod (p^(j β+1))) {N:sr5 p (j β)} (hN:ModulesH N)
    (e:N ≤ hyp 1 0 ∨ bVec 0+w • bVec 1 ∈ N):(d.prod5 β w).DifferentiableIcc (d.Z β N):= by
  have bGt:= (d.b.X β).bGt.toSFSrModules
  have fg:= Submodule.fg_span_singleton (R:= ZMod (p^(j β+1))) (bVec 0+w • bVec 1:VecPow p (j β))
  rw [MatMod.DifferentiableIcc,prodIdentityEqSpanP2211,prod3]
  refine d.coneMatE (bGt.topA (.inl fg) (sr294 0) (isComplSpan2 w)) ?_
  rcases e with e | e
  · exact bGt.comapHA fg (filterNeTop 1 0) (isComplSpan2 w) hN (.inr e)
  · exact bGt.comapHA2 fg (filterNeTop 1 0) (isComplSpan2 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
/-- 构造L2F.TopConst所需见证 -/
private theorem spec2:L2F.TopConst (fun α:σ × Bool => d.Z α.1 (.span _ {bVec α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat):= by
  have frame:= fun β => (d.b.X β).bGt.toSFSrModules.spanGt3 1
  have topA:= fun α:σ × Bool => FMS.cone5 _ (d.b.logAbs α.1 Unit) ((frame α.1).topA α.2.toNat)
  refine ⟨topA,fun ⟨β,b⟩ ⟨β',b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).comapBdL b.toNat b'.toNat).imp (d.coneMatE ((frame β).topA _)) (d.coneMatE ((frame β).topA _))
  · exact ⟨d.suppHA ne (spanSr _) (sr294 _) (spanSr _) (topA (β,b)),
      d.suppHA ne (spanSr _) (sr294 _) (sr294 _) (topA (β,b))⟩
/-- 分情形得∃C,d.ZClip C -/
theorem cellIff: ∃ C,d.ZClip C:= by
  obtain ⟨C,coord,comapBdL⟩:= d.spec2.cellIff
  let π:(σ × Bool → ℝ) → srA σ:= fun x β => (x (β,false),x (β,true))
  have measGt:Measurable π:= by fun_prop
  refine ⟨C.comapSm π measGt,fun β a => ?_,fun β a => (coord (β,false) a).2,fun β a => ?_,
    fun β a => (coord (β,true) a).2,fun S hS E hE => comapBdL S (fun ⟨β,b⟩ => ?_) _ (measGt hE)⟩
  · exact d.prodIdentityEqSpan_2P2211 β ▸ (coord (β,false) a).1
  · exact d.span116 β ▸ (coord (β,true) a).1
  · have comapBd:= hS β
    rw [MatMod.MsSetCell,MatMod.MsSetCell,prodIdentityEqSpan_2P2211,span116] at comapBd
    cases b
    exacts [comapBd.1,comapBd.2]
/-- 取C为d.cellIff.choose -/
def C:MsSpaceCell (srA σ) (W.M.Sub Unit):= d.cellIff.choose
/-- 适配基中有d.ZClip d.C -/
theorem cellIff2:d.ZClip d.C:= d.cellIff.choose_spec
include d in
/-- 构造LocU所需见证 -/
theorem smModGt8 (z:σ → ℤ):LocU fun ω α => smZMod57 z E α ω:= by
  let mvPDvdEval:(σ → ℤ) → (σ × Bool → ZMod (p^n)) → σ × Bool → ZMod (p^n):= fun z x α =>
    if α.2 then x α else x α+z α.1*x (α.1,true)
  have inv: ∀ z z' x,z+z' = 0 → mvPDvdEval z (mvPDvdEval z' x) = x:= fun z z' x e => funext fun ⟨β,b⟩ => by
    have:(z β:ZMod (p^n))+z' β = 0:= by rw [← Int.cast_add, ← Pi.add_apply,e,Pi.zero_apply,Int.cast_zero]
    cases b
    · simp only [mvPDvdEval,Bool.false_eq_true,ite_false,ite_true]
      linear_combination x (β,true)*this
    · simp [mvPDvdEval]
  let e:(σ × Bool → ZMod (p^n)) ≃ (σ × Bool → ZMod (p^n)) :=
    ⟨mvPDvdEval z,mvPDvdEval (-z),fun x => inv _ _ x (neg_add_cancel z),fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.valE2.comp (uniqueSymmApply e) using 1
  ext ω ⟨β,b⟩
  cases b <;> simp [smZMod57,e,mvPDvdEval]
/-- 由同余性求fractionSr的值 -/
private theorem smMod24 (z:σ → ℤ) (β:σ) (b:Bool) {s t:σ → ℝ≥0}
    (e: ∀ α:σ × Bool,(if α.2 then t α.1 else s α.1) = if α = (β,b) then 1 else 0) :
    fractionSr ζ j E z s t = ζ (fun _:Unit => smZMod57 z E (β,b)) (Pi.single ((),⟨j β,d.lt β⟩) 1):= by
  obtain ⟨_,_,zeta⟩:= d.ex.zeta
  let i:Unit ↪ σ × Bool:= ⟨fun _ => (β,b),fun _ _ _ => rfl⟩
  rw [smMod27,zeta.sub _ i _ (d.smModGt8 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩,k⟩ => ?_)
    change smZMod56 n j s t ((β,b),k) = _
    rw [smZMod56,e,ite_eq_left rfl]
    simp only [Pi.single_apply,Prod.mk.injEq,Fin.ext_iff,true_and]
  · have ne:q.1 ≠ (β,b):= fun h => hq ⟨(),h.symm⟩
    simp only [smZMod56,e,ite_eq_right ne,ite_self]
/-- 分情形，把fractionSr化为up -/
theorem singleEqProd2 (z:σ → ℤ) (β:σ):fractionSr ζ j E z (Pi.single β 1) 0 = (d.prod5 β (z β)).up:= by
  have line:= d.b.zMod_27 β (z β) ⟨j β,d.lt β⟩ le_rfl
  rw [polyEqMod (d.lt β),map_intCast,addEqSpan] at line
  rw [d.smMod24 z β false fun ⟨β',b⟩ => by cases b <;> simp [Pi.single_apply],prodIdentityEqSpanP2211]
  exact line.symm
/-- 分情形，把fractionSr化为up -/
theorem single38 (z:σ → ℤ) (β:σ):fractionSr ζ j E z 0 (Pi.single β 1) = (d.uEqLex β).up:= by
  rw [d.smMod24 z β true fun ⟨β',b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.pairA β ⟨j β,d.lt β⟩ le_rfl).symm
include d in
/-- 把fractionSr化为APF.RMA.box -/
theorem add143 (z:σ → ℤ) (s t s' t':σ → ℝ≥0) :
    fractionSr ζ j E z (s+s') (t+t') = (APF.RMA.box (fractionSr ζ j E z s t) (fractionSr ζ j E z s' t')):= by
  obtain ⟨_,_,zeta⟩:= d.ex.zeta
  rw [smMod27,smMod27,smMod27, ← zeta.add _ _ _ (d.smModGt8 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [smZMod56,Pi.add_apply]
  split_ifs <;> simp
include d in
/-- 证明fractionSr与数乘相容 -/
private theorem zetaSmulEq (z:σ → ℤ) (c:ℝ≥0) (s t:σ → ℝ≥0) :
    fractionSr ζ j E z (c • s) (c • t) = c • fractionSr ζ j E z s t:= by
  obtain ⟨_,_,zeta⟩:= d.ex.zeta
  rw [smMod27,smMod27, ← zeta.smul _ _ _ (d.smModGt8 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [smZMod56,Pi.smul_apply]
  split_ifs <;> simp
/-- 推出P s t (fractionSr ζ j E z s t) -/
private theorem originSum (z:σ → ℤ) {P:(σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero:P 0 0 0)
    (add: ∀ s t y s' t' y',P s t y → P s' t' y' → P (s+s') (t+t') (APF.RMA.box y y'))
    (left: ∀ β c,P (Pi.single β c) 0 (c • (d.prod5 β (z β)).up))
    (right: ∀ β c,P 0 (Pi.single β c) (c • (d.uEqLex β).up)) (s t:σ → ℝ≥0):P s t (fractionSr ζ j E z s t):= by
  have origin:fractionSr ζ j E z 0 0 = 0:= by simpa using d.zetaSmulEq z 0 0 0
  have sum: ∀ s t s' t',P s t (fractionSr ζ j E z s t) → P s' t' (fractionSr ζ j E z s' t') →
      P (s+s') (t+t') (fractionSr ζ j E z (s+s') (t+t')):= fun s t s' t' h h' =>
    d.add143 z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left':P s 0 (fractionSr ζ j E z s 0):= by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have:= left β c
      rwa [← d.singleEqProd2 z β, ← d.zetaSmulEq,smul_zero, ← Pi.single_smul,smul_eq_mul,mul_one] at this
  have right':P 0 t (fractionSr ζ j E z 0 t):= by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have:= right β c
      rwa [← d.single38 z β, ← d.zetaSmulEq,smul_zero, ← Pi.single_smul,smul_eq_mul,mul_one] at this
  simpa only [add_zero,zero_add] using sum _ _ _ _ left' right'
/-- 由originSum推得lam4 -/
theorem lam4 (β:σ) (w:ZMod (p^(j β+1))) (z:σ → ℤ) {s t:σ → ℝ≥0} (hs:s β = 0) :
    (d.prod5 β w).DifferentiableIcc (fractionSr ζ j E z s t):= by
  have o:= (d.prod5 β w).topA
  refine d.originSum z (P:= fun s _ y => s β = 0 → (d.prod5 β w).DifferentiableIcc y) (fun _ => o.constA4 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.smulStep ?_ c) s t hs
  · obtain ⟨e₁,e₂⟩:= add_eq_zero.1 e
    exact o.stepA (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl:c = 0:= by simpa using e
      rw [RMA.valEqZero3]
      exact o.constA4 0
    · exact o.smulStep (d.prodIdentityEqSpanP2211 β' _ ▸ d.prod62 ne w (spanSr _)) c
  · rw [span116]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prod63 β w (spanSr _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (smSr2 one_ne_zero)))
    · exact d.prod62 ne w (spanSr _)
/-- 构造prod15的见证 -/
theorem prod15 {β β':σ} (h:β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv :=
  ⟨d.prodIdentityEqSpanP2211 β' w' ▸ d.prod62 h w (spanSr _),d.prod62 h w (sr294 0)⟩
/-- 选取f满足各项条件 -/
private theorem containsLin: ∃ f g:σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.subMemL (f β) = (d.prod5 β 0).up ∧ d.C.subMemL (-f β) = (d.prod5 β 0).degEv) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.subMemL (g β) = (d.uEqLex β).up ∧ d.C.subMemL (-g β) = (d.uEqLex β).degEv:= by
  choose f hf using fun β => MsCompl.fEqSubMem d.C (g:= fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.cellIff2.hCellEqProd β a,d.cellIff2.hCellEqProd2 β a⟩
  choose g hg using fun β => MsCompl.fEqSubMem d.C (g:= fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.cellIff2.hCellEqStep β a,d.cellIff2.hCellEqStep_2 β a⟩
  exact ⟨f,g,fun β => ⟨hf β,hg β⟩⟩
/-- 验证条件集满足d.C.cell -/
private theorem cellEqSpan (β:σ) (a:ℝ) :
    d.C.cell {ω | a ≤ morGt ω β} = (d.Z β (.span _ {bVec 0} ⊔ .span _ {bVec 1})).step a ∧
      d.C.cell {ω | a ≤ -morGt ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a:= by
  obtain ⟨f,g,h⟩:= d.containsLin
  obtain ⟨⟨efA,prA,fd⟩,eg,isUnitDet_2,valLtOne⟩:= h β
  have bGt:= (d.b.X β).bGt.toSFSrModules
  have measGt:Measurable fun ω:srA σ => morGt ω β:= (measurable_pi_apply β).comp msMorGt
  have e: ⇑(f β+g β) =ᵐ[d.C.ν] fun ω => morGt ω β:= (Lp.coeFn_add _ _).trans (efA.add eg)
  have le:(.span _ {bVec 1}:sr5 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (smSr2 one_ne_zero)
  have le':(.span _ {bVec 0}:sr5 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (smSr2 zero_ne_one)
  constructor
  · rw [← d.C.subMemEqCell _ measGt e,d.C.subMemE,prA,isUnitDet_2,prodIdentityEqSpan_2P2211,span116, ← FMS.coneE,
      bGt.modHNEq (spanSr (bVec 0)) (spanSr _) ((isComplSpan 1 0).disjoint.mono_right le)]
  · rw [← d.C.subMemEqCell _ measGt.fun_neg ((Lp.coeFn_neg _).trans e.neg),neg_add,d.C.subMemE,fd,valLtOne,prod3,zetaEq,
      ← FMS.coneE,bGt.modHNEq_2 (sr294 0) (sr294 1)
        ((isComplSpan 1 0).codisjoint.symm.mono_right le')]
/-- 由prod63推得prodCell -/
theorem prodCell (β:σ) (w:ZMod (p^(j β+1))) {F:Set (σ → ℝ)} (hF:MeasurableSet F) :
    (d.prod5 β w).MsSetCell (d.C.cell (morGt ⁻¹' F)):= by
  have finsuppEqAdd: ∀ β',ModulesH (.span _ {bVec 0} ⊔ .span _ {bVec 1}:sr5 p (j β')):= fun _ => (spanSr _).smEqTop (spanSr _)
  have sumSm2: ∀ β',ModulesH (hyp 1 0 ⊓ hyp 1 1:sr5 p (j β')):= fun _ => (sr294 0).degLeN (sr294 1)
  refine (d.prod5 β w).topA.botTop2.cellMem d.C msMorGt (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cellEqSpan β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prod63 β w (finsuppEqAdd β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.prod62 ne w (finsuppEqAdd β') a
  · rw [(d.cellEqSpan β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prod63 β w (sumSm2 β) (.inl inf_le_left) a
    · exact d.prod62 ne w (sumSm2 β') a
/-- 逐项，把阶梯值化为d.C.cell -/
theorem stepEqCell (s t:σ → ℝ≥0) (c:ℝ):(fractionSr ζ j E 0 s t).step c = d.C.cell {ω | c ≤ degNeEval s t ω}:= by
  obtain ⟨f,g,h⟩:= d.containsLin
  have level: ∃ u:Lp ℝ 2 d.C.ν,u =ᵐ[d.C.ν] degNeEval s t ∧ d.C.subMemL u = fractionSr ζ j E 0 s t:= by
    refine d.originSum 0 (P:= fun s t y => ∃ u:Lp ℝ 2 d.C.ν,u =ᵐ[d.C.ν] degNeEval s t ∧ d.C.subMemL u = y)
      ⟨0,(Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [degNeEval]),d.C.subEqZero⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u,euA,rfl⟩ ⟨u',hHyE,rfl⟩
      refine ⟨u+u',((Lp.coeFn_add _ _).trans (euA.add hHyE)).trans (.of_forall fun ω => ?_),d.C.subMemE u u'⟩
      simp only [degNeEval,Pi.add_apply,NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c:ℝ) • f β, ?_,by rw [d.C.subMemE2,(h β).1.2.1,Pi.zero_apply,Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c:ℝ) (f β),(h β).1.1] with ω e e'
      simp [e,e',degNeEval,Pi.single_apply,apply_ite NNReal.toReal]
    · refine ⟨(c:ℝ) • g β, ?_,by rw [d.C.subMemE2,(h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c:ℝ) (g β),(h β).2.1] with ω e e'
      simp [e,e',degNeEval,Pi.single_apply,apply_ite NNReal.toReal]
  obtain ⟨u,euA,hu⟩:= level
  rw [← hu,d.C.subMemEqCell u (ms4 s t) euA]
include d in
/-- 比较fractionSr第4个输入 -/
private theorem single82 (z:σ → ℤ) (β:σ) (c:ℤ) {s t:σ → ℝ≥0} (h:s β ≤ t β) :
    fractionSr ζ j E (z+Pi.single β c) s t = fractionSr ζ j E z s t:= by
  obtain ⟨_,_,zeta⟩:= d.ex.zeta
  rw [smMod27,smMod27, ← zeta.mvPDvdEval (smZMod57 z E) _ (β,false) (β,true) 1 c (by simp) isUnit_one (d.smModGt8 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β',b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [smZMod57,add_mul,add_assoc]
      · simp [smZMod57,ne]
    · simp [smZMod57]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [smZMod56,Bool.false_eq_true,ite_false,ite_true]
    split_ifs
    exacts [h,le_rfl,le_rfl]
include d in
/-- 归纳证z换成0不改变fractionSr -/
theorem evalEqU (z:σ → ℤ) {s t:σ → ℝ≥0} (h:s ≤ t):fractionSr ζ j E z s t = fractionSr ζ j E 0 s t:= by
  have shift: ∀ z',fractionSr ζ j E (z'+z) s t = fractionSr ζ j E z' s t:= by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc,h₂,h₁]
    | single β c => exact fun z' => d.single82 z' β c (h β)
  simpa using shift 0
include d in
/-- 逐点证使rank (g S)与rank S相等 -/
theorem move (z:σ → ℤ): ∃ g:W.M.Sub Unit ≃o W.M.Sub Unit,(∀ S,rank (g S) = rank S) ∧
    ∀ s t c,g ((fractionSr ζ j E 0 s t).step c) = (fractionSr ζ j E z s t).step c:= by
  obtain ⟨_,_,zeta⟩:= d.ex.zeta
  obtain ⟨g,hg⟩:= conj' (d.smModGt8 0).1 (d.smModGt8 z).1 (ExpDep.bothA (d.smModGt8 0) (d.smModGt8 z))
  have frame:(fun α => moveVar g (smZMod57 0 E α)) = smZMod57 z E:= funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(sgSub2 ⟨W.act,W.rank_act⟩ g).1,W.rank_act g Unit,fun s t c => ?_⟩
  rw [smMod27,smMod27, ← frame, ← zeta.zMod_5 _ _ g (d.smModGt8 0)]
  rfl
end CardSubMemH
end APF.PPM.WittGeo
end
end

/- P.M92575 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
section Modules
variable {p m:ℕ}
/-- 取所给向量张成的子模 -/
abbrev eval2 (v:VecPow p m):sr5 p m:= Submodule.span _ {v}
/-- 通过supported构造sr44 -/
def sr44 (p m:ℕ) (k:ℕ →₀ ℤ) (c:ℤ):sr5 p m:= Finsupp.supported _ _ {l | k l = c}
/-- 要求核对valStrictBd与sr44相等 -/
def SrSF (g:stabPow p m) (k k':ℕ →₀ ℤ):Prop:= ∀ c,valStrictBd g (sr44 p m k c) = sr44 p m k' c
/-- 要求N=⨆ c,N⊓sr44 p m k c -/
def ConstStmt (k:ℕ →₀ ℤ) (N:sr5 p m):Prop:= N = ⨆ c,N ⊓ sr44 p m k c
/-- 用和定义smMod -/
def smMod (a:ℕ) (u:VecPow p m):VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m :=
  LinearMap.id+(Finsupp.lapply a).smulRight (u.erase a)
/-- 推出smMod a u v=v+v a•u.erase a -/
theorem erase3 (a:ℕ) (u v:VecPow p m):smMod a u v = v+v a • u.erase a:= rfl
/-- 化简得smMod a (-u) (smMod a u v)=v -/
theorem vE21 (a:ℕ) (u v:VecPow p m):smMod a (-u) (smMod a u v) = v:= by simp [erase3]
/-- 组合stabPow数据得到sm42 -/
def sm42 (a:ℕ) (u:VecPow p m):stabPow p m :=
  ⟨{ smMod a u with
      invFun:= smMod a (-u),left_inv:= vE21 a u,right_inv:= fun v => by simpa using vE21 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change smMod a u _ = _
      simp [erase3,Finsupp.single_eq_of_ne hl.ne]⟩
/-- 核对(sm42 a u).1 v与和相等 -/
theorem smEqErase (a:ℕ) (u v:VecPow p m):(sm42 a u).1 v = v+v a • u.erase a:= rfl
/-- 用外延性，将sm42化为积 -/
theorem sm21 (a:ℕ) (u u':VecPow p m):sm42 a (u+u') = sm42 a u*sm42 a u':= by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (sm42 a u).1 ((sm42 a u').1 v)
  simp only [smEqErase,Finsupp.erase_add,smul_add,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.erase_same,
    smul_zero,add_zero]
  abel
/-- 用外延性证sm42为一 -/
theorem smEqZ (a:ℕ):sm42 a (0:VecPow p m) = 1:= Subtype.ext (LinearEquiv.ext fun v => by simp [smEqErase])
/-- 群作用中属于hyp的判据 -/
theorem sgModIff {a:ℕ} {v:VecPow p m}:v ∈ hyp (1:stabPow p m) a ↔ v a = 0:= SupportedFrange.sgModIff2
/-- 以映射复合构造contProj -/
def contProj (a:ℕ):VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m:= LinearMap.id-(Finsupp.lsingle a).comp (Finsupp.lapply a)
/-- 取群作用中的并 -/
def primrecGtUnpair2 (i a b:ℕ) (s:ZMod (p^(m+1))):sr5 p m:= eval2 (p^i • (bVec a+s • bVec b)) ⊔ eval2 (p^(i+1) • bVec b)
end Modules
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
section
namespace SFModules
end SFModules
open APF.PPM.SFModules
/-- 取a为sgSub2 X.act -/
def SFModules.a:stabPow p m →* sg17 (Ω.Sub Unit):= sgSub2 X.act
/-- 将数乘写作X.ζ值 -/
theorem SFModules.zModSubfldEq (g:stabPow p m) {N:sr5 p m} (h:ModulesH N):X.a g • X.ζ N = X.ζ (valStrictBd g N):= X.zMod_5 g N h
/-- 用映射定义sf8 -/
def SFModules.sf8 (g:stabPow p m) (N:MatMod Ω):MatMod Ω:= N.map (X.act.coneStep g)
/-- 按定义证明torEqSF -/
theorem SFModules.torEqSF (g:stabPow p m) (N:MatMod Ω) (D:ℕ) (t:(PFC p)ˣ) :
    X.a g*sgSub (N.tor p D t) = sgSub ((X.sf8 g N).tor p D t)*X.a g:= by
  rw [a,sgSubE,N.unitsEqTor (X.act.coneStep g)]; rfl
/-- AtTopForall对数乘的封闭性 -/
theorem SFModules.sfGt {g:stabPow p m} {N:MatMod Ω} {y:ℕ → ι → Ω.F} (h:AtTopForall N p y) :
    AtTopForall (X.sf8 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (MatMod.TorH.isHomIff2 (X.act.coneStep g)).2 (hD i)
/-- 推出L2F.IsOpp (X.ζ A) (X.ζ A') -/
theorem SFModules.bGtTop {A A':sr5 p m} (hA:A.FG) (hA':AtTopH4 A') (h:IsCompl A A'):L2F.IsOpp (X.ζ A) (X.ζ A') :=
  X.bGt.toSFSrModules.topA (.inl hA) (.inr hA') h
/-- 组合MatMod数据得到oneLtLog -/
def SFModules.oneLtLog {A A':sr5 p m} (hA:A.FG) (hA':AtTopH4 A') (h:IsCompl A A'):MatMod Ω:= ⟨_,_,X.bGtTop hA hA' h⟩
/-- 核验群作用中的oneLtLog -/
theorem SFModules.hAA {A A' N:sr5 p m} (hA:A.FG) (hA':AtTopH4 A') (h:IsCompl A A') (hN:ModulesH N)
    (e:N = N ⊓ A ⊔ N ⊓ A'):(X.oneLtLog hA hA' h).DifferentiableIcc (X.ζ N):= X.bGt.toSFSrModules.comapBdL hA hA' h hN e
/-- 把X.ζ化为APF.RMA.box -/
theorem SFModules.eval11 {N N':sr5 p m} (h:ModulesH N) (h':ModulesH N') (d:Disjoint N N') :
    X.ζ (N ⊔ N') = (APF.RMA.box (X.ζ N) (X.ζ N')):= (X.bGt.toSFSrModules.modHNEq h h' d).symm
/-- 改写证明eval61 -/
private theorem SFModules.eval61 {a:ℕ} {v w:VecPow p m} (hvAux:v a = 1) (hw:w a = 1) :
    (X.ζ (eval2 v)).rankMes = (X.ζ (eval2 w)).rankMes:= by
  have topA:= fun {v:VecPow p m} (h:v a = 1) =>
    X.bGtTop (Submodule.fg_span_singleton v) (SupportedFrange.sgZMod11 a) (SupportedFrange.isComplSm h)
  rw [(topA hvAux).symm.castGtNeSec,(topA hw).symm.castGtNeSec]
/-- 由eval61推得eval27 -/
theorem SFModules.eval27 {a:ℕ} {v:VecPow p m} (h:v a = 1):(X.ζ (eval2 v)).rankMes = (X.ζ (eval2 (bVec 0))).rankMes:= by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.eval61 h (by simp)
  · exact (X.eval61 (w:= bVec 0+bVec a) h (by simp [ne])).trans (X.eval61 (a:= 0) (by simp [ne]) (by simp))
/-- 改写证rankMes为零 -/
theorem SFModules.evalIdEqZero2 (c:ℝ):(X.ζ (eval2 (bVec 0))).rankMes {c} = 0:= by
  have fg:(eval2 (bVec 0:VecPow p m)).FG:= Submodule.fg_span_singleton _
  refine X.bGt.subA2 (.inl fg) (fun h0 => ?_) c
  have len:logbSg (eval2 (bVec 0:VecPow p m)) ⊥ = (m+1:ℕ):= by
    rw [eval2, ← addEqSpan]
    exact botEqI (rk4 1 0) le_rfl
  have sq:= X.bGt.toSFSrModules.powEqBot fg
  rw [h0,len,valEqZero8,zero_pow two_ne_zero] at sq
  exact (mul_pos X.bGt.pos (by positivity)).ne sq
/-- 使C.cell与阶梯值相等 -/
theorem SFModules.cellIff: ∃ C:MsSpaceCell (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (eval2 (bVec l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.bGt.toSFSrModules.spanGt3 1).cellIff.imp fun _ h => h.1
/-- 取C为X.cellIff.choose -/
def SFModules.C:MsSpaceCell (ℕ → ℝ) (Ω.Sub Unit):= X.cellIff.choose
/-- 用积定义degNeEval -/
def degNeEval (k:ℕ →₀ ℤ) (x:ℕ → ℝ):ℝ:= k.sum fun l c => c*x l
/-- 把X.C.cell化为阶梯值 -/
private theorem SFModules.cellEqEval (l:ℕ) (c:ℝ):X.C.cell {x | c ≤ x l} = (X.ζ (eval2 (bVec l))).step c :=
  (X.cellIff.choose_spec l c).1
/-- 把X.C.cell化为阶梯值 -/
private theorem SFModules.cellEqStep2 (l:ℕ) (c:ℝ):X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.cellIff.choose_spec l c).2
/-- 逐点得degNeEval 0=0 -/
private theorem SFModules.lEqZero:degNeEval 0 = 0:= funext fun _ => Finsupp.sum_zero_index
/-- 逐点，把degNeEval化为x a -/
private theorem SFModules.mat396 (a:ℕ):degNeEval (Finsupp.single a 1) = fun x => x a:= by
  funext x
  simp [degNeEval]
/-- 逐点证degNeEval保持加法 -/
private theorem SFModules.addEqBox (k k':ℕ →₀ ℤ):degNeEval (k+k') = degNeEval k+degNeEval k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
/-- 逐点，把degNeEval化为乘c的积 -/
private theorem SFModules.smulApplyEq (c:ℤ) (k:ℕ →₀ ℤ):degNeEval (c • k) = fun x => c*degNeEval k x:= by
  funext x
  rw [degNeEval,Finsupp.sum_smul_index' (by simp),degNeEval,Finsupp.mul_sum]
  simp [mul_assoc]
/-- 逐点得degNeEval (-k)=-degNeEval k -/
private theorem SFModules.msApplyEq (k:ℕ →₀ ℤ):degNeEval (-k) = -degNeEval k:= by
  funext x
  simpa using congrFun (smulApplyEq (-1) k) x
/-- 推出SubCell X.C (degNeEval k) -/
theorem SFModules.msApply (k:ℕ →₀ ℤ):SubCell X.C (degNeEval k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _,memLp_finsetSum _ fun l _ =>
    (MsCompl.memLp3 X.C (measurable_pi_apply l) (X.cellEqEval l)).const_mul _⟩
/-- 由subMemMem构造powBd16 -/
def SFModules.powBd16 (k:ℕ →₀ ℤ):MatMod Ω:= subMemMem (X.msApply k)
/-- 由X.powBd16构造nlA -/
def SFModules.nlA (a:ℕ):MatMod Ω:= X.powBd16 (Finsupp.single a 1)
/-- 按定义得X.powBd16 k=subMemMem hf -/
private theorem SFModules.powBd6 {k:ℕ →₀ ℤ} {f:(ℕ → ℝ) → ℝ} (e:degNeEval k = f) (hf:SubCell X.C f):X.powBd16 k = subMemMem hf:= by
  subst e
  rfl
/-- 把X.nlA a化为X.oneLtLog -/
private theorem SFModules.smId134 (a:ℕ) :
    X.nlA a = X.oneLtLog (Submodule.fg_span_singleton (bVec a)) (SupportedFrange.sgZMod11 a) (SupportedFrange.isComplSm (by simp)) :=
  (X.powBd6 (mat396 a) (mat396 a ▸ X.msApply _)).trans (nId8 _ (X.cellEqEval a) (X.cellEqStep2 a))
/-- 由同余性合并up与degEv的条件 -/
private theorem SFModules.powBdE9 (k k':ℕ →₀ ℤ) :
    (X.powBd16 (k+k')).up = (APF.RMA.box ((X.powBd16 k).up) ((X.powBd16 k').up)) ∧ (X.powBd16 (k+k')).degEv = (APF.RMA.box ((X.powBd16 k).degEv) ((X.powBd16 k').degEv)):= by
  rw [X.powBd6 (addEqBox k k') ((X.msApply k).add (X.msApply k'))]
  have e:= (X.msApply k).mem.toLp_add (X.msApply k').mem
  exact ⟨(congrArg X.C.subMemL e).trans (X.C.subMemE _ _),
    (congrArg (fun f => X.C.subMemL (-f)) e).trans ((congrArg X.C.subMemL (neg_add _ _)).trans (X.C.subMemE _ _))⟩
/-- 由同余性合并up与degEv的条件 -/
private theorem SFModules.powBd5:(X.powBd16 0).up = 0 ∧ (X.powBd16 0).degEv = 0:= by
  rw [X.powBd6 lEqZero ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.subEqZero,(congrArg X.C.subMemL neg_zero).trans X.C.subEqZero⟩
/-- 把up化为X.ζ -/
theorem SFModules.aevalId2L (a:ℕ):(X.nlA a).up = X.ζ (eval2 (bVec a)):= congrArg MatMod.up (X.smId134 a)
/-- 推出(X.nlA a).degEv=X.ζ (hyp 1 a) -/
theorem SFModules.smBdEq (a:ℕ):(X.nlA a).degEv = X.ζ (hyp 1 a):= congrArg MatMod.degEv (X.smId134 a)
/-- 对s归纳合并up与degEv的条件 -/
private theorem SFModules.powBdE10 (s:Finset ℕ) {k:ℕ →₀ ℤ} (hk: ∀ l,k l = if l ∈ s then 1 else 0) :
    (X.powBd16 k).up = X.ζ (SupportedFrange.co p m s) ∧ (X.powBd16 k).degEv = X.ζ (SupportedFrange.co p m (s:Set ℕ)ᶜ):= by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl:k = 0:= Finsupp.ext (by simpa using hk)
    simpa [SupportedFrange.co,X.bGt.bot,X.bGt.top] using X.powBd5
  | insert a s ha ih =>
    have split:k = Finsupp.single a 1+k.erase a:= by
      rw [← show k a = 1 by simp [hk],Finsupp.single_add_erase]
    obtain ⟨up,degEv⟩:= ih (k:= k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk,ne]
    have sub:({a}:Set ℕ) ⊆ (s:Set ℕ)ᶜ:= by simpa using ha
    rw [split,(X.powBdE9 _ _).1,(X.powBdE9 _ _).2,up,degEv, ← nlA,aevalId2L,smBdEq,eval2,SupportedFrange.smId68,SupportedFrange.sgEqFinsupp,
      Finset.coe_insert,Set.insert_eq,Set.compl_union]
    constructor
    · rw [SupportedFrange.co,SupportedFrange.co,SupportedFrange.co,Finsupp.supported_union]
      exact X.bGt.toSFSrModules.modHNEq (.inl (by simpa using SupportedFrange.finsuppEqSpanSingle {a})) (.inl (SupportedFrange.finsuppEqSpanSingle s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [SupportedFrange.co,SupportedFrange.co,SupportedFrange.co,Finsupp.supported_inter]
      exact X.bGt.toSFSrModules.modHNEq_2 (.inr (SupportedFrange.cofinEqAtTopSubset (by simp))) (.inr (SupportedFrange.cofinEqAtTopSubset (by simp)))
        ((SupportedFrange.isCompl2 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
/-- 用外延性合并up与degEv的条件 -/
theorem SFModules.powEqSr (s:Finset ℕ) {k:ℕ →₀ ℤ} (hk: ∀ l,k l = if l ∈ s then 1 else 0) :
    (X.powBd16 k).up = X.ζ (sr44 p m k 1) ∧ (X.powBd16 k).degEv = X.ζ (sr44 p m k 0):= by
  have one:{l | k l = 1} = (s:Set ℕ):= by
    ext l
    simp [hk]
  have zero:{l | k l = 0} = (s:Set ℕ)ᶜ:= by
    ext l
    simp [hk]
  rw [sr44,sr44,one,zero]
  exact X.powBdE10 s hk
/-- 用外延性得X.mvP3 0=X.nlA 0 -/
theorem SFModules.mvP33:X.mvP3 0 = X.nlA 0:= MatMod.ext (by simp [aevalId2L,mvP3]) (X.smBdEq 0).symm
/-- 把X.powBd16化为exAlgClos -/
theorem SFModules.powBdE (k:ℕ →₀ ℤ):X.powBd16 (-k) = (X.powBd16 k).exAlgClos:= by
  rw [X.powBd6 (msApplyEq k) ⟨(X.msApply k).measGt.neg,(X.msApply k).mem.neg⟩]
  have e:= (X.msApply k).mem.toLp_neg
  exact MatMod.ext (congrArg X.C.subMemL e) ((congrArg (fun f => X.C.subMemL (-f)) e).trans (congrArg X.C.subMemL (neg_neg _)))
/-- 构造powBd86的见证 -/
theorem SFModules.powBd86 (k k':ℕ →₀ ℤ):(X.powBd16 k).DifferentiableIcc (X.powBd16 k').up ∧ (X.powBd16 k).DifferentiableIcc (X.powBd16 k').degEv :=
  ⟨X.C.subMem11 _ _,X.C.subMem11 _ _⟩
/-- 用外延性合并FG与up的条件 -/
private theorem SFModules.powBd11 (k:ℕ →₀ ℤ) {c:ℤ} (hc:c ≠ 0) :
    ((SupportedFrange.co p m {l | k l = c}).FG ∧ AtTopH4 (SupportedFrange.co p m {l | k l = c}ᶜ)) ∧
    (X.powBd16 (SupportedFrange.adjTop k c)).up = X.ζ (SupportedFrange.co p m {l | k l = c}) ∧
      (X.powBd16 (SupportedFrange.adjTop k c)).degEv = X.ζ (SupportedFrange.co p m {l | k l = c}ᶜ):= by
  have e:{l | k l = c} = (k.support.filter (k · = c):Set ℕ):= by
    ext l
    simpa using fun h => h ▸ hc
  have mem: ∀ l,l ∈ k.support.filter (k · = c) ↔ k l = c:= fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨SupportedFrange.finsuppEqSpanSingle _,SupportedFrange.cofinEqAtTopSubset (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.powBdE10 _ fun l => by simp only [SupportedFrange.finsuppApplyEq k hc,mem]⟩
/-- 用条件集定义addSg40 -/
private def SFModules.addSg40 (z:Ω.F):AddSubgroup (ℕ →₀ ℤ):= {
  carrier:= {k | (X.powBd16 k).DifferentiableIcc z}
  zero_mem':= by
    change L2F.stepCan _ _ z
    rw [X.powBd5.1,X.powBd5.2]
    exact fun a => by simp [L2F.PairingsAt],add_mem' {k k'} h h':= by
    change L2F.stepCan _ _ z
    rw [(X.powBdE9 k k').1,(X.powBdE9 k k').2]
    exact (X.powBd16 k').topA.boxHz (X.powBd16 k).topA (X.powBd86 k' k).1 (X.powBd86 k' k).2 h' h
  neg_mem' {k} h:= by
    change (X.powBd16 (-k)).DifferentiableIcc z
    rw [powBdE]
    exact L2F.stepCan.symm h }
/-- 由hAA推得powBd24 -/
theorem SFModules.powBd24 {k:ℕ →₀ ℤ} {N:sr5 p m} (h:ModulesH N) (e:ConstStmt k N):(X.powBd16 k).DifferentiableIcc (X.ζ N):= by
  have mem: ∑ c ∈ k.frange,c • SupportedFrange.adjTop k c ∈ X.addSg40 (X.ζ N):= sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg,cof⟩,up,degEv⟩:= X.powBd11 k (Finsupp.mem_frange.1 hc).1
    change L2F.stepCan _ _ _
    rw [up,degEv]
    exact X.hAA fg cof (SupportedFrange.isCompl2 _) h (SupportedFrange.nE14 e c)) c
  rwa [SupportedFrange.sumEqP k subset_rfl] at mem
/-- 核验群作用中的powBd16 -/
theorem SFModules.powBd116 (k k':ℕ →₀ ℤ) (f:ℝ → PFC p):(X.powBd16 k).CommuteIsHom ((X.powBd16 k').instMulIdCard f) :=
  MatMod.topStabIff (X.powBd86 k k').1 (X.powBd86 k k').2 f
/-- 用条件集定义addSg37 -/
private def SFModules.addSg37 (g:stabPow p m):AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)):= {
  carrier:= {q | X.sf8 g (X.powBd16 q.1) = X.powBd16 q.2}
  zero_mem':= MatMod.ext ((congrArg (X.act.lmIff g) X.powBd5.1).trans ((X.act.valEqZero66 g).trans X.powBd5.1.symm))
    ((congrArg (X.act.lmIff g) X.powBd5.2).trans ((X.act.valEqZero66 g).trans X.powBd5.2.symm)),add_mem' {q q'} h h':= by
    have up: ∀ {N N'},X.sf8 g N = N' → X.act.lmIff g N.up = N'.up:= congrArg MatMod.up
    have degEv: ∀ {N N'},X.sf8 g N = N' → X.act.lmIff g N.degEv = N'.degEv:= congrArg MatMod.degEv
    refine MatMod.ext ?_ ?_
    · change X.act.lmIff g (X.powBd16 (q.1+q'.1)).up = (X.powBd16 (q.2+q'.2)).up
      rw [(X.powBdE9 _ _).1,(X.powBdE9 _ _).1,X.act.contContEq,up h,up h']
    · change X.act.lmIff g (X.powBd16 (q.1+q'.1)).degEv = (X.powBd16 (q.2+q'.2)).degEv
      rw [(X.powBdE9 _ _).2,(X.powBdE9 _ _).2,X.act.contContEq,degEv h,degEv h']
  neg_mem' {q} h:= by
    change X.sf8 g (X.powBd16 (-q.1)) = X.powBd16 (-q.2)
    rw [powBdE,powBdE]
    exact congrArg MatMod.exAlgClos h }
/-- adjTop属于X.addSg37 g -/
private theorem SFModules.addSgMem19 {g:stabPow p m} {k k':ℕ →₀ ℤ} (h:SrSF g k k') (c:ℤ) :
    (SupportedFrange.adjTop k c,SupportedFrange.adjTop k' c) ∈ X.addSg37 g:= by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SupportedFrange.valEqZero113,SupportedFrange.valEqZero113]
    exact zero_mem _
  obtain ⟨⟨fg,cof⟩,up,degEv⟩:= X.powBd11 k hc
  obtain ⟨-, up',hAddEqCastLe⟩:= X.powBd11 k' hc
  have off:valStrictBd g (SupportedFrange.co p m {l | k l = c}ᶜ) = SupportedFrange.co p m {l | k' l = c}ᶜ:= by
    rw [SupportedFrange.finsuppUnionNe,SupportedFrange.finsuppUnionNe,valStrictBd,Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine MatMod.ext ?_ ?_
  · change X.act.lmIff g (X.powBd16 (SupportedFrange.adjTop k c)).up = (X.powBd16 (SupportedFrange.adjTop k' c)).up
    rw [up,up',X.zMod_5 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.lmIff g (X.powBd16 (SupportedFrange.adjTop k c)).degEv = (X.powBd16 (SupportedFrange.adjTop k' c)).degEv
    rw [degEv,hAddEqCastLe,X.zMod_5 g _ (.inr cof),off]
/-- 将sf8值化为X.powBd16 k' -/
theorem SFModules.sfEqBd {g:stabPow p m} {k k':ℕ →₀ ℤ} (h:SrSF g k k'):X.sf8 g (X.powBd16 k) = X.powBd16 k':= by
  have mem: ∑ c ∈ k.frange ∪ k'.frange,c • (SupportedFrange.adjTop k c,SupportedFrange.adjTop k' c) ∈ X.addSg37 g :=
    sum_mem fun c _ => zsmul_mem (X.addSgMem19 h c) c
  have e: ∑ c ∈ k.frange ∪ k'.frange,c • (SupportedFrange.adjTop k c,SupportedFrange.adjTop k' c) = (k,k') :=
    Prod.ext (Prod.fst_sum.trans (SupportedFrange.sumEqP k Finset.subset_union_left))
      (Prod.snd_sum.trans (SupportedFrange.sumEqP k' Finset.subset_union_right))
  rwa [e] at mem
/-- 用外延性，把X.sf8化为X.mvP3 -/
theorem SFModules.sfEqMvP2 {g:stabPow p m} (h:valStrictBd g (hyp 1 0) = hyp 1 0) {u:VecPow p m} (hu:g.1 (bVec 0) = bVec 0+u.erase 0)
    (v:VecPow p m):X.sf8 g (X.mvP3 v) = X.mvP3 (u+g.1 (v.erase 0)):= by
  have off:g.1 (v.erase 0) 0 = 0 :=
    sgModIff.1 (h.le (Submodule.mem_map_of_mem (sgModIff.2 Finsupp.erase_same)))
  have e:g.1 (bVec 0+v.erase 0) = bVec 0+(u+g.1 (v.erase 0)).erase 0:= by
    rw [map_add,hu,Finsupp.erase_add,Finsupp.erase_of_notMem_support (f:= g.1 _) (by simpa using off),add_assoc]
  refine MatMod.ext ?_ ?_
  · refine (X.zMod_5 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [valStrictBd,Submodule.map_span,Set.image_singleton]
    exact congrArg eval2 e
  · exact (X.zMod_5 g _ (.inr (SupportedFrange.sgZMod11 0))).trans (congrArg X.ζ h)
/-- 化简证明mvP196 -/
theorem SFModules.mvP196 (v:VecPow p m) {N:sr5 p m} (h:ModulesH N) (hN:N ≤ hyp 1 0):(X.mvP3 v).DifferentiableIcc (X.ζ N) :=
  X.bGt.toSFSrModules.comapHA (Submodule.fg_span_singleton _) (SupportedFrange.sgZMod11 0) (SupportedFrange.isComplSm (by simp)) h (.inr hN)
variable {X} {k k':ℕ →₀ ℤ} {y:ℕ → ι → Ω.F}
/-- 由单调性传递AtTopForall条件 -/
theorem SFModules.powBd167 (h:AtTopForall (X.powBd16 k) p y) (h':AtTopForall (X.powBd16 k') p y):AtTopForall (X.powBd16 (k+k')) p y:= by
  obtain ⟨c,h⟩:= h
  obtain ⟨c',h'⟩:= h'
  rw [X.powBd6 (addEqBox k k') ((X.msApply k).add (X.msApply k'))]
  exact ⟨c+c',(h.and h').mono fun D hD i => msSnd _ _ (hD.1 i) (hD.2 i)⟩
/-- 验证X.powBd16满足AtTopForall -/
theorem SFModules.powBd180 (h:AtTopForall (X.powBd16 k) p y):AtTopForall (X.powBd16 (-k)) p y:= X.powBdE k ▸ h.exAlgClos
/-- 验证数乘满足AtTopH -/
theorem SFModules.powBdGt (h:AtTopForall (X.powBd16 k) p y) (h':AtTopForall (X.powBd16 k') p y) (t:ι → (PFC p)ˣ) :
    AtTopH p (fun D i => sgSub ((X.powBd16 (k+k')).tor p D (t i)) • y D i)
      fun D i => sgSub ((X.powBd16 k).tor p D (t i)*(X.powBd16 k').tor p D (t i)) • y D i:= by
  obtain ⟨c,h⟩:= h
  obtain ⟨c',h'⟩:= h'
  rw [X.powBd6 (addEqBox k k') ((X.msApply k).add (X.msApply k'))]
  exact ⟨c+c',(h.and h').mono fun D hD i =>
    torA _ _ (Fact.out:p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
/-- 用powNeZeroMs推出AtTopForall -/
theorem SFModules.powGtY {y:Ω.F} (e:ℕ) (h:AtTopForall (X.powBd16 ((p^e:ℤ) • k)) p fun _ (_:Unit) => y) :
    AtTopForall (X.powBd16 k) p fun _ (_:Unit) => y:= by
  have algMap21:degNeEval ((p^e:ℤ) • k) = fun x => (p:ℝ)^e*degNeEval k x:= by
    rw [smulApplyEq]
    norm_cast
  rw [X.powBd6 algMap21 ((X.msApply k).mul _)] at h
  obtain ⟨c,h⟩:= h
  obtain ⟨D₀,h⟩:= eventually_atTop.1 h
  refine ⟨c*(p:ℝ)^e,(eventually_ge_atTop (D₀+e)).mono fun D hD i => ?_⟩
  obtain ⟨D,rfl⟩:= Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact powNeZeroMs _ (Fact.out:p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end
end APF.PPM
end
end

/- P.M18057 -/
section
open Filter
noncomputable section
namespace APF.PPM
open APF.ResGeo
variable {p m:ℕ} {k k':ℕ →₀ ℤ} {g:stabPow p m}
/-- 用量化式刻画v∈sr44 p m k c -/
theorem valEqZero110 {c:ℤ} {v:VecPow p m}:v ∈ sr44 p m k c ↔ ∀ l,k l ≠ c → v l = 0:= Finsupp.mem_supported' _ _
/-- 用g.1.symm v∈N刻画v -/
theorem iffSmEquiv {N:sr5 p m} {v:VecPow p m}:v ∈ valStrictBd g N ↔ g.1.symm v ∈ N:= Submodule.mem_map_equiv _
/-- 用外延性得valStrictBd g N=N' -/
theorem smEquivEq {N N':sr5 p m} (h: ∀ v,g.1 v ∈ N' ↔ v ∈ N):valStrictBd g N = N' :=
  Submodule.ext fun v => by rw [iffSmEquiv, ← h,LinearEquiv.apply_symm_apply]
/-- 将valStrictBd值化为eval2 (g.1 v) -/
theorem aevalId3L (g:stabPow p m) (v:VecPow p m):valStrictBd g (eval2 v) = eval2 (g.1 v):= by
  rw [valStrictBd,Submodule.map_span,Set.image_singleton,LinearEquiv.coe_coe]
/-- 按定义，将column值化为bVec l -/
theorem rkLeDeg (l:ℕ):ResGeo.column (1:stabPow p m) l = bVec l:= rfl
/-- 按定义得(g*g').1 v=g.1 (g'.1 v) -/
theorem sgZMod.mul106 (g g':stabPow p m) (v:VecPow p m):(g*g').1 v = g.1 (g'.1 v):= rfl
/-- 改写得SrSF (g*g') k k'' -/
theorem SrSF.mul {g':stabPow p m} {k'':ℕ →₀ ℤ} (h:SrSF g k' k'') (h':SrSF g' k k'):SrSF (g*g') k k'' :=
  fun c => by rw [← h c, ← h' c,valStrictBd,valStrictBd,valStrictBd, ← Submodule.map_comp]; rfl
/-- 双向比较得ConstStmt k N -/
theorem leLeSupLe {N:sr5 p m} {c:ℤ} (h:N ≤ sr44 p m k c):ConstStmt k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)
/-- 核对sm42与bVec a+u.erase a相等 -/
theorem smEqErase2 (a:ℕ) (u:VecPow p m):(sm42 a u).1 (bVec a) = bVec a+u.erase a:= by
  rw [smEqErase,Finsupp.single_eq_same,one_smul]
/-- 改写得(sm42 a u).1 v=v -/
theorem smEqV5 {a:ℕ} (u:VecPow p m) {v:VecPow p m} (h:v a = 0):(sm42 a u).1 v = v:= by
  rw [smEqErase,h,zero_smul,add_zero]
/-- 推出(sm42 a u).1 (bVec l)=bVec l -/
theorem smId25 {a l:ℕ} (u:VecPow p m) (h:l ≠ a):(sm42 a u).1 (bVec l) = bVec l :=
  smEqV5 u (Finsupp.single_eq_of_ne h.symm)
/-- 化简得(sm42 a u).1 v a=v a -/
theorem smId228 (a:ℕ) (u v:VecPow p m):(sm42 a u).1 v a = v a:= by simp [smEqErase]
/-- 分情形得SrSF (sm42 a u) k k -/
theorem sm133 {a:ℕ} {u:VecPow p m} (h:u.erase a ∈ sr44 p m k (k a)):SrSF (sm42 a u) k k:= fun c =>
  smEquivEq fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [smEqErase,Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_,fun H => ?_⟩
      · rwa [smEqV5 u ((smId228 a u v).symm.trans (valEqZero110.1 H a ne))] at H
      · rwa [smEqV5 u (valEqZero110.1 H a ne)]
/-- 给出群作用条件 -/
def finsuppLapply_3 (b:ℕ) (u:(ZMod (p^(m+1)))ˣ):stabPow p m :=
  SuppIsDns.linDilatransvection (Finsupp.lapply b) ((u.1-1) • bVec b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l:ℕ} (u:(ZMod (p^(m+1)))ˣ)
/-- 核验群作用中的b -/
theorem finsuppLapplyEqAdd (v:VecPow p m):(finsuppLapply_3 b u).1 v = v+v b • (u.1-1) • bVec b:= SuppIsDns.add81 _ _ v
/-- 化简证明finsuppEqMul2 -/
theorem finsuppEqMul2 (v:VecPow p m):(finsuppLapply_3 b u).1 v b = u*v b:= by
  simp [finsuppLapplyEqAdd,sub_mul,mul_comm (v b)]
/-- 化简核对b条件 -/
theorem finsuppLapply13 (h:l ≠ b) (v:VecPow p m):(finsuppLapply_3 b u).1 v l = v l:= by
  simp [finsuppLapplyEqAdd,Finsupp.single_eq_of_ne h]
/-- 改写证明finsuppLapply7 -/
theorem finsuppLapply7:(finsuppLapply_3 b u).1 (bVec b) = u.1 • bVec b:= by
  rw [finsuppLapplyEqAdd,Finsupp.single_eq_same,one_smul,sub_smul,one_smul,add_sub_cancel]
/-- 改写证明finsuppLapply9 -/
theorem finsuppLapply9 (h:l ≠ b):(finsuppLapply_3 b u).1 (bVec l) = bVec l:= by
  rw [finsuppLapplyEqAdd,Finsupp.single_eq_of_ne h.symm,zero_smul,add_zero]
/-- 分情形核对b条件 -/
theorem finsuppLapplyIff (v:VecPow p m) (l:ℕ):(finsuppLapply_3 b u).1 v l = 0 ↔ v l = 0:= by
  rcases eq_or_ne l b with rfl | h
  · rw [finsuppEqMul2,Units.mul_right_eq_zero]
  · rw [finsuppLapply13 u h]
/-- 化简验证SrSF -/
theorem finsuppLapply_5 (b:ℕ) (k:ℕ →₀ ℤ):SrSF (finsuppLapply_3 b u) k k:= fun _ =>
  smEquivEq fun v => by simp only [valEqZero110,finsuppLapplyIff]
/-- 组合stabPow数据得到finsuppCongr -/
def finsuppCongr (p m a b:ℕ):stabPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b),((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single,Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
/-- 核对finsuppCongr与bVec相等 -/
theorem equivE (a b l:ℕ):(finsuppCongr p m a b).1 (bVec l) = bVec (Equiv.swap a b l):= Finsupp.domLCongr_single ..
/-- 使ResGeo.column与bVec a相等 -/
theorem rk6 (h:a ≠ b): ∃ g:stabPow p m,ResGeo.column g 0 = bVec a ∧ ResGeo.column g 1 = bVec b:= by
  refine ⟨finsuppCongr p m 0 a*finsuppCongr p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have:Equiv.swap 0 a b ≠ 0:= fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [ResGeo.column,sgZMod.mul106,equivE,Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm,equivE,
      Equiv.swap_apply_left]
  · rw [ResGeo.column,sgZMod.mul106,equivE,Equiv.swap_apply_left,equivE,Equiv.swap_apply_self]
end APF.PPM
end
end

/- P.M75790 -/
section
noncomputable section
namespace APF.PPM.ValNegSingleton
open APF.ResGeo
variable {p m a b:ℕ}
/-- 用和定义submatEqMul -/
def submatEqMul (a b:ℕ):ℕ →₀ ℤ:= Finsupp.single a 1+Finsupp.single b 1
/-- 化简求submatEqMul的值 -/
theorem finsuppApplyMem (h:a ≠ b) (l:ℕ):submatEqMul a b l = if l ∈ ({a,b}:Finset ℕ) then 1 else 0:= by
  simp only [submatEqMul,Finsupp.add_apply,Finsupp.single_apply,Finset.mem_insert,Finset.mem_singleton]
  grind
/-- 用外延性求sr44的值 -/
theorem span74 (h:a ≠ b):sr44 p m (submatEqMul a b) 1 = .span _ {bVec a,bVec b}:= by
  have:{l | submatEqMul a b l = 1} = {a,b}:= Set.ext fun l => by
    simp only [Set.mem_ofPred_eq,finsuppApplyMem h,Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [sr44,this,Finsupp.supported_eq_span_single,Set.image_pair]
/-- 改写得eval2 (-v)=eval2 v -/
theorem eval43 (v:VecPow p m):eval2 (-v) = eval2 v:= by
  rw [← neg_one_smul (ZMod (p^(m+1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
/-- 推出eval2 (n•u•v)=eval2 (n•v) -/
theorem eval118 {u:ZMod (p^(m+1))} (hu:IsUnit u) (n:ℕ) (v:VecPow p m):eval2 (n • u • v) = eval2 (n • v):= by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
/-- 推出(primrecGtUnpair2 i a b s).FG -/
theorem evalSup (i:ℕ) (s:ZMod (p^(m+1))):(primrecGtUnpair2 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
/-- 验证smSpan11 -/
theorem smSpan11 (v w:VecPow p m):(Submodule.span _ {v,w}:sr5 p m).FG:= Submodule.fg_span (Set.toFinite _)
/-- 用span控制primrecGtUnpair2 -/
theorem spanBd12 (i:ℕ) (s:ZMod (p^(m+1))):primrecGtUnpair2 i a b s ≤ .span _ {bVec a,bVec b}:= by
  have ha:bVec a ∈ (.span _ {bVec a,bVec b}:sr5 p m):= Submodule.subset_span (by simp)
  have hb:bVec b ∈ (.span _ {bVec a,bVec b}:sr5 p m):= Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
/-- 改写求sr63的值 -/
theorem sr7 {g:stabPow p m} (h₀:ResGeo.column g 0 = bVec a) (h₁:ResGeo.column g 1 = bVec b) (s:ZMod (p^(m+1))) :
    sr63 g s = primrecGtUnpair2 0 a b s:= by
  rw [sr63,primrecGtUnpair2,h₀,h₁,Submodule.span_insert,pow_zero,one_smul,zero_add,pow_one,Nat.cast_smul_eq_nsmul]
/-- 核对并与⊤:sr5 p m相等 -/
theorem spanEqSr [Fact p.Prime]:hyp 1 a ⊔ .span _ {bVec a,bVec b} = (⊤ : sr5 p m) :=
  top_le_iff.1 ((isComplSpan (1:stabPow p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [rkLeDeg])) _))
/-- 将交写作eval2值 -/
theorem spanEqEval [Fact p.Prime] (h:a ≠ b):hyp 1 a ⊓ .span _ {bVec a,bVec b} = (eval2 (bVec b):sr5 p m):= by
  have le:(eval2 (bVec b):sr5 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (sgModIff.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert,sup_comm,inf_comm,sup_inf_assoc_of_le _ le,
    ← rkLeDeg a,(isComplSpan (1:stabPow p m) a).inf_eq_bot,sup_bot_eq]
/-- 改写求valStrictBd的值 -/
theorem finsuppLapplyEqMul (h:a ≠ b) (u:(ZMod (p^(m+1)))ˣ) (i:ℕ) (s:ZMod (p^(m+1))) :
    valStrictBd (finsuppLapply_3 b u) (primrecGtUnpair2 i a b s) = primrecGtUnpair2 i a b (s*u.1):= by
  rw [primrecGtUnpair2,primrecGtUnpair2,valStrictBd,Submodule.map_sup, ← valStrictBd, ← valStrictBd,aevalId3L,aevalId3L,map_nsmul,map_nsmul,map_add,map_smul,finsuppLapply7,
    finsuppLapply9 u h,eval118 u.isUnit,smul_smul]
/-- 用积定义sgZMod26 -/
def sgZMod26 (p m a b:ℕ):stabPow p m:= sm42 a (bVec b)*finsuppLapply_3 b (-1)
/-- 改写证核对sgZMod26与和相等 -/
theorem sgEqSF2 (h:a ≠ b):(sgZMod26 p m a b).1 (bVec a) = bVec a+bVec b:= by
  rw [sgZMod26,sgZMod.mul106,finsuppLapply9 _ h,smEqErase2,Finsupp.erase_single_ne h]
/-- 核对sgZMod26与-bVec b相等 -/
theorem sgEqSF (h:a ≠ b):(sgZMod26 p m a b).1 (bVec b) = -bVec b:= by
  rw [sgZMod26,sgZMod.mul106,finsuppLapply7,map_smul,smId25 _ h.symm,Units.val_neg,Units.val_one,neg_one_smul]
/-- 改写求valStrictBd的值 -/
theorem sgMod3 (h:a ≠ b):valStrictBd (sgZMod26 p m a b) (primrecGtUnpair2 0 a b 1) = primrecGtUnpair2 0 a b 0:= by
  rw [primrecGtUnpair2,primrecGtUnpair2,valStrictBd,Submodule.map_sup, ← valStrictBd, ← valStrictBd,aevalId3L,aevalId3L,map_nsmul,map_nsmul,map_add,map_smul,sgEqSF2 h,
    sgEqSF h,smul_neg (p^(0+1)),eval43,one_smul,zero_smul,add_neg_cancel_right,add_zero]
/-- 用subset_span推出SrSF -/
theorem sgZMod39 (h:a ≠ b):SrSF (sgZMod26 p m a b) (submatEqMul a b) (submatEqMul a b):= by
  refine (sm133 ?_).mul (finsuppLapply_5 _ b _)
  rw [Finsupp.erase_single_ne h,finsuppApplyMem h a,ite_eq_left (by simp),span74 h]
  exact Submodule.subset_span (by simp)
end APF.PPM.ValNegSingleton
end
end

/- P.M83263 -/
section
noncomputable section
namespace APF.PPM.SpanEqEqSelf
open APF.ResGeo
section Lattice
variable {α:Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A':α} (c:IsCompl A A') (B:α)
include c
/-- 改写证核对并与B⊔A相等 -/
theorem supSupEqRightEq:((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A:= by
  rw [sup_assoc,sup_eq_right.2 (inf_le_right:B ⊓ A ≤ A),inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top,inf_top_eq]
/-- 改写证核对交与B⊓A相等 -/
theorem supSupInfLeEq:((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A:= by
  rw [sup_comm,sup_inf_assoc_of_le _ inf_le_right,inf_assoc,c.symm.inf_eq_bot,inf_bot_eq,sup_bot_eq]
end Lattice
variable {p m:ℕ} [Fact p.Prime] {N N':sr5 p m} {a:ℕ}
/-- 选取i实现I等式 -/
theorem iEqSpan {n:ℕ} (I:Ideal (ZMod (p^n))): ∃ i ≤ n,I = .span {(p:ZMod (p^n))^i}:= by
  have gEqInl:Function.Surjective (Int.castRingHom (ZMod (p^n))):= ZMod.ringHom_surjective _
  obtain ⟨d,hd⟩:= (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p^n))))).principal
  have dvd:d ∣ (p:ℤ)^n:= by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd,Ideal.mem_comap, ← Nat.cast_pow,map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i,hi,assoc⟩:= (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i,hi, ?_⟩
  rw [← I.map_comap_of_surjective _ gEqInl,hd,Ideal.submodule_span_eq,Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span,Set.image_singleton,map_pow,map_natCast]
/-- 改写得∃j≤m+1,N=isHomMap v j -/
theorem nE15 {v:VecPow p m} (h:N ≤ eval2 v): ∃ j ≤ m+1,N = isHomMap v j:= by
  obtain ⟨i,hi,e⟩:= iEqSpan (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m+1-i,Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le),e,isHomMap,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq,Submodule.map_span,Set.image_singleton]
  rfl
omit [Fact (Nat.Prime p)] in
/-- 推出isHomMap v j≤eval2 v -/
theorem evalIdBd2 (v:VecPow p m) (j:ℕ):isHomMap v j ≤ eval2 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
omit [Fact (Nat.Prime p)] in
/-- 由单调性证明disjoint6 -/
theorem disjoint6 {g:stabPow p m} {l:ℕ} (h:N ≤ hyp g l) (j:ℕ):Disjoint N (isHomMap (ResGeo.column g l) j) :=
  (isComplSpan g l).disjoint.symm.mono h (evalIdBd2 _ j)
omit [Fact (Nat.Prime p)] in
/-- 用hyp g l控制eval2 -/
theorem evalIdBd (g:stabPow p m) {l l':ℕ} (h:l' ≠ l):eval2 (ResGeo.column g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l',h,rfl⟩)
omit [Fact (Nat.Prime p)] in
/-- 验证群作用的IsCompl -/
theorem isComplEval (a:ℕ):IsCompl (eval2 (bVec a):sr5 p m) (hyp 1 a):= isComplSpan 1 a
omit [Fact (Nat.Prime p)] in
/-- 用交与并展开map -/
theorem eval46 (B:sr5 p m) (a:ℕ):B.map (contProj a) = (B ⊔ eval2 (bVec a)) ⊓ hyp 1 a:= by
  have hSmSF6: ∀ v:VecPow p m,contProj a v = v-v a • bVec a:= fun v => by simp [contProj]
  have line: ∀ r:ZMod (p^(m+1)),r • bVec a ∈ (eval2 (bVec a):sr5 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map,Submodule.mem_inf,sgModIff]
  constructor
  · rintro ⟨v,hvAux,rfl⟩
    rw [hSmSF6]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hvAux) (Submodule.mem_sup_right (line _)),by simp⟩
  · rintro ⟨hw,h0⟩
    obtain ⟨v,hvAux,z,hz,rfl⟩:= Submodule.mem_sup.1 hw
    obtain ⟨r,rfl⟩:= Submodule.mem_span_singleton.1 hz
    have hr:r = -v a:= eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v,hvAux,by rw [hSmSF6,hr,neg_smul,sub_eq_add_neg]⟩
omit [Fact (Nat.Prime p)] in
/-- 反证证双向比较验证ConstStmt -/
theorem finsuppSingle8 (h:N ≤ hyp 1 a) (h':N' ≤ eval2 (bVec a)) (c:ℤ):ConstStmt (Finsupp.single a c) (N ⊔ N'):= by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v hvAux => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl:l = a:= by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact sgModIff.1 (h hvAux)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same
omit [Fact (Nat.Prime p)] in
/-- 构造RkH所需见证 -/
theorem evalSF {l:ℕ} (h:l ≠ a):RkH 1 a (eval2 (bVec l):sr5 p m) ∧ RkH 1 a (hyp 1 l:sr5 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _,evalIdBd 1 h⟩, .inr ⟨filterNeTop 1 l,Submodule.subset_span ⟨a,h.symm,rfl⟩⟩⟩
end APF.PPM.SpanEqEqSelf
end
end

/- P.M87166 -/
section
open scoped NNReal OnePoint
noncomputable section
namespace APF.PPM.ValNegSingleton
open RMA APF.ResGeo
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} (a b c:M.F)
/-- 按定义，将oneMod8值化为a -/
theorem sfEqA:oneMod8 a b c (0:PFC p) = a:= ite_eq_left rfl
/-- 将oneMod8值化为b -/
theorem sfEqB:oneMod8 a b c (1:PFC p) = b:= by simp [oneMod8]
/-- 化简得oneMod8 a b c ∞=c -/
theorem oneEqC:oneMod8 a b c ∞ = c:= by simp [oneMod8]
/-- 用P刻画量化式 -/
theorem sfIff4 {P:OnePoint (PFC p) → Prop}:(∀ v ∈ oneMod3 p,P v) ↔ P (0:PFC p) ∧ P (1:PFC p) ∧ P ∞ := by
  simp only [oneMod3,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
/-- 由frobLim构造elimBdMem -/
abbrev elimBdMem (s:OnePoint (PFC p)):M.F:= frobLim p (oneMod3 p) (oneMod8 a b c) s
/-- 化简核对elimBdMem的等式 -/
theorem sf7 (s:PFC p):elimBdMem b a c (1-s:PFC p) = elimBdMem a b c s:= by
  classical
  let γ:GL (Fin 2) (PFC p):= Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1,1; 0,1] (by simp)
  have fin: ∀ t:PFC p,γ • (t:OnePoint (PFC p)) = (1-t:PFC p):= fun t => by
    simp [γ,OnePoint.smul_some_eq_ite,neg_add_eq_sub]
  have e₀:γ • ((0:PFC p):OnePoint (PFC p)) = (1:PFC p):= by rw [fin,sub_zero]
  have e₁:γ • ((1:PFC p):OnePoint (PFC p)) = (0:PFC p):= by rw [fin,sub_self]
  have e:γ • (∞ : OnePoint (PFC p)) = ∞ := by simp [γ,OnePoint.smul_infty_eq_ite]
  have nodes:(oneMod3 p).image (γ • ·) = oneMod3 p:= by
    simp only [oneMod3,Finset.image_insert,Finset.image_singleton,e₀,e₁,e]
    exact Finset.insert_comm ..
  rw [elimBdMem,elimBdMem, ← imE p _ (oneMod8 a b c) s γ,nodes,fin]
  refine rangeOnePtEq p _ _ _ _ (sfIff4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm,sfEqA,sfEqB]
  · rw [inv_smul_eq_iff.2 e₀.symm,sfEqA,sfEqB]
  · rw [inv_smul_eq_iff.2 e.symm,oneEqC,oneEqC]
section DerivationParCondition
variable {a b c} {N:MatMod M} (ha:N.DifferentiableIcc a) (hb:N.DifferentiableIcc b) (hc:N.DifferentiableIcc c) (s:OnePoint (PFC p))
include ha hb hc
set_option maxHeartbeats 800000 in
/-- 由sfEqA推得sfIffTopMem -/
private theorem sfIffTopMem: ∀ v ∈ oneMod3 p,N.DifferentiableIcc (oneMod8 a b c v) :=
  by
    refine (sfIff4 (P:= fun v => N.DifferentiableIcc (oneMod8 a b c v))).2 ⟨?_, ?_, ?_⟩
    · rw [sfEqA]; exact ha
    · rw [sfEqB]; exact hb
    · rw [oneEqC]; exact hc
/-- 核验群作用中的elimBdMem -/
theorem topKeep:N.DifferentiableIcc (elimBdMem a b c s):= oneLab p _ _ s N.topA (sfIffTopMem ha hb hc)
/-- 化简证elimBdMem与box换序 -/
theorem keepSumEq:elimBdMem a b (APF.RMA.box c N.up) s = (APF.RMA.box (elimBdMem a b c s) N.up):= by
  classical
  have keep:= sum6 p _ _ s N.topA (sfIffTopMem ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq',ite_eq_left (by simp [oneMod3]),one_smul] at keep
  refine (rangeOnePtEq p _ _ _ _ (sfIff4.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [sfEqA,sfEqA,ite_eq_right (OnePoint.coe_ne_infty _),RMA.valEqZero3,boxEqTop]
  · rw [sfEqB,sfEqB,ite_eq_right (OnePoint.coe_ne_infty _),RMA.valEqZero3,boxEqTop]
  · rw [oneEqC,oneEqC,ite_eq_left rfl,one_smul]
end DerivationParCondition
/-- 将数乘写作elimBdMem值 -/
theorem actIffEq {m:ℕ} {κ:ℝ} (X:SFModules m M κ) (g:stabPow p m) (s:OnePoint (PFC p)) :
    X.a g • elimBdMem a b c s = elimBdMem (X.a g • a) (X.a g • b) (X.a g • c) s:= by
  refine (appRange p _ _ s (X.act.hom g) (X.act.logAbs g Unit)).symm.trans
    (rangeOnePtEq p _ _ _ _ (sfIff4.2 ⟨?_, ?_, ?_⟩))
  · rw [sfEqA,sfEqA]; rfl
  · rw [sfEqB,sfEqB]; rfl
  · rw [oneEqC,oneEqC]; rfl
end APF.PPM.ValNegSingleton
end
end

/- P.M62710 -/
section
noncomputable section
namespace APF.PPM.DisjointApply
open APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {a b c d i:ℕ} {k:ℕ →₀ ℤ} {N N':sr5 p m} {u v:VecPow p m}
  {s q:ZMod (p^(m+1))}
omit [Fact (Nat.Prime p)] in
/-- 按定义得(g*g').1 v=g.1 (g'.1 v) -/
theorem mul106 (g g':stabPow p m) (v:VecPow p m):(g*g').1 v = g.1 (g'.1 v):= rfl
omit [Fact (Nat.Prime p)] in
/-- 将valStrictBd值化为eval2 (g.1 v) -/
theorem aevalId3L (g:stabPow p m) (v:VecPow p m):valStrictBd g (eval2 v) = eval2 (g.1 v):= by
  rw [eval2,span21,Set.image_singleton]
omit [Fact (Nat.Prime p)] in
/-- 改写得(sm42 a u).1 v=v -/
theorem smEqV6 (u:VecPow p m) (h:v a = 0):(sm42 a u).1 v = v:= by rw [smEqErase,h,zero_smul,add_zero]
omit [Fact (Nat.Prime p)] in
/-- 推出valStrictBd (sm42 a u) N=N -/
theorem smEqN (u:VecPow p m) (h:N ≤ hyp 1 a):valStrictBd (sm42 a u) N = N:= by
  ext v
  refine ⟨?_,fun hvAux => ⟨v,hvAux,smEqV6 u (sgModIff.1 (h hvAux))⟩⟩
  rintro ⟨w,hw,rfl⟩
  exact (smEqV6 u (sgModIff.1 (h hw))).symm ▸ hw
omit [Fact (Nat.Prime p)] in
/-- 改写得sm42 a (-u)=(sm42 a u)⁻¹ -/
theorem sm203 (a:ℕ) (u:VecPow p m):sm42 a (-u) = (sm42 a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sm21,neg_add_cancel,smEqZ])
omit [Fact (Nat.Prime p)] in
/-- 改写得valStrictBd (sm42 a u) N=N -/
theorem smEqN3 (h: ∀ v ∈ N,v a • u.erase a ∈ N):valStrictBd (sm42 a u) N = N:= by
  refine le_antisymm ?_ fun v hvAux => ⟨(sm42 a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [smEqErase,Finsupp.erase_neg,smul_neg]
    exact N.add_mem hvAux (N.neg_mem (h v hvAux))
  · change (sm42 a u*sm42 a (-u)).1 v = v
    rw [sm203,mul_inv_cancel]; rfl
omit [Fact (Nat.Prime p)] in
/-- 用量化式刻画v∈sr44 p m k w -/
theorem valEqZero110 {w:ℤ}:v ∈ sr44 p m k w ↔ ∀ l,k l ≠ w → v l = 0:= Finsupp.mem_supported' _ _
omit [Fact (Nat.Prime p)] in
/-- 分类验证SrSF -/
theorem sm133 (h:k b = k a) (q:ZMod (p^(m+1))) :
    SrSF (sm42 a (q • bVec b:VecPow p m)) k k:= fun w => by
  refine smEqN3 fun v hvAux => valEqZero110.2 fun l hl => ?_
  by_cases ha:k a = w
  · have:l ≠ b:= fun e => hl (by rw [e,h,ha])
    simp [Finsupp.erase_apply,this]
  · simp [valEqZero110.1 hvAux a ha]
omit [Fact (Nat.Prime p)] in
/-- 双向比较得ConstStmt k N -/
theorem leLeSupLe {w:ℤ} (h:N ≤ sr44 p m k w):ConstStmt k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)
omit [Fact (Nat.Prime p)] in
/-- 双向比较得ConstStmt k (N⊔N') -/
theorem leSupLe2 (h:ConstStmt k N) (h':ConstStmt k N'):ConstStmt k (N ⊔ N'):= by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)
omit [Fact (Nat.Prime p)] in
/-- 按定义验证ConstStmt -/
theorem finsuppSingle15 (h:N ≤ hyp 1 a):ConstStmt (Finsupp.single a 1) N:= by
  refine leLeSupLe (w:= 0) fun v hvAux => valEqZero110.2 fun l hl => ?_
  obtain rfl:a = l:= by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact sgModIff.1 (h hvAux)
omit [Fact (Nat.Prime p)] in
/-- 化简验证ConstStmt -/
theorem finsuppSingle20 (k:ℕ →₀ ℤ) (q:ZMod (p^(m+1))) (a:ℕ):ConstStmt k (eval2 (q • bVec a:VecPow p m)):= by
  refine leLeSupLe (w:= k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (valEqZero110.2 fun l hl => ?_))
  have:l ≠ a:= fun e => hl (by rw [e])
  simp [this]
omit [Fact (Nat.Prime p)] in
/-- 将primrecGtUnpair2化为并 -/
theorem inl26 (i a b:ℕ) (s:ZMod (p^(m+1))):primrecGtUnpair2 i a b s =
    eval2 ((p:ZMod (p^(m+1)))^i • (bVec a+s • bVec b)) ⊔ eval2 ((p:ZMod (p^(m+1)))^(i+1) • bVec b):= by
  simp only [primrecGtUnpair2, ← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
omit [Fact (Nat.Prime p)] in
/-- 群作用中有(eval2 v).FG -/
theorem eval141 (v:VecPow p m):(eval2 v).FG:= Submodule.fg_span_singleton v
omit [Fact (Nat.Prime p)] in
/-- 推出(primrecGtUnpair2 i a b s).FG -/
theorem evalSup (i a b:ℕ) (s:ZMod (p^(m+1))):(primrecGtUnpair2 i a b s).FG:= (eval141 _).sup (eval141 _)
omit [Fact (Nat.Prime p)] in
/-- 推出eval2 v≤hyp 1 c -/
theorem evalIdBd (h:v c = 0):eval2 v ≤ hyp 1 c:= (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 h)
omit [Fact (Nat.Prime p)] in
/-- 用hyp 1 c控制primrecGtUnpair2 -/
theorem supLeLe2 (ha:c ≠ a) (hb:c ≠ b):primrecGtUnpair2 i a b s ≤ hyp 1 c :=
  sup_le (evalIdBd (by simp [ha,hb])) (evalIdBd (by simp [hb]))
omit [Fact (Nat.Prime p)] in
/-- 用leSupLe2推出ConstStmt -/
theorem zMod93 (k:ℕ →₀ ℤ):ConstStmt k (primrecGtUnpair2 i a b (0:ZMod (p^(m+1)))):= by
  rw [inl26,zero_smul,add_zero]
  exact leSupLe2 (finsuppSingle20 _ _ _) (finsuppSingle20 _ _ _)
omit [Fact (Nat.Prime p)] in
/-- 化简求valStrictBd的值 -/
theorem submEqAdd (h:a ≠ b) (s q:ZMod (p^(m+1))) :
    valStrictBd (sm42 a (q • bVec b)) (primrecGtUnpair2 i a b s) = primrecGtUnpair2 i a b (s+q):= by
  have e:(bVec a+s • bVec b:VecPow p m) a = 1:= by simp [h]
  rw [inl26,inl26,smSupEq,aevalId3L,aevalId3L,map_smul,map_smul,smEqV6 (v:= bVec b) _ (by simp [h]),smEqErase,e,
    one_smul,Finsupp.erase_of_notMem_support (by simp [h]),add_smul,add_assoc]
/-- 用并定义natNeEval2 -/
def natNeEval2 (q:ZMod (p^(m+1))) (c d:ℕ):sr5 p m:= eval2 (q • bVec c) ⊔ eval2 (q • bVec d)
omit [Fact (Nat.Prime p)] in
/-- 推出(natNeEval2 q c d).FG -/
theorem evalSup2:(natNeEval2 q c d).FG:= (eval141 _).sup (eval141 _)
omit [Fact (Nat.Prime p)] in
/-- 推出ConstStmt k (natNeEval2 q c d) -/
theorem finsuppSupLe (k:ℕ →₀ ℤ):ConstStmt k (natNeEval2 q c d):= leSupLe2 (finsuppSingle20 _ _ _) (finsuppSingle20 _ _ _)
omit [Fact (Nat.Prime p)] in
/-- 化简得natNeEval2 q c d≤hyp 1 a -/
theorem supLeSubmSubfldLe (hc:a ≠ c) (hd:a ≠ d):natNeEval2 q c d ≤ hyp 1 a :=
  sup_le (evalIdBd (by simp [hc])) (evalIdBd (by simp [hd]))
omit [Fact (Nat.Prime p)] in
/-- 改写证属于并的判据 -/
theorem evalIffMod {w:VecPow p m}:w ∈ eval2 u ⊔ eval2 v ↔ ∃ x y:ZMod (p^(m+1)),x • u+y • v = w:= by
  rw [← Submodule.span_insert,Submodule.mem_span_pair]
omit [Fact (Nat.Prime p)] in
/-- 比较natNeEval2在q和1处 -/
theorem oneSupLeSupLe:natNeEval2 q c d ≤ natNeEval2 1 c d:= by
  simp only [natNeEval2,one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)
omit [Fact (Nat.Prime p)] in
/-- 化简证属于natNeEval2的判据 -/
theorem submSubfldIff (h:c ≠ d):v ∈ natNeEval2 1 c d ↔ v c • bVec c+v d • bVec d = v:= by
  simp only [natNeEval2,one_smul,evalIffMod]
  refine ⟨?_,fun e => ⟨_,_,e⟩⟩
  rintro ⟨x,y,rfl⟩
  simp [h,h.symm]
omit [Fact (Nat.Prime p)] in
/-- 构造IsCompl所需见证 -/
theorem isComplSr (h:c ≠ d):IsCompl (natNeEval2 1 c d:sr5 p m) (hyp 1 c ⊓ hyp 1 d):= by
  refine ⟨Submodule.disjoint_def.2 fun v hvAux hv' => ?_,codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (submSubfldIff h).1 hvAux,sgModIff.1 hv'.1,sgModIff.1 hv'.2,zero_smul,zero_smul,add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • bVec c+v d • bVec d, ?_,v-(v c • bVec c+v d • bVec d),⟨?_, ?_⟩,by abel⟩
    · exact (submSubfldIff h).2 (by simp [h,h.symm])
    · exact sgModIff.2 (by simp [h])
    · exact sgModIff.2 (by simp [h.symm])
omit [Fact (Nat.Prime p)] in
/-- 把natNeEval2化为上确界 -/
theorem zEqRk (c d i:ℕ):(natNeEval2 ((p:ZMod (p^(m+1)))^(m+1-i)) c d:sr5 p m) =
    ⨆ l ∈ ({c,d}:Finset ℕ),isHomMap (ResGeo.column 1 l) i:= by
  rw [Finset.iSup_insert,Finset.iSup_singleton]; rfl
/-- 把valStrictBd化为natNeEval2 -/
theorem smId64 (h:c ≠ d):valStrictBd (sm42 c (bVec d)) (natNeEval2 q c d) = natNeEval2 q c d:= by
  refine smEqN3 fun v hvAux => ?_
  obtain ⟨x,y,rfl⟩:= evalIffMod.1 hvAux
  exact evalIffMod.2 ⟨0,x,by simp [h]⟩
/-- 要求SubIffFam含ac及ad -/
structure SubIffFam (a b c d:ℕ):Prop where
  differentiableOnE:a ≠ b
  ac:a ≠ c
  ad:a ≠ d
  toAffPt:b ≠ c
  valLePow:b ≠ d
  cd:c ≠ d
/-- 推出SubIffFam c d a b -/
theorem SubIffFam.symm (h:SubIffFam a b c d):SubIffFam c d a b:= ⟨h.cd,h.ac.symm,h.toAffPt.symm,h.ad.symm,h.valLePow.symm,h.differentiableOnE⟩
/-- 选取c使SubIffFam a b c d -/
theorem exEraseNotSupp (h:a ≠ b): ∃ c d,SubIffFam a b c d :=
  ⟨a+b+1,a+b+2,h,by omega,by omega,by omega,by omega,by omega⟩
/-- 用积定义sgZMod16 -/
def sgZMod16 (q:ZMod (p^(m+1))) (a b c d:ℕ):stabPow p m:= sm42 c (q • bVec a)*sm42 d (q • bVec b)
omit [Fact (Nat.Prime p)] in
/-- 化简证核对sgZMod16与和相等 -/
theorem sgEqSF3 (h:SubIffFam a b c d) (v:VecPow p m) :
    (sgZMod16 q a b c d).1 v = v+(v c*q) • bVec a+(v d*q) • bVec b:= by
  obtain ⟨differentiableOnE,ac,ad,toAffPt,valLePow,cd⟩:= h
  rw [sgZMod16,mul106,smEqErase,smEqErase,Finsupp.erase_of_notMem_support (by simp [valLePow.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e:(v+v d • q • bVec b:VecPow p m) c = v c:= by simp [toAffPt.symm]
  rw [e,mul_smul,mul_smul,add_right_comm]
/-- 用外延性证sm42保持乘法 -/
theorem smEqZMod (h:SubIffFam a b c d) :
    sm42 a (bVec b)*sm42 c (bVec d)*sgZMod16 q a b c d = sgZMod16 q a b c d*(sm42 a (bVec b)*sm42 c (bVec d)):= by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul106,sgEqSF3 h,smEqErase]
  obtain ⟨differentiableOnE,ac,ad,toAffPt,valLePow,cd⟩:= h
  rw [Finsupp.erase_of_notMem_support (f:= bVec b) (by simp [differentiableOnE]),
    Finsupp.erase_of_notMem_support (f:= bVec d) (by simp [cd])]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,ac,toAffPt,valLePow,differentiableOnE.symm,
    ad.symm,cd.symm,ite_true,ite_false,smul_eq_mul]
  module
omit [Fact (Nat.Prime p)] in
/-- 将valStrictBd化为并 -/
theorem sgEqEval (h:SubIffFam a b c d):valStrictBd (sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d) (primrecGtUnpair2 0 c d s) =
    eval2 ((p:ZMod (p^(m+1)))^i • (bVec a+s • bVec b)+(bVec c+s • bVec d)) ⊔
      eval2 ((p:ZMod (p^(m+1)))^(i+1) • bVec b+(p:ZMod (p^(m+1))) • bVec d):= by
  rw [inl26,smSupEq,aevalId3L,aevalId3L,sgEqSF3 h,sgEqSF3 h]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,h.cd,h.cd.symm,ite_true,ite_false,
    smul_eq_mul]
  congr 2 <;> module
omit [Fact (Nat.Prime p)] in
/-- 将映射写作primrecGtUnpair2值 -/
theorem sgMod2 (h:SubIffFam a b c d) :
    ((valStrictBd (sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d) (primrecGtUnpair2 0 c d s)).map (contProj c)).map (contProj d) = primrecGtUnpair2 i a b s:= by
  rw [sgEqEval h,inl26]
  simp only [Submodule.map_sup,eval2,Submodule.map_span,Set.image_singleton]
  obtain ⟨differentiableOnE,ac,ad,toAffPt,valLePow,cd⟩:= h
  congr 3 <;> simp [contProj,ac.symm,ad.symm,toAffPt.symm,valLePow.symm,cd,cd.symm]
  abel
omit [Fact (Nat.Prime p)] in
/-- 化简得eval2 (u+v)⊔N=eval2 u⊔N -/
theorem eval39 (h:v ∈ N):eval2 (u+v) ⊔ N = eval2 u ⊔ N:= by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u+v)) (N.neg_mem h)
omit [Fact (Nat.Prime p)] in
/-- 由sgEqEval推得sgMod4 -/
theorem sgMod4 (h:SubIffFam a b c d) :
    valStrictBd (sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d) (primrecGtUnpair2 0 c d s) ⊔ natNeEval2 1 c d = primrecGtUnpair2 i a b s ⊔ natNeEval2 1 c d:= by
  rw [sgEqEval h,inl26,sup_sup_distrib_right,sup_sup_distrib_right (c:= natNeEval2 1 c d),eval39,eval39]
  · exact evalIffMod.2 ⟨0,p,by simp⟩
  · exact evalIffMod.2 ⟨1,s,by simp⟩
/-- 转换数域证幂整除q -/
theorem zDvdQ (hi:i ≤ m+1) (h:q*(p:ZMod (p^(m+1)))^i = 0) :
    (p:ZMod (p^(m+1)))^(m+1-i) ∣ q:= by
  have hp:p.Prime:= Fact.out
  obtain ⟨x,rfl⟩:= ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul,ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi,pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α:= ZMod (p^(m+1))) h
omit [Fact (Nat.Prime p)] in
/-- 用幂律证积为零 -/
theorem zEqZero18 (hi:i ≤ m+1):(p:ZMod (p^(m+1)))^(m+1-i)*p^i = 0:= by
  rw [← pow_add,Nat.sub_add_cancel hi, ← Nat.cast_pow,ZMod.natCast_self]
/-- 将交写作natNeEval2值 -/
theorem sgEqZMod (h:SubIffFam a b c d) (hi:i ≤ m) :
    valStrictBd (sgZMod16 ((p:ZMod (p^(m+1)))^i) a b c d) (primrecGtUnpair2 0 c d s) ⊓ natNeEval2 1 c d =
      natNeEval2 ((p:ZMod (p^(m+1)))^(m+1-i)) c d:= by
  have z:= zEqZero18 (p:= p) (hi.trans m.le_succ)
  have e:(p:ZMod (p^(m+1)))^(m+1-i) = p^(m-i)*p:= by rw [← pow_succ,Nat.sub_add_comm hi]
  rw [sgEqEval h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) oneSupLeSupLe)
  · rintro v ⟨hvAux,hC⟩
    obtain ⟨x,y,rfl⟩:= evalIffMod.1 hvAux
    have ha:= sgModIff.1 (supLeSubmSubfldLe h.ac h.ad hC)
    have hb:= sgModIff.1 (supLeSubmSubfldLe h.toAffPt h.valLePow hC)
    obtain ⟨differentiableOnE,ac,ad,toAffPt,valLePow,cd⟩:= h
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,differentiableOnE,differentiableOnE.symm,ac.symm,
      ad.symm,toAffPt.symm,valLePow.symm,ite_true,ite_false,smul_eq_mul] at ha hb
    have ha':x*p^i = 0:= by linear_combination ha
    have hb':(x*s+y*p)*p^i = 0:= by linear_combination hb
    obtain ⟨x',hx⟩:= zDvdQ (hi.trans m.le_succ) ha'
    obtain ⟨y',hy⟩:= zDvdQ (hi.trans m.le_succ) hb'
    refine evalIffMod.2 ⟨x',y', ?_⟩
    linear_combination (norm:= module) -hx • bVec c-hy • bVec d-ha' • bVec a-hb' • bVec b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (evalIffMod.2 ⟨p^(m+1-i), -(s*p^(m-i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm:= module) z • bVec a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (evalIffMod.2 ⟨0,p^(m-i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm:= module) z • bVec b
omit [Fact (Nat.Prime p)] in
/-- 将交写作natNeEval2值 -/
theorem disjointLeftEq (h:SubIffFam a b c d):(primrecGtUnpair2 i a b s ⊔ natNeEval2 q c d) ⊓ natNeEval2 1 c d = natNeEval2 q c d:= by
  have e:primrecGtUnpair2 i a b s ⊓ natNeEval2 1 c d = ⊥ := ((isComplSr h.cd).disjoint.symm.mono_left
    (le_inf (supLeLe2 h.ac.symm h.toAffPt.symm) (supLeLe2 h.ad.symm h.valLePow.symm))).eq_bot
  rw [sup_comm,sup_inf_assoc_of_le _ oneSupLeSupLe,e,sup_bot_eq]
end APF.PPM.DisjointApply
end
end

/- P.M24690 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
namespace SFModules
/-- 定义Over -/
def Over (𝒩:Set (sr5 p m)) (x:Ω.F):Prop :=
  ∀ (M:FMS.{0} (PFC p)) (Φ:Ω.toSMS.Hom M.toSMS) (h:FMS.SubAppH Φ) (n:MatMod M),
    (∀ N ∈ 𝒩,n.DifferentiableIcc (isHomA h (X.ζ N))) → n.DifferentiableIcc (isHomA h x)
/-- 要求n.CommuteIsHom (appIdSub Φ φ) -/
def SFIsHom (𝒩:Set (sr5 p m)) (φ:mvMat Ω):Prop :=
  ∀ (M:FMS.{0} (PFC p)) (Φ:Ω.toSMS.Hom M.toSMS) (h:FMS.SubAppH Φ) (n:MatMod M),
    (∀ N ∈ 𝒩,n.DifferentiableIcc (isHomA h (X.ζ N))) → n.CommuteIsHom (appIdSub Φ φ)
variable {X} {𝒩 sr515:Set (sr5 p m)} {x y:Ω.F} {φ ψ:mvMat Ω} {c:ℝ}
/-- 推出X.Over 𝒩 (X.ζ N) -/
theorem Over.zeta {N:sr5 p m} (h:N ∈ 𝒩):X.Over 𝒩 (X.ζ N):= fun _ _ _ _ hn => hn N h
/-- 推出X.Over 𝒩 (APF.RMA.box x y) -/
theorem Over.box (h:X.Over 𝒩 x) (h':X.Over 𝒩 y):X.Over 𝒩 (APF.RMA.box x y):= fun M Φ l n hn => by
  rw [isHomA,FMS.coneE]
  exact n.topA.stepA (h M Φ l n hn) (h' M Φ l n hn)
/-- 改写得X.Over 𝒩 0 -/
theorem Over.aevalIff:X.Over 𝒩 0:= fun M Φ l n _ => by
  rw [isHomA,FMS.coneEqZero, ← RMA.valEqZero3 n.up]
  exact n.topA.smulStep n.topA.constSmul 0
/-- 改写得X.Over 𝒩 (sgSub u•x) -/
theorem Over.mvPE {u:(mvMat Ω)ˣ} (hu:X.SFIsHom 𝒩 u.1) (h:X.Over 𝒩 x):X.Over 𝒩 (sgSub u • x) :=
  fun M Φ l n hn => by
    rw [isHomEqSgSub]
    exact MatMod.CommuteIsHom.comapBdL (hu M Φ l n hn) (h M Φ l n hn)
/-- 改写得X.SFIsHom 𝒩 1 -/
theorem SFIsHom.ackMem:X.SFIsHom 𝒩 1:= fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
/-- 改写得X.SFIsHom 𝒩 (φ*ψ) -/
theorem SFIsHom.mul (h:X.SFIsHom 𝒩 φ) (h':X.SFIsHom 𝒩 ψ):X.SFIsHom 𝒩 (φ*ψ):= fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
/-- 推出X.SFIsHom 𝒩 u⁻¹.1 -/
theorem SFIsHom.fderivE {u:(mvMat Ω)ˣ} (h:X.SFIsHom 𝒩 u.1):X.SFIsHom 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => MatMod.CommuteIsHom.fderivE (u:= Units.map (appIdSub Φ).toMonoidHom u) (h M Φ l n hn)
/-- 用topStabIff推出X.SFIsHom -/
theorem SFIsHom.instMulIdCard {N:MatMod Ω} (h:X.Over 𝒩 N.up) (h':X.Over 𝒩 N.degEv) (f:ℝ → PFC p):X.SFIsHom 𝒩 (N.instMulIdCard f) :=
  fun M Φ l n hn => by
    rw [N.msCellEq l]
    exact MatMod.topStabIff (m:= N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
/-- 逐点，把up化为APF.RMA.box -/
private theorem add451 (k k':ℕ →₀ ℤ):(X.powBd16 (k+k')).up = (APF.RMA.box ((X.powBd16 k).up) ((X.powBd16 k').up)):= by
  have add:degNeEval (k+k') = degNeEval k+degNeEval k':= funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add,add_mul]
  refine .trans (congrArg X.C.subMemL ?_) (X.C.subMemE _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
/-- 逐点得(X.powBd16 0).up=0 -/
private theorem valEqZero703:(X.powBd16 0).up = 0:= by
  refine .trans (congrArg X.C.subMemL ?_) X.C.subEqZero
  have zero:degNeEval 0 = 0:= funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
/-- 按定义，把up化为degEv -/
private theorem srSgEq (k:ℕ →₀ ℤ):(X.powBd16 (-k)).up = (X.powBd16 k).degEv:= by rw [powBdE]; rfl
/-- 用条件集定义addSg42 -/
private def addSg42 (X:SFModules m Ω κ) (𝒩:Set (sr5 p m)):AddSubgroup (ℕ →₀ ℤ):= {
  carrier:= {k | X.Over 𝒩 (X.powBd16 k).up ∧ X.Over 𝒩 (X.powBd16 (-k)).up}
  zero_mem':= by rw [Set.mem_ofPred_eq,neg_zero,valEqZero703]; exact ⟨.aevalIff, .aevalIff⟩,add_mem' h h':= by rw [Set.mem_ofPred_eq,neg_add,add451,add451]; exact ⟨h.1.box h'.1,h.2.box h'.2⟩
  neg_mem' h:= by rw [Set.mem_ofPred_eq,neg_neg]; exact h.symm }
/-- 用aevalId2L推出X.Over -/
theorem over18 {k:ℕ →₀ ℤ} (h: ∀ l,k l ≠ 0 → eval2 (bVec l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.powBd16 k).up ∧ X.Over 𝒩 (X.powBd16 k).degEv:= by
  rw [← srSgEq]
  change k ∈ addSg42 X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line,off⟩:= h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (addSg42 X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.aevalId2L l ▸ Over.zeta line
  · rw [srSgEq]
    exact X.smBdEq l ▸ Over.zeta off
/-- 选取M满足有界条件 -/
private theorem isHom8 (X:SFModules m Ω κ) (g:stabPow p m) (l:ℕ) {j:ℕ} (hj:j ≤ m+1) :
    ∃ (M:FMS.{0} (PFC p)) (Φ:Ω.toSMS.Hom M.toSMS) (h:FMS.SubAppH Φ) (n:MatMod M),
      (∀ N ∈ {N | RkH g l N},n.DifferentiableIcc (isHomA h (X.ζ N))) ∧
      ∀ {N:sr5 p m} {x:Ω.F},N.FG → N ≤ hyp g l → X.Over {N | RkH g l N} x → n.DifferentiableIcc (isHomA h (APF.RMA.box x (X.ζ N))) ∧
        isHomA h (APF.RMA.box x (X.ζ (N ⊔ isHomMap (ResGeo.column g l) j))) = (APF.RMA.box (isHomA h (APF.RMA.box x (X.ζ N))) n.up):= by
  obtain ⟨M,Φ,h,o,topA,comapBdL⟩:= X.zMod_10 g l j hj
  let n:MatMod M:= ⟨isHomA h (X.ζ (isHomMap (ResGeo.column g l) j)),o,topA⟩
  have off: ∀ N ∈ {N | RkH g l N},n.DifferentiableIcc (isHomA h (X.ζ N)):= fun N hN => comapBdL N (.inr hN)
  refine ⟨M,Φ,h,n,off,fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN,hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.eval11 (.inl hN) (.inl (smSingleton _ _)) (SpanEqEqSelf.disjoint6 hN' j)]
  simp only [isHomA,FMS.coneE]
  exact (n.topA.elimShiftEq (hx M Φ h n off) (off N (.inl ⟨hN,hN'⟩))).symm
section ratFuncSubmodule
variable {g:stabPow p m} {l j:ℕ} (hj:j ≤ m+1) {N:sr5 p m} (hN:N.FG) (hN':N ≤ hyp g l)
  (hx:X.Over {N | RkH g l N} x) (hy:X.Over {N | RkH g l N} y)
include hj hN hN' hx hy
/-- 改写传递SuccH条件 -/
theorem hNTop (h:SuccH (APF.RMA.box x (X.ζ (N ⊔ isHomMap (ResGeo.column g l) j))) (APF.RMA.box y (X.ζ (N ⊔ isHomMap (ResGeo.column g l) j))) c) :
    SuccH (APF.RMA.box x (X.ζ N)) (APF.RMA.box y (X.ζ N)) c:= by
  obtain ⟨M,Φ,logAbs,n, -, add⟩:= isHom8 X g l hj
  rw [← isHomIff logAbs,(add hN hN' hx).2,(add hN hN' hy).2] at h
  exact (isHomIff logAbs).1 (h.equivEqZero n.topA (add hN hN' hx).1 (add hN hN' hy).1)
/-- 改写传递LocSm2条件 -/
theorem offHN (hφ:X.SFIsHom {N | RkH g l N} φ)
    (h:LocSm2 φ (APF.RMA.box x (X.ζ (N ⊔ isHomMap (ResGeo.column g l) j))) (APF.RMA.box y (X.ζ (N ⊔ isHomMap (ResGeo.column g l) j))) c) :
    LocSm2 φ (APF.RMA.box x (X.ζ N)) (APF.RMA.box y (X.ζ N)) c:= by
  obtain ⟨M,Φ,logAbs,n,off,add⟩:= isHom8 X g l hj
  rw [← isHomIff3 logAbs,(add hN hN' hx).2,(add hN hN' hy).2] at h
  exact (isHomIff3 logAbs).1
    (h.equivEqZero n.topA (add hN hN' hx).1 (add hN hN' hy).1 (MatMod.stabIff.1 (hφ M Φ logAbs n off)).2)
end ratFuncSubmodule
/-- 对s归纳得SuccH x y c -/
theorem indEmpty (g:stabPow p m) (s:Finset ℕ) {j:ℕ → ℕ} (hj: ∀ l ∈ s,j l ≤ m+1)
    (hx: ∀ l ∈ s,X.Over {N | RkH g l N} x) (hy: ∀ l ∈ s,X.Over {N | RkH g l N} y)
    (h:SuccH (APF.RMA.box x (X.ζ (⨆ l ∈ s,isHomMap (ResGeo.column g l) (j l)))) (APF.RMA.box y (X.ζ (⨆ l ∈ s,isHomMap (ResGeo.column g l) (j l)))) c) :
    SuccH x y c:= by
  induction s using Finset.induction_on with
  | empty => simpa [X.bGt.bot] using h
  | insert l s hl ih =>
    have mem:= Finset.mem_insert_self l s
    rw [Finset.iSup_insert,sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (hNTop (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => smSingleton _ _
    · exact iSup₂_le fun a ha => (SpanEqEqSelf.evalIdBd2 _ _).trans (SpanEqEqSelf.evalIdBd g fun e => hl (e ▸ ha))
variable (X) in
/-- 验证群作用的AtTopForall -/
def Sr6 (k:ℕ →₀ ℤ) (B:sr5 p m):Prop:= AtTopForall (X.powBd16 k) p fun _ (_:Unit) => X.ζ B
namespace Sr6
variable {k k':ℕ →₀ ℤ} {B B':sr5 p m}
/-- 群作用中有X.Sr6 k B -/
theorem srCond2 (h:ModulesH B) (e:ConstStmt k B):X.Sr6 k B:= AtTopForall.zeroStab fun _ _ => X.powBd24 h e
/-- 群作用中有X.Sr6 (k+k') B -/
theorem add (h:X.Sr6 k B) (h':X.Sr6 k' B):X.Sr6 (k+k') B:= powBd167 h h'
/-- 群作用中有X.Sr6 k B -/
theorem squareAlt (e:ℕ) (h:X.Sr6 ((p^e:ℤ) • k) B):X.Sr6 k B:= powGtY e h
/-- 化简得X.Sr6 k' (valStrictBd g B) -/
theorem map {g:stabPow p m} (hg:SrSF g k k') (hB:ModulesH B) (h:X.Sr6 k B):X.Sr6 k' (valStrictBd g B):= by
  have exMatFull:= X.sfGt (g:= g) h
  simp only [X.sfEqBd hg,X.zModSubfldEq g hB] at exMatFull
  exact exMatFull
/-- 改写得X.Sr6 k (B⊔B') -/
theorem smEqTop (hB:ModulesH B) (hB':ModulesH B') (d:Disjoint B B') (h:X.Sr6 k B) (h':X.Sr6 k B') :
    X.Sr6 k (B ⊔ B'):= by
  rw [Sr6,X.eval11 hB hB' d]
  exact AtTopForall.box h h'
/-- 由单调性得X.Sr6 k B' -/
private theorem swap {A:sr5 p m} (n:MatMod Ω) (hn:n.up = X.ζ A) (hA:ModulesH A) (hB:ModulesH B) (hB':ModulesH B')
    (sup:B' ⊔ A = B ⊔ A) (inf:B' ⊓ A = B ⊓ A) (comapBdL:n.DifferentiableIcc (X.ζ B')) (up:(X.powBd16 k).DifferentiableIcc n.up)
    (mvPNeEval:n.DifferentiableIcc (X.powBd16 k).up ∧ n.DifferentiableIcc (X.powBd16 k).degEv) (h:X.Sr6 k B):X.Sr6 k B':= by
  obtain ⟨c,hc⟩:= AtTopForall.box h (AtTopForall.zeroStab fun _ _ => up)
  have matE5:(APF.RMA.box (X.ζ B) n.up) = (APF.RMA.box (X.ζ B') n.up):= by rw [hn,X.bGt.mod _ _ hB hA,X.bGt.mod _ _ hB' hA,sup,inf]
  exact ⟨c,hc.mono fun D hD i => MatMod.TorH.equivEqZero comapBdL mvPNeEval.1 mvPNeEval.2 (matE5 ▸ hD i)⟩
/-- 由单调性证删点保持X.Sr6 -/
private theorem srErase {a:ℕ} (hB:B.FG) (off:B ≤ hyp 1 a) (line:B' ≤ eval2 (bVec a)) (h:X.Sr6 k (B ⊔ B')) :
    X.Sr6 (k.erase a) B:= by
  obtain ⟨j,hj,rfl⟩:= SpanEqEqSelf.nE15 line
  have erase:k.erase a = k+Finsupp.single a (-k a):= by
    rw [Finsupp.single_neg, ← sub_eq_add_neg,eq_sub_iff_add_eq,Finsupp.erase_add_single]
  obtain ⟨c,hc⟩:= h.add (srCond2 (.inl (hB.sup (smSingleton _ _))) (SpanEqEqSelf.finsuppSingle8 off line (-k a)))
  rw [← erase] at hc
  have overLine:= over18 (X:= X) (𝒩:= {N | RkH 1 a N}) (k:= k.erase a) fun l hl =>
    SpanEqEqSelf.evalSF fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c,hc.mono fun D hD i f hf mapsToE => ?_⟩
  have hSm29:= offHN (g:= 1) hj hB off .aevalIff .aevalIff (.instMulIdCard overLine.1 overLine.2 f)
    (by rw [xIdL]; exact hD i f hf mapsToE)
  simpa only [xIdL] using hSm29
/-- 改写证删点保持X.Sr6 -/
theorem proj (hB:B.FG) (a:ℕ) (h:X.Sr6 k B):X.Sr6 (k.erase a) (B.map (contProj a)):= by
  have line:(eval2 (bVec a):sr5 p m).FG:= Submodule.fg_span_singleton _
  have fg:((B ⊔ eval2 (bVec a)) ⊓ hyp 1 a).FG:= leLowIff (hB.sup line) inf_le_left
  have adm:ModulesH ((B ⊔ eval2 (bVec a)) ⊓ hyp 1 a ⊔ B ⊓ eval2 (bVec a)):= .inl (fg.sup (leLowIff hB inf_le_left))
  rw [SpanEqEqSelf.eval46]
  refine srErase fg inf_le_right (B':= B ⊓ eval2 (bVec a)) inf_le_right ?_
  exact swap (X.nlA a) (X.aevalId2L a) (.inl line) (.inl hB) adm (SpanEqEqSelf.supSupEqRightEq (SpanEqEqSelf.isComplEval a) B)
    (SpanEqEqSelf.supSupInfLeEq (SpanEqEqSelf.isComplEval a) B) (X.powBd24 adm (SpanEqEqSelf.finsuppSingle8 inf_le_right inf_le_right 1))
    (X.powBd86 k _).1 (X.powBd86 _ k) h
/-- 改写证删点保持X.Sr6 -/
theorem degLeN (hB:B.FG) (a:ℕ) (h:X.Sr6 k B):X.Sr6 (k.erase a) (B ⊓ hyp 1 a):= by
  have fg:(B ⊓ hyp 1 a).FG:= leLowIff hB inf_le_left
  have adm:ModulesH (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ eval2 (bVec a)) :=
    .inl (fg.sup (leLowIff (Submodule.fg_span_singleton _) inf_le_right))
  refine srErase fg inf_le_right (B':= (B ⊔ hyp 1 a) ⊓ eval2 (bVec a)) inf_le_right ?_
  refine swap (X.nlA a).exAlgClos (X.smBdEq a) (.inr (filterNeTop 1 a)) (.inl hB) adm ?_ ?_
    (X.powBd24 adm (SpanEqEqSelf.finsuppSingle8 inf_le_right inf_le_right 1)).symm (X.powBd86 k _).2
    ⟨(X.powBd86 _ k).1.symm,(X.powBd86 _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SpanEqEqSelf.supSupEqRightEq (SpanEqEqSelf.isComplEval a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SpanEqEqSelf.supSupInfLeEq (SpanEqEqSelf.isComplEval a).symm B
/-- 验证群作用的AtTopForall -/
theorem evalEqZero_3 (h:X.Sr6 k B) (ι:Type):AtTopForall (X.powBd16 k) p fun _ (_:ι) => X.ζ B:= h.comp fun _ _ => ()
end Sr6
end SFModules
end APF.PPM
end
end

/- P.M73641 -/
section
open Filter Finsupp
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ}
/-- 通过supported构造sr85 -/
abbrev sr85 (p m:ℕ) (S:Set ℕ):sr5 p m:= Finsupp.supported _ _ S
/-- 用量化式刻画v∈sr85 p m S -/
theorem valEqZero135 {S:Set ℕ} {v:VecPow p m}:v ∈ sr85 p m S ↔ ∀ l,l ∉ S → v l = 0:= Finsupp.mem_supported' _ _
/-- bVec属于sr85 p m S -/
theorem smSr {S:Set ℕ} {l:ℕ} (h:l ∈ S):(bVec l:VecPow p m) ∈ sr85 p m S :=
  Finsupp.single_mem_supported _ _ h
/-- 比较sr85在S和T处 -/
theorem srBd6 {S T:Set ℕ} (h:S ⊆ T):sr85 p m S ≤ sr85 p m T:= Finsupp.supported_mono h
/-- 改写得(sr85 p m S).map f≤N -/
theorem srLeN {S:Set ℕ} {f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} {N:sr5 p m}
    (h: ∀ l ∈ S,f (bVec l) ∈ N):(sr85 p m S).map f ≤ N:= by
  rw [sr85,Finsupp.supported_eq_span_single,Submodule.map_span_le]
  rintro _ ⟨l,hl,rfl⟩
  exact h l hl
/-- f换成g不改变映射 -/
theorem coeCongrEq {B:sr5 p m} {f g:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} (h: ∀ v ∈ B,f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)
/-- 选取有限集使B≤sr85 p m s -/
theorem bLeSr {B:sr5 p m} (h:B.FG): ∃ s:Finset ℕ,B ≤ sr85 p m s:= by
  obtain ⟨t,rfl⟩:= h
  refine ⟨t.biUnion Finsupp.support,Submodule.span_le.2 fun v hvAux => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support hvAux))
/-- 选取k使k l=w l -/
theorem addEqSym (s:Finset ℕ) (w:ℕ → ℤ): ∃ k:ℕ →₀ ℤ, ∀ l ∈ s,k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l,fun _ hl => Finsupp.indicator_of_mem hl _⟩
/-- 由toFun构造mvPIffMat -/
def mvPIffMat (S:Set ℕ) [DecidablePred (· ∈ S)]:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m where
  toFun:= Finsupp.filter (· ∈ S)
  map_add' _ _:= Finsupp.filter_add
  map_smul' _ _:= Finsupp.filter_smul
/-- 按定义求mvPIffMat的值 -/
theorem srCondMem (S:Set ℕ) [DecidablePred (· ∈ S)] (v:VecPow p m) (l:ℕ) :
    mvPIffMat S v l = if l ∈ S then v l else 0:= rfl
/-- 用外延性得mvPIffMat S v=v -/
theorem vE47 {S:Set ℕ} [DecidablePred (· ∈ S)] {v:VecPow p m} (h:v ∈ sr85 p m S):mvPIffMat S v = v:= by
  ext l
  rw [srCondMem]
  split_ifs with hl
  · rfl
  · exact (valEqZero135.1 h l hl).symm
/-- 用外延性得mvPIffMat S v=0 -/
theorem valEqZero669 {S:Set ℕ} [DecidablePred (· ∈ S)] {v:VecPow p m} (h:v ∈ sr85 p m Sᶜ):mvPIffMat S v = 0:= by
  ext l
  rw [srCondMem]
  split_ifs with hl
  · exact valEqZero135.1 h l (not_not.2 hl)
  · rfl
/-- 分类求contProj的值 -/
theorem srEq (a:ℕ) (v:VecPow p m) (l:ℕ):contProj a v l = if l = a then 0 else v l:= by
  by_cases h:l = a <;> simp [contProj,h]
/-- 用和定义sgZMod15 -/
def sgZMod15 (φ:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m) (h2: ∀ v,φ (φ v) = 0) (h0: ∀ᶠ l in atTop,φ (bVec l) = 0) :
    stabPow p m :=
  by
    refine ⟨{ LinearMap.id+φ with
      invFun:= fun v => v-φ v
      left_inv:= fun v => by simp [h2]
      right_inv:= fun v => by simp [h2] }, ?_⟩
    apply h0.mono
    exact fun l hl => by
      change bVec l+φ (bVec l) = bVec l
      rw [hl,add_zero]
/-- 推出SrSF (sgZMod15 φ h2 h0) k k -/
theorem sgZMod69 {φ:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} (h2: ∀ v,φ (φ v) = 0)
    (h0: ∀ᶠ l in atTop,φ (bVec l) = 0) {k:ℕ →₀ ℤ} (hk: ∀ l,φ (bVec l) ∈ sr44 p m k (k l)) :
    SrSF (sgZMod15 φ h2 h0) k k:= by
  intro c
  have hφ: ∀ v ∈ sr44 p m k c,φ v ∈ sr44 p m k c:= fun v hvAux =>
    srLeN (S:= {l | k l = c}) (fun l (hl:k l = c) => hl ▸ hk l) ⟨v,hvAux,rfl⟩
  refine le_antisymm ?_ fun v hvAux => ⟨v-φ v,sub_mem hvAux (hφ v hvAux), ?_⟩
  · rintro _ ⟨v,hvAux,rfl⟩
    exact add_mem hvAux (hφ v hvAux)
  · exact (sgZMod15 φ h2 h0).1.apply_symm_apply v
variable [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} {X:SFModules m Ω κ}
/-- 用of_le推出N.FG -/
theorem neZeroNeZero2 {N N':sr5 p m} (h:N'.FG) (le:N ≤ N'):N.FG:= by
  have:NeZero (p^(m+1)):= ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  exact h.of_le le
namespace SFModules
namespace Sr6
variable {k k':ℕ →₀ ℤ} {B:sr5 p m}
/-- 化简得X.Sr6 k' B -/
theorem congr (hB:B.FG) (e:B ≤ sr85 p m {l | k l = k' l}) (h:X.Sr6 k B):X.Sr6 k' B:= by
  have h0:X.Sr6 (k'-k) B:= srCond2 (.inl hB) <| leLeSupLe (c:= 0) <|
    e.trans <| srBd6 fun l (hl:k l = k' l) => show (k'-k) l = 0 by simp [hl]
  simpa using h.add h0
/-- 对s归纳证映射保持X.Sr6 -/
theorem evalElim (hB:B.FG) (h:X.Sr6 k B) (s:Finset ℕ):X.Sr6 k (B.map (mvPIffMat (↑s)ᶜ)):= by
  induction s using Finset.induction_on with
  | empty =>
    have:(mvPIffMat (↑(∅ : Finset ℕ))ᶜ:VecPow p m →ₗ[_] _) = LinearMap.id:= by
      ext1 v; ext1; ext l; simp [srCondMem]
    rwa [this,Submodule.map_id]
  | insert a s _ ih =>
    have e:(mvPIffMat (↑(insert a s))ᶜ:VecPow p m →ₗ[_] _) = contProj a ∘ₗ mvPIffMat (↑s)ᶜ:= by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl:l = a <;> simp [srCondMem,srEq,hl]
    rw [e,Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine valEqZero135.2 fun l hl => ?_
    by_cases hla:l = a
    · simp [srEq,hla]
    · exact absurd (Finsupp.erase_ne hla) hl
/-- 用hla推出X.Sr6 -/
theorem evRange (hB:B.FG) (h:X.Sr6 k B) (s:Finset ℕ):X.Sr6 k (B ⊓ sr85 p m (↑s)ᶜ):= by
  induction s using Finset.induction_on with
  | empty => simpa [sr85] using h
  | insert a s _ ih =>
    have e:B ⊓ sr85 p m (↑(insert a s))ᶜ = B ⊓ sr85 p m (↑s)ᶜ ⊓ hyp 1 a:= by
      ext v
      simp only [Submodule.mem_inf,valEqZero135,sgModIff,Set.mem_compl_iff,not_not,Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.degLeN (neZeroNeZero2 hB inf_le_left) a).congr (neZeroNeZero2 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, hvAux⟩
    refine valEqZero135.2 fun l hl => ?_
    by_cases hla:l = a
    · exact hla ▸ sgModIff.1 hvAux
    · exact absurd (Finsupp.erase_ne hla) hl
/-- 由单调性证映射保持X.Sr6 -/
theorem sm272 (hB:B.FG) {s:Finset ℕ} (hs:B ≤ sr85 p m s) {f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m}
    (hf: ∀ l ∈ s,f (bVec l) ∈ sr85 p m (↑s)ᶜ) (hk: ∀ l ∈ s,f (bVec l) ∈ sr44 p m k (k l)) (h:X.Sr6 k B) :
    X.Sr6 k (B.map f):= by
  set φ:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m:= f ∘ₗ mvPIffMat (↑s) with hφ
  have off: ∀ l,l ∉ s → φ (bVec l) = 0:= fun l hl => by
    rw [hφ,LinearMap.comp_apply,valEqZero669 (smSr hl),map_zero]
  have on: ∀ v ∈ sr85 p m s,φ v = f v:= fun v hvAux => by rw [hφ,LinearMap.comp_apply,vE47 hvAux]
  have im: ∀ v,φ v ∈ sr85 p m (↑s)ᶜ:= fun v =>
    srLeN hf ⟨mvPIffMat (↑s) v,valEqZero135.2 fun l hl => by rw [srCondMem,ite_eq_right hl],rfl⟩
  have h2: ∀ v,φ (φ v) = 0:= fun v => by
    rw [hφ,LinearMap.comp_apply,valEqZero669 (im v),map_zero]
  have h0: ∀ᶠ l in atTop,φ (bVec l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f:= id) hs).not_gt hl
  have hk': ∀ l,φ (bVec l) ∈ sr44 p m k (k l):= fun l => by
    by_cases hl:l ∈ s
    · exact on _ (smSr hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key:X.Sr6 k ((B.map (LinearMap.id+φ)).map (mvPIffMat (↑s)ᶜ)) :=
    (h.map (sgZMod69 h2 h0 hk') (.inl hB)).evalElim (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine coeCongrEq (fun v hvAux => ?_) ▸ key
  change mvPIffMat (↑s)ᶜ (v+φ v) = f v
  rw [map_add,vE47 (im v),valEqZero669 (by simpa using hs hvAux),zero_add,on v (hs hvAux)]
end Sr6
end SFModules
end APF.PPM
end
end

/- P.M36623 -/
section
open Filter Finsupp
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ}
/-- 通过lmapDomain构造suppAlg -/
abbrev suppAlg (p m:ℕ) (r:ℕ → ℕ):VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m:= Finsupp.lmapDomain _ _ r
/-- 将suppAlg值化为bVec (r l) -/
theorem finsuppMapSingleEq (r:ℕ → ℕ) (l:ℕ):suppAlg p m r (bVec l) = bVec (r l):= Finsupp.mapDomain_single
/-- 将复合写作suppAlg值 -/
theorem finsuppCompEq (r r':ℕ → ℕ):suppAlg p m r ∘ₗ suppAlg p m r' = suppAlg p m (r ∘ r'):= (Finsupp.lmapDomain_comp _ _ _ _).symm
/-- 把suppAlg值化为恒等映射 -/
theorem linMap6 {r r':ℕ → ℕ} (h: ∀ l,r (r' l) = l):suppAlg p m r ∘ₗ suppAlg p m r' = LinearMap.id:= by
  rw [finsuppCompEq,show r ∘ r' = id from funext h,suppAlg,Finsupp.lmapDomain_id]
/-- 用sr85 p m T控制映射 -/
theorem smMonoLe {B:sr5 p m} {S T:Set ℕ} {r:ℕ → ℕ} (hB:B ≤ sr85 p m S) (h: ∀ l ∈ S,r l ∈ T) :
    B.map (suppAlg p m r) ≤ sr85 p m T :=
  (Submodule.map_mono hB).trans (srLeN fun l hl => finsuppMapSingleEq r l ▸ smSr (h l hl))
/-- 反证得B≤sr85 p m Set.univ -/
theorem bLeUniv (B:sr5 p m):B ≤ sr85 p m Set.univ:= fun _ _ => valEqZero135.2 fun _ h => absurd trivial h
/-- 群作用中有v∈sr85 p m T -/
private theorem srForward {S T:Set ℕ} {v:VecPow p m} (hv:v ∈ sr85 p m S) (h:S ⊆ T):v ∈ sr85 p m T:= srBd6 h hv
/-- 改写证属于sr85的判据 -/
theorem interIff {S T:Set ℕ} {v:VecPow p m}:v ∈ sr85 p m (S ∩ T) ↔ v ∈ sr85 p m S ∧ v ∈ sr85 p m T:= by
  rw [sr85,Finsupp.supported_inter,Submodule.mem_inf]
/-- 要求f (bVec l)属于sr85 -/
def SASupp (f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m) (w w':ℕ → ℤ):Prop :=
  ∀ l,f (bVec l) ∈ sr85 p m {l' | w' l' = w l}
/-- 推出SASupp (suppAlg p m r) w w' -/
theorem sm259 {r:ℕ → ℕ} {w w':ℕ → ℤ} (h: ∀ l,w' (r l) = w l):SASupp (suppAlg p m r) w w' :=
  fun l => finsuppMapSingleEq (p:= p) (m:= m) r l ▸ smSr (h l)
/-- 推出SASupp (f-g) w w' -/
theorem SASupp.midFldGt {f g:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} {w w':ℕ → ℤ} (hf:SASupp f w w') (hg:SASupp g w w') :
    SASupp (f-g) w w':= fun l => sub_mem (hf l) (hg l)
/-- 推出SASupp (c•f) w w' -/
theorem SASupp.smul {f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} {w w':ℕ → ℤ} (hf:SASupp f w w')
    (c:ZMod (p^(m+1))):SASupp (c • f) w w':= fun l => Submodule.smul_mem _ c (hf l)
variable [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} {X:SFModules m Ω κ}
namespace SFModules
variable (X) in
/-- 要求X.Sr6 k B -/
def sm72 (w:ℕ → ℤ) (B:sr5 p m):Prop :=
  B.FG ∧ ∀ k:ℕ →₀ ℤ,B ≤ sr85 p m {l | k l = w l} → X.Sr6 k B
namespace sm72
variable {w w':ℕ → ℤ} {B B':sr5 p m} {f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m}
/-- 由同余性得X.sm72 w B -/
theorem srMap {k:ℕ →₀ ℤ} (hB:B.FG) (e:B ≤ sr85 p m {l | k l = w l}) (h:X.Sr6 k B):X.sm72 w B :=
  ⟨hB,fun _ e' => h.congr hB fun _ hvAux =>
    srForward (interIff.2 ⟨e hvAux,e' hvAux⟩) (fun _ hl => hl.1.trans hl.2.symm)⟩
/-- 反证得X.sm72 k B -/
theorem sm207 {k:ℕ →₀ ℤ} (hB:B.FG) (h:X.Sr6 k B):X.sm72 k B :=
  srMap hB (fun _ _ => valEqZero135.2 fun _ hl => absurd rfl hl) h
/-- 反证得X.Sr6 k B -/
theorem srH {k:ℕ →₀ ℤ} (h:X.sm72 k B):X.Sr6 k B:= h.2 k fun _ _ => valEqZero135.2 fun _ hl => absurd rfl hl
/-- 群作用中有X.sm72 w' B -/
theorem congr (h:X.sm72 w B) (e:B ≤ sr85 p m {l | w l = w' l}):X.sm72 w' B :=
  ⟨h.1,fun k e' => h.2 k fun _ hvAux =>
    srForward (interIff.2 ⟨e' hvAux,e hvAux⟩) (fun _ hl => hl.1.trans hl.2.symm)⟩
/-- 群作用中有X.sm72 w B -/
theorem evalNe2 (hB:B.FG) {c:ℤ} (e:B ≤ sr85 p m {l | w l = c}):X.sm72 w B :=
  ⟨hB,fun _ e' => .srCond2 (.inl hB) <| leLeSupLe (c:= c) fun _ hvAux =>
    srForward (interIff.2 ⟨e' hvAux,e hvAux⟩) (fun _ hl => hl.1.trans hl.2)⟩
/-- 群作用中有X.sm72 w⊥ -/
theorem numEqOne:X.sm72 w ⊥ := evalNe2 Submodule.fg_bot (c:= 0) bot_le
/-- 由同余性得X.sm72 (w+w') B -/
theorem add (h:X.sm72 w B) (h':X.sm72 w' B):X.sm72 (w+w') B:= by
  obtain ⟨s,hs⟩:= bLeSr h.1
  obtain ⟨k,hk⟩:= addEqSym s w
  obtain ⟨k',hk'⟩:= addEqSym s w'
  refine srMap h.1 (hs.trans (srBd6 fun l hl => ?_))
    ((h.2 k (hs.trans (srBd6 hk))).add (h'.2 k' (hs.trans (srBd6 hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)
/-- 反证得X.sm72 w (B⊓sr85 p m T) -/
theorem evRange (h:X.sm72 w B) (T:Set ℕ):X.sm72 w (B ⊓ sr85 p m T):= by
  classical
  obtain ⟨s,hs⟩:= bLeSr h.1
  obtain ⟨k,hk⟩:= addEqSym s w
  have e:B ⊓ sr85 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ sr85 p m T:= by
    refine le_antisymm (fun v hvAux => ⟨hvAux.1, ?_⟩) (inf_le_inf_left _ (srBd6 fun l hl => by simp [hl]))
    refine srBd6 (fun l hl => ?_) (interIff.2 ⟨hs hvAux.1,hvAux.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1,hT⟩))
  exact srMap (neZeroNeZero2 h.1 inf_le_left) (inf_le_left.trans (hs.trans (srBd6 hk)))
    (e ▸ (h.2 k (hs.trans (srBd6 hk))).evRange h.1 _)
/-- 映射保持X.sm72 -/
theorem sm272 (h:X.sm72 w B) {s t:Finset ℕ} (hs:B ≤ sr85 p m s) (d:Disjoint s t)
    (hf: ∀ l ∈ s,f (bVec l) ∈ sr85 p m (t ∩ {l' | w l' = w l})):X.sm72 w (B.map f):= by
  obtain ⟨k,hk⟩:= addEqSym (s ∪ t) w
  have mul8: ∀ l ∈ s,k l = w l:= fun l hl => hk l (Finset.mem_union_left _ hl)
  have zeroLeCardDistinct: ∀ l ∈ t,k l = w l:= fun l hl => hk l (Finset.mem_union_right _ hl)
  refine srMap (h.1.map f) ((Submodule.map_mono hs).trans (srLeN fun l hl => ?_))
    (Sr6.sm272 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (srBd6 mul8))))
  · exact srForward (hf l hl) (fun l' hl' => zeroLeCardDistinct l' hl'.1)
  · exact srForward (hf l hl) (fun l' hl' => Finset.disjoint_right.1 d hl'.1)
  · exact srForward (hf l hl) (fun l' hl' => (zeroLeCardDistinct l' hl'.1).trans (hl'.2.trans (mul8 l hl).symm))
/-- 由同余性证映射保持X.sm72 -/
theorem sm426 (h:X.sm72 w B) {s t:Finset ℕ} (hs:B ≤ sr85 p m s) (d:Disjoint s t)
    (hf: ∀ l ∈ s,f (bVec l) ∈ sr85 p m (t ∩ {l' | w' l' = w l})):X.sm72 w' (B.map f):= by
  have h₁:X.sm72 (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (srBd6 fun l (hl:l ∈ s) => (ite_eq_left hl).symm))
  have off: ∀ l ∈ t,(if l ∈ s then w l else w' l) = w' l:= fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.sm272 hs d fun l hl => srBd6 ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1,(off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (srLeN fun l hl => srForward (hf l hl) (fun l' hl' => off l' hl'.1))
/-- 整数运算证映射保持X.sm72 -/
theorem map (h:X.sm72 w B) (hf:SASupp f w w'):X.sm72 w' (B.map f):= by
  obtain ⟨s,hs⟩:= bLeSr h.1
  set t:= s.biUnion fun l => (f (bVec l)).support
  set N:= (s ∪ t).sup id+1
  have lt: ∀ l ∈ s ∪ t,l < N:= fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f:= id) hl)
  have d: ∀ u ⊆ s ∪ t,Disjoint u (s.image (· + N)):= fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩:= Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁:X.sm72 (fun l => w (l-N)) (B.map (suppAlg p m (· + N))) :=
    h.sm426 hs (d s Finset.subset_union_left) fun l hl => finsuppMapSingleEq (p:= p) (m:= m) (· + N) l ▸
      smSr ⟨Finset.mem_image_of_mem _ hl,by simp⟩
  have h₂:X.sm72 w' ((B.map (suppAlg p m (· + N))).map (f ∘ₗ suppAlg p m (· - N))):= by
    refine h₁.sm426 (s:= s.image (· + N)) (smMonoLe hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a,ha,rfl⟩:= Finset.mem_image.1 hl
    rw [LinearMap.comp_apply,finsuppMapSingleEq,Nat.add_sub_cancel]
    exact interIff.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (bVec l)).support) ha)),hf a⟩
  rwa [← Submodule.map_comp,LinearMap.comp_assoc,linMap6 (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂
/-- 推出X.sm72 w (B⊔B') -/
theorem sm518 (h:X.sm72 w B) (h':X.sm72 w B') (d:Disjoint B B'):X.sm72 w (B ⊔ B') :=
  ⟨h.1.sup h'.1,fun k e => Sr6.smEqTop (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩
/-- 由单调性得X.sm72 w (B⊔B') -/
theorem smEqTop (h:X.sm72 w B) (h':X.sm72 w B'):X.sm72 w (B ⊔ B'):= by
  have e₀: ∀ l,2*l/2 = l:= fun l => by omega
  have e₁: ∀ l,(2*l+1)/2 = l:= fun l => by omega
  have h₀:X.sm72 (fun l => w (l/2)) (B.map (suppAlg p m (2 * ·))):= h.map (sm259 fun l => by rw [e₀])
  have h₁:X.sm72 (fun l => w (l/2)) (B'.map (suppAlg p m (2 * · + 1))):= h'.map (sm259 fun l => by rw [e₁])
  have d:Disjoint (B.map (suppAlg p m (2 * ·))) (B'.map (suppAlg p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s:= {l | l % 2 = 0}) (t:= {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a:l % 2 = 0) (b:l % 2 = 1) => by omega)).mono
      (smMonoLe (bLeUniv B) fun l _ => show 2*l % 2 = 0 by omega)
      (smMonoLe (bLeUniv B') fun l _ => show (2*l+1) % 2 = 1 by omega)
  have key:= (h₀.sm518 h₁ d).map (w':= w) (sm259 (r:= (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,linMap6 e₀,linMap6 e₁,
    Submodule.map_id,Submodule.map_id] at key
/-- 对s归纳得X.sm72 w (sr85 p m s) -/
theorem sm241 (s:Finset ℕ):X.sm72 w (sr85 p m s):= by
  induction s using Finset.induction_on with
  | empty => simpa [sr85] using numEqOne
  | insert a s _ ih =>
    have e:sr85 p m (insert a s:Finset ℕ) = eval2 (bVec a) ⊔ sr85 p m s:= by
      rw [sr85,sr85,Finset.coe_insert,Finsupp.supported_eq_span_single,Finsupp.supported_eq_span_single,
        Set.image_insert_eq,Submodule.span_insert]
    rw [e]
    exact (evalNe2 (Submodule.fg_span_singleton _) (c:= w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (smSr rfl))).smEqTop ih
end sm72
end SFModules
end APF.PPM
end
end

/- P.M30539 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime]
/-- 分情形证使FMS.mapF与ζ N相等 -/
theorem gam4 {M:FMS.{0} (PFC p)} {κ:ℝ} {ζ:sr5 p m → M.F} (h:SFFlatModules m κ ζ)
    (inv:SupportedEqSingle.Mat17 (fun N:{N:sr5 p m // ModulesH N} => ζ N.1) fun (g:stabPow p m) N => ⟨valStrictBd g N.1,N.2.valStrictBd g⟩)
    (zMod_10: ∀ l j,j ≤ m+1 → ∃ o,L2F.IsOpp (ζ (isHomMap (ResGeo.column (1:stabPow p m) l) j)) o ∧
      ∀ N,(∃ j' ≤ j,N = isHomMap (ResGeo.column (1:stabPow p m) l) j') ∨ RkH 1 l N →
        L2F.stepCan (ζ (isHomMap (ResGeo.column (1:stabPow p m) l) j)) o (ζ N)) :
    ∃ (Ω:FMS.{0} (PFC p)) (X:SFModules m Ω κ) (φ:Ω.toSMS.Hom M.toSMS) (hφ:FMS.SubAppH φ),
      ∀ N,ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = ζ N:= by
  classical
  obtain ⟨Ω,φ,hφ,a,x₀,mass,hx,move⟩:= SupportedEqSingle.exSub5
    (σ:= fun (g:stabPow p m) (N:{N:sr5 p m // ModulesH N}) => ⟨valStrictBd g N.1,N.2.valStrictBd g⟩)
    (fun N => Subtype.ext (nId2 N.1)) (fun g g' N => Subtype.ext (mul18 g g' N.1)) inv
    (o:= ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [moveEqBot] using h.bot
  let isOfOrder8:sr5 p m → Ω.F:= fun N => if hN:ModulesH N then x₀ ⟨N,hN⟩ else 0
  have hDiteEqLeft2: ∀ {N} (hN:ModulesH N),isOfOrder8 N = x₀ ⟨N,hN⟩:= fun hN => dite_eq_left hN
  have e: ∀ N,ModulesH N → FMS.mapF φ (hφ Unit) (isOfOrder8 N) = ζ N:= fun N hN => by rw [hDiteEqLeft2 hN,hx]
  have zMod_5: ∀ g N,ModulesH N → a.smul g (isOfOrder8 N) = isOfOrder8 (valStrictBd g N):= fun g N hN => by
    rw [hDiteEqLeft2 hN,hDiteEqLeft2 (hN.valStrictBd g),move]
  refine ⟨Ω,⟨⟨a.toAction,a.rank_hom_app⟩,isOfOrder8,h.pull φ (hφ Unit) e mass,zMod_5,fun g l j hj => ?_⟩,φ,hφ,e⟩
  have logAbs:FMS.SubAppH (φ.comp (a.hom g⁻¹)):= FMS.SubAppH.comp (a.rank_hom_app g⁻¹) hφ
  have back: ∀ N,ModulesH N → FMS.mapF (φ.comp (a.hom g⁻¹)) (logAbs Unit) (isOfOrder8 N) = ζ (valStrictBd g⁻¹ N):= fun N hN => by
    rw [← e _ (hN.valStrictBd g⁻¹), ← zMod_5 g⁻¹ N hN]
    rfl
  have line: ∀ i,valStrictBd g⁻¹ (isHomMap (ResGeo.column g l) i) = isHomMap (ResGeo.column (1:stabPow p m) l) i:= fun i => by
    rw [spanSingletonEq, ← inv_mul_cancel g]
    rfl
  obtain ⟨o,topA,comapBdL⟩:= zMod_10 l j hj
  refine ⟨M,φ.comp (a.hom g⁻¹),logAbs,o,by rwa [back _ (.inl (smSingleton _ _)),line],fun N hN => ?_⟩
  rw [back _ (.inl (smSingleton _ _)),line]
  rcases hN with ⟨i,hi,rfl⟩ | hN
  · rw [back _ (.inl (smSingleton _ _)),line]
    exact comapBdL _ (.inl ⟨i,hi,rfl⟩)
  · rw [back _ hN.inlInr11]
    exact comapBdL _ (.inr (by simpa only [inv_mul_cancel] using hN.valStrictBd g⁻¹))
variable [NeZero p] {W:ResGG p} (c:Core W) {n:ℕ}
/-- 取值为c.evalEqZero2 (ζ E a) -/
def backA (ζ:Ultralimits.BotCases c.W' n):Ultralimits.BotCases W n:= fun E a => c.evalEqZero2 (ζ E a)
omit [NeZero p] in
/-- 把backA化为c.evalEqZero2 -/
private theorem backE (ζ:Ultralimits.BotCases c.W' n) {σ:Type} [Fintype σ] (E:σ → MSS → ZMod (p^n)) (a) :
    backA c ζ E a = c.evalEqZero2 (ζ E a):= rfl
omit [NeZero p] in
/-- 把FMS.mapF化为c.evalEqZero2 -/
private theorem cone21 {Ω:FMS.{0} (PFC p)} {φ:Ω.toSMS.Hom c.W'.M.toSMS} (h:FMS.SubAppH φ) (x:Ω.F) :
    FMS.mapF (c.φ.comp φ) (h.comp c.logAbs Unit) x = c.evalEqZero2 (FMS.mapF φ (h Unit) x):= L2F.ext rfl
omit [NeZero p] in
/-- 由同余性求c.evalEqZero2的值 -/
private theorem lab26 (l:ℝ≥0) {Γ:Type} {Z:MSS → Γ} (h:Loc Z):c.evalEqZero2 (Ultralimits.lab c.W' l Z) = Ultralimits.lab W l Z :=
  (c.isoEqEq l (entF c.W' Z)).trans (congrArg (l • ·) (c.rangeStepEq h))
omit [NeZero p] in
/-- 用存在性刻画SmComb -/
private theorem combPreimage {Γ:Type} {Z:MSS → Γ} {y:W.M.F}:SmComb W Z y ↔ ∃ x,SmComb c.W' Z x ∧ c.evalEqZero2 x = y:= by
  constructor
  · rintro ⟨hX,hZImpl⟩
    obtain ⟨x,rfl⟩:= (c.rangeIff10 y).2 hX
    exact ⟨x,⟨fun t => (c.dense.dense Unit).ge trivial,(c.iffInj Z x).1 hZImpl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(c.rangeIff10 _).1 ⟨x,rfl⟩,(c.iffInj Z x).2 hx.2⟩
/-- 由backE推得smulGram -/
theorem smulGram {ζ:Ultralimits.BotCases c.W' n} {κ κ₁:ℝ} {l:ℝ≥0} (h:Ultralimits.SmOnePt ζ κ κ₁ l) :
    Ultralimits.SmOnePt (backA c ζ) κ κ₁ l where
  add E a b hE:= by rw [backE,backE,backE,h.add E a b hE,c.coneMatEq]
  smul E t a hE:= by rw [backE,backE,h.smul E t a hE,c.isoEqEq]
  gram E a b hE:= by rw [backE,backE,(c.isoEqEq2 _ _).1,h.gram E a b hE]
  sub E i a hE h0:= by rw [backE,backE,h.sub E i a hE h0]
  zMod_5 E a g hE:= by rw [backE,backE, ← c.smLocEq,h.zMod_5 E a g hE]
  mvPDvdEval E a α γ β χ ne hβ hE hl:= by rw [backE,backE,h.mvPDvdEval E a α γ β χ ne hβ hE hl]
  submoduleZMod_22 E Z f a hE hZImpl ha:= by
    rw [backE,backE, ← lab26 c l hZImpl.2.1, ← c.coneMatEq, ← c.coneMatEq,h.submoduleZMod_22 E Z f a hE hZImpl ha]
  mod E E' a hE hEImpl:= by
    rw [backE,backE,c.isoA.dist_eq]
    exact h.mod E E' a hE hEImpl
  submoduleZMod_45 E Z a hE hZImpl:= by
    rw [backE, ← lab26 c 1 (hE.1.evalEqZero hZImpl.2.1),(c.isoEqEq2 _ _).1,h.submoduleZMod_45 E Z a hE hZImpl]
  yMembership E a _:= (c.rangeIff10 _).1 ⟨_,rfl⟩
  prod E Z a b y y' hE hZImpl hy hy':= by
    obtain ⟨x,hx,rfl⟩:= (combPreimage c).1 hy
    obtain ⟨x',hx',rfl⟩:= (combPreimage c).1 hy'
    rw [backE,backE, ← c.coneMatEq, ← c.coneMatEq,c.isoA.dist_eq,c.isoA.dist_eq,
      c.isoA.dist_eq,h.prod E Z a b x x' hE hZImpl hx hx']
  mean E a hE:= by rw [backE,(c.smLocEq2 _).2,h.mean E a hE]
  tail E a A hE:= by
    rw [backE, ← c.smLocEq3,c.isoA.dist_eq,(c.isoEqEq2 _ 0).2]
    exact h.tail E a A hE
/-- 以映射复合构造suppHN -/
private def suppHN {ζ:Ultralimits.BotCases c.W' n} {κ:ℝ} {σ:Type} {j:σ → ℕ} {E:σ × Bool → MSS → ZMod (p^n)}
    (b:SmModules ζ κ j E):SmModules (backA c ζ) κ j E where
  Ω:= b.Ω
  X:= b.X
  φ β:= c.φ.comp (b.φ β)
  logAbs β:= (b.logAbs β).comp c.logAbs
  suppE β β' N N' ne hN hN':= by
    rw [cone21 c (b.logAbs β),cone21 c (b.logAbs β'),(c.isoEqEq2 _ _).1,b.suppE β β' N N' ne hN hN']
  zMod_27 β y i hi:= by rw [cone21 c (b.logAbs β),b.zMod_27 β y i hi,backE]
  pairA β i hi:= by rw [cone21 c (b.logAbs β),b.pairA β i hi,backE]
/-- 推出ValMvP (backA c ζ) κ -/
theorem ValMvP.evalEqZero2 {ζ:Ultralimits.BotCases c.W' n} {κ:ℝ} (h:ValMvP ζ κ):ValMvP (backA c ζ) κ where
  pos:= h.pos
  zeta:= let ⟨κ₁,l,z⟩:= h.zeta; ⟨κ₁,l,smulGram c z⟩
  normal E a hE:= (coneIff2 c.φ (c.logAbs Unit)).2 (h.normal E a hE)
  blocks j E hj hE:= (h.blocks j E hj hE).map (suppHN c)
end APF.PPM
end
end
