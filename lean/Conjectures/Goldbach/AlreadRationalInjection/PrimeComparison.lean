import Conjectures.Goldbach.AlreadRationalRadical.CoprimeHeightBounds

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-11/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
移植自已公开的有理根基证明，沿用其声明并提取所需结论。
-/

/-! 逐层迭代素数处的比较不等式，追踪整数缩放对取值和距离误差的影响。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M79075 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
/-- 把APF.RMA.box化为negShift -/
private theorem addNegRevEq {L:Type*} [CRL L] (u v:L2F L):(APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 用和控制-a^2+δ*a+v*a+δ*v -/
private theorem powBd301 {a v e s k δ:ℝ} (a0:0 ≤ a) (e0:0 ≤ e)
    (e1:e ≤ 1) (mvPA:0 ≤ k) (δ0:0 ≤ δ) (hv2Aux:v^2 = a^2+k^2*e^2+2*(k*s))
    (hcs:s ≤ e*a) :
    -a^2+δ*a+v*a+δ*v ≤ k*s+k^2/2+δ*(2*a+k) := by
  have hvAux:v ≤ a+k*e := by nlinarith [mul_nonneg mvPA e0, mul_le_mul_of_nonneg_left hcs mvPA]
  have castHomIdentity:k*e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Aux:k^2*e^2 ≤ k^2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7:δ*v ≤ δ*(a+k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v-a)]
/-- 用对数控制乘k的积 -/
theorem degLeLog {A:AGG} (d:ArakDeg A) {C J δ X Y:ℝ} {q:Nat.Primes}
    {Λ p:A.X q} {x:A.M.F} {T:A.M.Sub Unit} {R k:ℕ} (hC:d.LogLog C) (hR:1 ≤ R)
    (hk:k ≤ R) (hx:A.IsFinGenerated x) (hxR:BinFm.IntStep x R) (hT:A.StepGen T)
    (hΛ:(A.pl q).intE Λ = 0) (hp:(A.pl q).intE p = 0) (hJA:0 ≤ J) (hδ:0 ≤ δ)
    (hdist:Real.log (q:ℕ)*dist p Λ ≤ J*(radius x.negShift+δ))
    (log154:Real.log (q:ℕ)*(A.pl q).b x Λ+J*cPair x.negShift x.negShift-δ*J*radius x.negShift ≤
      Real.log (q:ℕ)*(A.pl q).b x p)
    (hX: -PrimesStep.log34 d q Λ (APF.RMA.box x ((k:ℝ≥0) • L2F.ofLatEl T)) ≤ X) (hY :
        PrimesStep.log34 d q Λ x ≤ Y) :
    k*PrimesStep.degLog d q p T ≤ X+Y+C*R*Real.log (2*R) +
      J*(k*cPair (L2F.ofLatEl T).negShift x.negShift+(k:ℝ)^2/2+δ*(2*radius x.negShift+k)) := by
  rw [matEqPow] at log154
  set V := (APF.RMA.box x ((k:ℝ≥0) • L2F.ofLatEl T))
  have hIR:BinFm.IntStep ((k:ℝ≥0) • L2F.ofLatEl T) R :=
    ((Ultralimits.InfLeSupIsLat.ceilNonposOne T).smul k).mono (by simpa using hk)
  have prodMulDistribHprod := (PrimesStep.sumBd.succBoxMem A d q p hp).2 C x _ R hC hR hx ((AGG.IsFinGenerated.adjTop
      hT).smul _) hxR hIR
  rw [(PrimesStep.sumBd.succBoxMem A d q p hp).1 T (k:ℝ≥0), NNReal.coe_natCast] at prodMulDistribHprod
  have hlip := (abs_le.1 ((PrimesStep.sumBd.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp:PrimesStep.log34 d q p x = PrimesStep.log34 d q Λ x+Real.log q*((A.pl
      q).b x Λ-(A.pl q).b x p) := by
    unfold PrimesStep.log34; ring
  have e1:radius (L2F.ofLatEl T).negShift ≤ 1 := by
    simpa using FromColsSubTh.rBd2 (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T)
  have hv2Aux:radius V.negShift^2 = radius x.negShift^2+(k:ℝ)^2*radius (L2F.ofLatEl T).negShift^2 +
      2*((k:ℝ)*cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [← addNegRevEq, L2F.eqNeSimpEq, powEqMat, val3, matE2, matE x.negShift,
      NNReal.coe_natCast, mul_pow]
  have hcs:cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius (L2F.ofLatEl T).negShift*radius x.negShift :=
    (le_abs_self _).trans (matLeMul _ _)
  have key := mul_le_mul_of_nonneg_left (powBd301 (valNN _)
    (valNN _) e1 (Nat.cast_nonneg k) hδ hv2Aux hcs) hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hdist (valNN V.negShift)
  linarith
/-- 逐点求A.toGsGeo.actFil的值 -/
private theorem expBdEq5 {A:AGG} (g:sgEquiv) (T:A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (PrimesStep.sub99 A g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [PrimesStep.sub99]
/-- 将A.toGsGeo.actFil化为negShift -/
private theorem natAbsEq2 {A:AGG} (g:sgEquiv) (y:A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  change A.toGsGeo.actFil g (y.shift (-y.mom1)) =
    (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]
/-- 将sub99值化为S -/
private theorem sE38 {A:AGG} (g:sgEquiv) (S:A.M.Sub Unit) :
    PrimesStep.sub99 A g (PrimesStep.sub99 A g⁻¹ S) = S := by
  simp only [PrimesStep.sub99]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]
/-- 用和控制PrimesStep.log60 -/
theorem logLeLevel {A:AGG} (d:ArakDeg A) {J c toFunFinsupp eL eg:ℝ} {q:Nat.Primes}
    {Λ p:A.X q} {g:sgEquiv} {x x':A.M.F} {S K:A.M.Sub Unit} (hS:A.StepGen S) (hK:A.StepGen K)
    (hp:(A.pl q).intE p = 0) (hJA:0 ≤ J) (hSK:(S ⊔ K) ⊓ x.step c ≤ K) (hSLeStep:S ≤ x'.step 0)
    (hU: ∀ T, T = S ⊔ K ∨ T = S ⊓ K → PrimesStep.degLog d q p T ≤ J*cPair (L2F.ofLatEl T).negShift x.negShift
        + toFunFinsupp)
    (hL: ∀ T, PrimesStep.degLog d q Λ T+J*cPair (L2F.ofLatEl T).negShift x.negShift-eL ≤
        PrimesStep.degLog d q p T)
    (hg:Real.log (q:ℕ)*dist (g • p) p ≤ eg) :
    PrimesStep.log60 A q S K ≤ J*c*RLat.rel S K-PrimesStep.degLog d q (g • Λ) S -
        PrimesStep.degLog d q Λ K+4+2*toFunFinsupp +
      2*eL+eg+J*(dist (g • x) x+2*dist x x') := by
  have hm:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have ext4 := sE38 g S
  have hS':A.StepGen (PrimesStep.sub99 A g⁻¹ S) := hS.arActA g⁻¹
  have hsup := (PrimesStep.sumBd.primes12 A d q p S K hS hK).2
  have hEval3 := (PrimesStep.sumBd.evalE25 A d q g p).2.1 _ hS'
  have hEval2 := (PrimesStep.sumBd.evalE25 A d q g Λ).2.1 _ hS'
  rw [ext4] at hEval3 hEval2
  have hgp:(A.pl q).intE (g • p) = 0 := by rw [(A.intE3 q g p).1]; exact hp
  have t2 := (abs_le.1 ((PrimesStep.sumBd.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T:A.M.Sub Unit):cPair (L2F.ofLatEl T).negShift x.negShift = cPair (L2F.ofLatEl T) x-val T*x.mom1 := by
    rw [L2F.matE23 hm, L2F.matIdEq]
  have eSA:cPair (L2F.ofLatEl (PrimesStep.sub99 A g⁻¹ S)).negShift x.negShift = cPair (L2F.ofLatEl S) (g • x)-val S
      * x.mom1 := by
    rw [← A.toGsGeo.mat34 g, natAbsEq2, natAbsEq2, expBdEq5, ext4, L2F.matE23 hm, L2F.matIdEq,
      A.toGsGeo.sgMatEq]
    rfl
  have existsDerivation_6 := L2F.matLeMul2 (le_sup_right:K ≤ S ⊔ K) hSK
  have matrixMembership_6 := L2F.mulLeMat2 (inf_le_left:S ⊓ K ≤ S) hSLeStep
  have n1 := matLeDist (L2F.ofLatEl S) x' x
  have n2A := matLeDist (L2F.ofLatEl (S ⊓ K)) x x'
  have toNNRealSubm := matLeDist (L2F.ofLatEl S) x (g • x)
  have b1A := APF.ResGeo.ExpectConst.oneBd3 hm S
  have b2A := APF.ResGeo.ExpectConst.oneBd3 hm (S ⊓ K)
  have d1:radius (L2F.ofLatEl S)*dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have d2:radius (L2F.ofLatEl (S ⊓ K))*dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2A
  have d3:radius (L2F.ofLatEl S)*dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have hmodAux:val (S ⊔ K)*x.mom1+val (S ⊓ K)*x.mom1 = val S*x.mom1+val K*x.mom1 := by
    rw [← add_mul, ← add_mul, RLat.val_sup_add_val_inf]
  have hB:cPair (L2F.ofLatEl (S ⊔ K)).negShift x.negShift+cPair (L2F.ofLatEl (S ⊓ K)).negShift x.negShift -
      cPair (L2F.ofLatEl K).negShift x.negShift-cPair (L2F.ofLatEl (PrimesStep.sub99 A g⁻¹ S)).negShift x.negShift ≤
      c*RLat.rel S K+(dist (g • x) x+2*dist x x') := by
    rw [e1, e1, e1, eSA, RLat.relEqSub2 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB hJA, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (PrimesStep.sub99 A g⁻¹ S)]
end ExpBd.PrLevels
end
end

/- P.M90801 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open Function
section Extend
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {σ σ':Type} [Fintype σ] [Fintype σ']
/-- 由extend_apply'推得extendEqSum4 -/
private theorem extendEqSum4 {f:σ → σ'} (hf:Injective f) (g:σ → ℝ≥0)
    (F:σ' → ℝ): ∑ x, ((extend f g 0 x:ℝ≥0):ℝ)*F x = ∑ p, (g p:ℝ)*F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]
/-- 将extIff2展开为二重和 -/
private theorem extendEqSum3 [DecidableEq σ'] (S:PrLog d n) {f:σ → σ'} (hf:Injective
    f)
    (w:σ × Fin n → ℝ≥0) (b:σ' × Fin n → ℝ) :
    SADifferentiable.extIff2 S (fun x => ((extend (Prod.map f id) w 0 x:ℝ≥0):ℝ)) b =
      ∑ p, (w p:ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y*b y := by
  simp_rw [SADifferentiable.extIff2, mul_assoc, ← Finset.mul_sum]
  exact extendEqSum4 (hf.prodMap injective_id) w _
/-- 逐项证映射保持extIffA -/
private theorem extend8 [DecidableEq σ] [DecidableEq σ'] (S:PrLog d n) {f:σ → σ'}
    (hf:Injective f) (w:σ × Fin n → ℝ≥0) :
    SADifferentiable.extIffA S (extend (Prod.map f id) w 0) 0 = SADifferentiable.extIffA S w 0 := by
  simp only [SADifferentiable.extIffA, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [extendEqSum3 S hf, SADifferentiable.extIff2]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (cardEqT σ' n S.κ _ _), extendEqSum4 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring
end Extend
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐项，将K.logHtRk2展开为求和 -/
private theorem levelE3 {σ:Type} [Fintype σ] (z:σ → ℝ)
    (a:σ × Fin n → ℝ≥0) :
    K.logHtRk2 z a = ∑ p, (a p:ℝ)*(((p.2:ℕ)+1)*K.level.κ*z p.1) := by
  simp only [LevelLevel.logHtRk2, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 4096 in
/-- 用积控制乘m的积 -/
private theorem levelLeLam6 (h:K.AddLevel) {m z:ℝ} (hm:m ≤ K.Q)
    (hz0Aux:0 ≤ z) (hz:z ≤ 5/2*(K.J/(K.Q:ℝ)^12)) :
    m*K.level.κ*z ≤ K.levelLam^2*(K.J/(K.Q:ℝ)^11) := by
  have hValueNonneg_22 := K.level.hValueNonneg_3
  have hκ:K.level.κ ≤ 2/5*K.levelLam^2 := h.toFunToLex.2.1.trans h.toFunToLex.2.2
  have hQ := h.starPos
  calc m*K.level.κ*z
      ≤ K.Q*(2/5*K.levelLam^2)*(5/2*(K.J/(K.Q:ℝ)^12)) := by gcongr
    _ = K.levelLam^2*((K.Q:ℝ)^1*(K.J/(K.Q:ℝ)^12)) := by ring
    _ = _ := by rw [h.pow64 K.J (a := 1) (i := 11) (j := 12) rfl]
set_option maxRecDepth 4096 in
/-- 分类时用和式控制积 -/
private theorem depBd25 (h:K.AddLevel) (hs:DepCardDep K dep τ) {ℓ:ℝ}
    (hℓ:K.level2-K.J/(K.Q:ℝ)^60 ≤ ℓ) (s t:InrD dep → ℝ≥0) (p:mat2 dep × Fin n) :
    (G.wt dep s t p:ℝ)*(((p.2:ℕ)+1)*K.level.κ*dep35 K dep (matDep6 K dep τ p.1)) ≤
      ℓ*((G.wt dep s t p:ℝ) * ∑ y, cardEqT (DepCarrierCarrier K dep) n K.level.κ
          (Prod.map (matDep6 K dep τ) id p) y*(dep32 K dep τ y:ℝ)) +
        (G.wt dep s t p:ℝ)*(K.levelLam^2*(K.J/(K.Q:ℝ)^11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, cardEqT (DepCarrierCarrier K dep) n K.level.κ
    (Prod.map (matDep6 K dep τ) id ((β, b), j)) y*(dep32 K dep τ y:ℝ)
  have hκ := K.level.hValueNonneg_3
  have hJA := h.valPos3.le
  have transvection6: ∀ x y, 0 ≤ cardEqT (DepCarrierCarrier K dep) n K.level.κ x y := fun x y => by
    unfold cardEqT; split_ifs <;> positivity
  have hS:0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (transvection6 _ _) (dep32 K dep τ y).2
  have hL:K.J/(K.Q:ℝ)^60 ≤ K.level2 :=
    div_le_div_of_nonneg_left hJA (h.powBd3 13) (h.powBd81 (by norm_num))
  have hValueNonneg_25:0 ≤ ℓ := by linarith
  by_cases hj:(j:ℕ) = G.InrD.matDep β
  swap
  · simp [G.wt, hj]
  suffices key:(((j:ℕ):ℝ)+1)*K.level.κ*dep35 K dep (matDep6 K dep τ (β, b)) ≤
      ℓ*S+K.levelLam^2*(K.J/(K.Q:ℝ)^11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm:((j:ℕ):ℝ)+1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.addPosLe2
  obtain ⟨hClBallMem, hP0, poly119, hPolyGtMap, hW⟩ := h.powLeLog
  cases b with
  | true =>
    have hc := levelLeLam6 h hm hClBallMem (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg hValueNonneg_25 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := oneLePow4 hs (G.InrD.submatId β)
    have hr':(dep29 K τ (G.InrD.submatId β):ℝ) ≤ (K.Q:ℝ)^13+1 := by exact_mod_cast hr
    set r:ℝ := (dep29 K τ (G.InrD.submatId β):ℝ)
    have hr0:0 ≤ r := Nat.cast_nonneg _
    have htermA:(((j:ℕ):ℝ)+1)*K.level.κ*r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (transvection6 _ y)
        (dep32 K dep τ y).2) (Finset.mem_univ (matDep6 K dep τ (β, false), j)))
      simp [depEqDep2 hs, cardEqT, arFm8, hj, r]
    have hz:K.real22+r*(K.J/(K.Q:ℝ)^60) ≤ 5/2*(K.J/(K.Q:ℝ)^12) := by
      have hr2Aux:r ≤ 2*(K.Q:ℝ)^13 := by
        linarith [h.powBd51 13]
      have hPowEqIterateSuccApply_2:r*(K.J/(K.Q:ℝ)^60) ≤ 2*(K.J/(K.Q:ℝ)^47) := by
        rw [← h.pow64 K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (h.powBd3 60).le)
      linarith [h.powBd113 hJA (i := 12) (j := 47) (by norm_num)]
    have hAlgMap40:0 ≤ K.real22 := by linarith [div_nonneg hJA (h.powBd3 12).le]
    have hc := levelLeLam6 h hm (by positivity) hz
    have hMulLeMul2 := mul_le_mul hℓ htermA (by positivity) hValueNonneg_25
    rw [show dep35 K dep (matDep6 K dep τ (β, false)) = K.real22+r*K.level2 from
      depEqAdd β hr]
    nlinarith
/-- 选取a满足有界条件 -/
theorem levelE (h:K.AddLevel) (hs:DepCardDep K dep τ) (N:ℕ)
    (s t:InrD dep → ℝ≥0) (ℓ:ℝ) (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ:K.level2-K.J/(K.Q:ℝ)^60 ≤ ℓ) :
    ∃ a:DepCarrierCarrier K dep × Fin n → ℝ≥0,
      (∀ α j, a (matDep6 K dep τ α, j) = ((N:ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (matDep6 K dep τ) → a x = 0) ∧
      SADifferentiable.extIffA K.level a 0 ≤ N*(K.Q*K.levelLam) ∧
      N*(K.logHtRk2 (dep35 K dep ∘ matDep6 K dep τ) (G.wt dep s t) -
          2*K.logRk3 10*K.levelLam*K.J) ≤
        ℓ*SADifferentiable.extIff2 K.level
            (fun x => (a x:ℝ)) fun x => (dep32 K dep τ x:ℝ) := by
  have hf := injDep hs
  obtain ⟨hgd, hsum⟩ := depLeLam h hs N s t hst
  refine ⟨extend (Prod.map (matDep6 K dep τ) id) ((N:ℝ≥0) • G.wt dep s t)
    (0:DepCarrierCarrier K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [extend8 K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.starPos h.levelLamPos]
  · rw [extendEqSum3 K.level hf, levelE3]
    have hc:K.levelLam^2*(K.J/(K.Q:ℝ)^11)*(2*K.Q) =
        2*K.logRk3 10*K.levelLam*K.J := by
      have := h.starPos.ne'
      rw [K.logEqLam]
      field_simp
    have hle := Finset.sum_le_sum fun p (_:p ∈ Finset.univ) => depBd25 h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have hENNRealGt := mul_le_mul_of_nonneg_left hsum (by have := h.valPos3; positivity :
      0 ≤ K.levelLam^2*(K.J/(K.Q:ℝ)^11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left hENNRealGt N.cast_nonneg]
end ExpBd.PrLevels
end
end

/- P.M92248 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic Arithmetic.E
open Arithmetic.G (InrD)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
/-- 用积定义evalNe3 -/
def evalNe3 {ι V:Type} (q:ℕ) (PrimrecConstCondition:ι → ℕ) (y:V → ι → ℤ) (e:V → ι → ℕ) (v:V) :
    ι → ℤ :=
  fun l => y v l*(q:ℤ)^(PrimrecConstCondition l-e v l)
/-- 化简得l.length≤(l.map f).sum -/
private theorem sumBd81 {β:Type*} (f:β → ℕ) (l:List β) (hf: ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf
/-- 验证积满足DepCardDep -/
theorem depEqMul {A:AGG} {d:ArakDeg A} {T:Arithmetic.FinRules} {K:LevelLevel d
    T.n}
    {s:PPM.UFRep} {m:ℕ} (hyp:DepSmall.ArVal T s m) (hQ:K.Q = 100*m^3) :
    DepCardDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g*s.N ∧ f.g*s.N ≤ K.Q := by
  have hk := hyp.valueAux2.card
  have hm:0 < m := hk.2.2.trans_le hyp.submoduleMatrixBound
  have hmm:m*m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m*m) hm]
  have hLog18:T.k ≤ K.Q := hyp.submoduleMatrixBound.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.valueAux2.dep, hyp.oneBd60, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (InrD T.dep) ≤ Fintype.card T.ι*T.n :=
          DepSmall.cardBd46 T.dep T.n fun l => (hyp.valueAux2.dep l).2
      _ ≤ m*m := Nat.mul_le_mul (hk.1.trans hyp.submoduleMatrixBound) (hk.2.1.trans hyp.submoduleMatrixBound)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => saMvP2 (r.K T.o)).sum :=
          sumBd81 _ _ fun r _ => oneBd17 _
      _ ≤ T.k := hyp.valueAux2.size
      _ ≤ K.Q := hLog18
  · have hrule := hyp.valueAux2.rule r hr
    have hK := hrule.2.1
    unfold SmRules.K at hK
    rw [sm6.forAllD] at hK
    have hc:(IhCases.c r.ω r.γ:Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      ((sm6.atomIff _ _).1 hK.1).1
    have hS:(IhCases.t r.z r.T r.θ:Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      (sm6.atomIff _ _).1 (by simpa only [SmRules.S] using hrule.1)
    simp only [IhCases.SrLam] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBd := hrule.2.2 f hf
    have ht:(IhCases.t T.o {f.ϖ} (f.g+r.θ):Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      ((DepSmall.ruleUnfold2 T hyp.valueAux2 r hr).2 f hf).2
    simp only [IhCases.SrLam] at ht
    have hPow180:(T.k:ℝ) ≤ K.Q := by exact_mod_cast hLog18
    refine ⟨hOverBd.1, mul_nonneg hOverBd.2 s.valPos7.le, ?_⟩
    calc f.g*s.N ≤ f.g*1 := mul_le_mul_of_nonneg_left hyp.expBd3 hOverBd.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]
/-- 由intHt推得evalNeEqSmall -/
theorem evalNeEqSmall {A:AGG} {d:ArakDeg A} (T:Arithmetic.FinRules) {K:LevelLevel d T.n}
    (a:DepPrimesDep K T.dep T.τ) (Q':ℕ) (y:T.V → T.ι → ℤ) (e:T.V → T.ι → ℕ)
    (h:K.AddLevel) (hQ':K.Q^12 ≤ Q') (hvAux:AdmRules T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.natural13 l) ∧ (∀ v, a.NatAbsMin (evalNe3 a.q a.natural13 y e v)) ∧
      evalNe3 a.q a.natural13 y e T.o = 0 ∧
      ∀ v ∈ T.small, Exp19 K a.q a.natural13 (evalNe3 a.q a.natural13 y e v) := by
  set q:ℝ := ((a.q:ℕ):ℝ)
  set c:ℝ := Real.exp (K.J/(K.Q:ℝ)^12)
  have hq:1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have hq0Aux:0 < q := one_pos.trans hq
  have hQR:(K.Q:ℝ)^12 ≤ Q' := by exact_mod_cast hQ'
  have hPoly5:(0:ℝ) < Q' := (h.powBd3 12).trans_le hQR
  have hy: ∀ v l, |(y v l:ℝ)| ≤ q^e v l*c := by
    intro v l
    have h1:Arithmetic.intHt (y v l)-e v l*Real.log q ≤ K.J/Q' := by
      rw [le_div_iff₀ hPoly5]
      linarith [(hvAux.adm v l).2]
    have h2:K.J/Q' ≤ K.J/(K.Q:ℝ)^12 :=
      div_le_div_of_nonneg_left h.valPos3.le (h.powBd3 12) hQR
    calc |(y v l:ℝ)| ≤ max 1 |(y v l:ℝ)| := le_max_right _ _
      _ = Real.exp (Arithmetic.intHt (y v l)) := by
          rw [Arithmetic.intHt, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l*Real.log q+K.J/(K.Q:ℝ)^12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q^e v l*c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Aux]
  have he: ∀ v l, e v l ≤ a.natural13 l := by
    intro v l
    have h1:(e v l:ℝ)*Real.log q ≤ (T.τ l-1/(T.k:ℝ))*K.J := (hvAux.adm v l).1
    have h2:(T.τ l:ℝ)*K.J ≤ a.natural13 l*Real.log q := (a.hMulLeLog_3 l).1
    have hk:0 ≤ 1/(T.k:ℝ)*K.J := mul_nonneg (by positivity) h.valPos3.le
    have h3:(e v l:ℝ)*Real.log q ≤ a.natural13 l*Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [evalNe3, hvAux.zero], fun v hs => ?_⟩
  · calc |((evalNe3 a.q a.natural13 y e v l:ℤ):ℝ)|
        = |(y v l:ℝ)| * q^(a.natural13 l-e v l) := by
          simp [evalNe3, q, abs_mul]
      _ ≤ q^e v l*c*q^(a.natural13 l-e v l) := by gcongr; exact hy v l
      _ = q^a.natural13 l*c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0:e v = 0 := hvAux.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [evalNe3, h0]⟩
end ExpBd.PrLevels
end
end

/- P.M54083 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
section
variable {A:AGG} {q:Nat.Primes} {σ:Type} [Fintype σ] {Z:σ → ExpBd.sm63} {pt:A.X q}
/-- 化简得SgDist Z pt id 0 0 -/
theorem explBds82:SgDist Z pt id 0 0 :=
  ⟨1, (by simp [ExpBd.ExpBdH, ResGeo.eventProb]:ExpBdH Z Z 0), by simp⟩
/-- 推出SgDist Z pt φ p' δ' -/
theorem SgDist.mono {φ:(σ → ℤ) → σ → ℤ} {p δ p' δ':ℝ}
    (hφ:SgDist Z pt φ p δ) (hp:p ≤ p') (hδ:δ ≤ δ'):SgDist Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩
/-- 用zSmH推出SgDist -/
theorem SgDist.comp (hZImpl: ∀ α, Loc (Z α)) {φ φ':(σ → ℤ) → σ → ℤ} {p δ p' δ':ℝ}
    (hφ:SgDist Z pt φ p δ) (hφ':SgDist Z pt φ' p' δ') :
    SgDist Z pt (φ' ∘ φ) (p+p') (δ+δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g*g', ?_, ?_⟩
  · have hloc: ∀ β, Loc (sm211 φ' Z β) := fun β =>
      (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ' v β
    rw [expBd63, add_comm]
    exact zSmH _ _ _ _ _ (smLeEqLe _ _ _ g (fun α => (hZImpl α).locA g') hloc hg')
      (sm11 _ _ _ hg fun β v => φ' v β)
  · calc dist ((g*g') • pt) pt ≤ dist (g • g' • pt) (g • pt)+dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ+δ' := by rw [dist_smul]; linarith
/-- 线性组合传递SgDist条件 -/
theorem SgDist.isTranscendenceBasisA {φ:(σ → ℤ) → σ → ℤ} {p δ:ℝ} (pt':A.X q)
    (hφ:SgDist Z pt φ p δ):SgDist Z pt' φ p (δ+2*dist pt pt') := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt)+dist (g • pt) pt+dist pt pt' :=
        dist_triangle4 _ _ _ _
    _ ≤ δ+2*dist pt pt' := by rw [dist_smul, dist_comm pt']; linarith
end
section
variable {A:AGG}
set_option maxRecDepth 4096 in
/-- 用m*dist x y控制距离 -/
private theorem distBd98 (q:Nat.Primes) (m:ℕ) (x y:A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m:ℝ≥0) • x)) ((A.pl q).isUnitIffEval ((m:ℝ≥0) • y)) ≤ m*dist x y := by
  refine ((A.pl q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.pl q).totalRank_eq_one x y) (Nat.cast_nonneg m)
set_option maxRecDepth 4096 in
/-- 用4*e控制距离 -/
private theorem distLeMul26 {k:ℕ} (hk:1 ≤ k) {e:ℝ} (he:1 ≤ e) {x z:A.M.F}
    (h:dist ((k:ℝ≥0) • x) z ≤ k*e+k*(2*e)+1) :
    dist x ((k:ℝ≥0)⁻¹ • z) ≤ 4*e := by
  have hk':(k:ℝ≥0) ≠ 0 := by positivity
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith:(0:ℝ) ≤ k)]
end
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
set_option maxRecDepth 4096 in
/-- 由exp_nat_mul推得levelLog -/
theorem BaseMap.levelLog (h:K.BaseMap) {σ:Type} [Fintype σ]
    [DecidableEq σ] {Z:σ → ExpBd.sm63} {z:σ → ℝ} {α γ:σ} {a:σ × Fin n → ℝ≥0}
    {y:A.M.F}
    (hc:K.FacCompletion Z z α γ a y) :
    K.level.PrimesCard2 K.μ fun q => ∀ m:ℕ, m*Real.log (q:ℕ)+z γ+K.real15 ≤ z α →
      m*Real.log (q:ℕ) ≤ K.J → SgDist (A := A) (q := q) Z
        ((A.pl q).isUnitIffEval ((m:ℝ≥0) • y)) (fun v => Function.update v α (v α+((q:ℕ):ℤ)^m*v γ))
        (K.π/(K.Q:ℝ)^20) (m*K.logRk3 59) := by
  have hb := h.level4
  obtain ⟨f, hf, B, hB, hstepA⟩ := h.level9 Z z α γ a y hc
  refine ⟨B, hB, fun q hqW coeffA55 m hMatBd hJA => ?_⟩
  have hstepA := hstepA q hqW coeffA55 m
  have hq:(1:ℝ) < ((q:ℕ):ℝ) := by exact_mod_cast q.2.one_lt
  have hPowEqExp_3:(((q:ℕ)^m:ℕ):ℝ) = Real.exp (m*Real.log (q:ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u:ℕ := (q:ℕ)^m with hu
  have finsuppSingle_53:2 * |((u:ℤ):ℝ)| * Real.exp (z γ-z α) ≤ K.π/(K.Q:ℝ)^20 := by
    have h1: |((u:ℤ):ℝ)| * Real.exp (z γ-z α) ≤ Real.exp (-K.real15) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowEqExp_3, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2:Real.exp (-K.real15) ≤ K.π/(K.Q:ℝ)^60 := by
      rw [le_div_iff₀ (hb.powBd3 60), mul_comm]
      exact hb.arithmeticOrder.2.1
    have h3 := hb.powBd113 hb.arithmeticOrder.1.le (show 20 < 60 by norm_num)
    have h4:0 ≤ K.π/(K.Q:ℝ)^60 := div_nonneg hb.arithmeticOrder.1.le (hb.powBd3 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := hZAddBd Z (sm131 Z α γ 1 (u:ℤ))
    z 0 _ hc.hElimGt
    (keySingletonIff Z z 0 hc.hElimGt α γ hc.ne (u:ℤ))
  have oneInfty2:ExpBd.ExpBdH (sm91 g Z) (sm131 Z α γ 1 (u:ℤ)) (K.π/(K.Q:ℝ)^20) :=
    le_trans hg (by linarith)
  have hSmEqBy23:ExpBd.ExpBdH (sm91 g Z) (sm131 Z α γ 1 (u:ℤ)) K.π :=
    le_trans oneInfty2 (div_le_self hb.arithmeticOrder.1.le (hb.powBd51 20))
  have happ:sm211 (fun v => Function.update v α (v α+((q:ℕ):ℤ)^m*v γ)) Z =
      sm131 Z α γ 1 (u:ℤ) := by
    funext β ω
    by_cases hβ:β = α
    · subst hβ
      simp [sm211, sm131, hu]
    · simp [sm211, sm131, hβ]
  refine ⟨g, happ ▸ oneInfty2, ?_⟩
  have hk1Aux:1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1:1 ≤ K.logRk3 60 := hb.oneLeLogRk le_rfl
  have finInfLe := level3 hb (Z' := sm131 Z α γ 1 (u:ℤ)) g hc.hElimGt hc.facBd hc.card
  have hcc:1+2 ≤ K.Q^59 :=
    le_trans (by norm_num) (hb.powBd56 (show 0 < 59 by norm_num))
  have hy := LevelH.levelGeMul hb hc.cardGt2 hc.rep
  have hSm64:sm131 Z α γ 1 ((0:ℕ):ℤ) = Z := by simp [sm131]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [hSm64] at h0
  have d0 := LevelH.distLevel hb finInfLe.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have A0A:dist y ((K.k:ℝ≥0)⁻¹ • f 0) ≤ 4*K.logRk3 60 :=
    distLeMul26 hk1Aux he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy:K.LevelH (sm131 Z α γ 1 (u:ℤ)) ((K.k:ℝ≥0) • a) (g • ((K.k:ℝ≥0) • y))
      (K.k*K.logRk3 60) 99 1 :=
    LevelH.valEMem hb hSmEqBy23 (LevelH.smul hb g hc.hElimGt.1 hy)
  have hU := hf u (by rw [hPowEqExp_3]; exact Real.exp_le_exp.2 hJA)
  have d1 := LevelH.distLevel hb (finInfLe.2.2 hSmEqBy23) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm:g • ((K.k:ℝ≥0) • y) = (K.k:ℝ≥0) • (g • y) := A.sgAbsEq g _ y
  have A1:dist (g • y) ((K.k:ℝ≥0)⁻¹ • f u) ≤ 4*K.logRk3 60 :=
    distLeMul26 hk1Aux he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have hnuAux:g • (A.pl q).isUnitIffEval ((m:ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m:ℝ≥0) • (g • y)) := by
    rw [← (A.placeEq q g ((m:ℝ≥0) • y) 0 ((A.pl q).isUnitIffEval 0)).1]
    exact congrArg _ (A.sgAbsEq g _ y)
  have e1 := (distBd98 q m (g • y) ((K.k:ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3A := (distBd98 q m y ((K.k:ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left A0A (Nat.cast_nonneg m))
  rw [dist_comm] at e3A hstepA
  have hMulLeNonnegLeft5 := mul_le_mul_of_nonneg_left (hb.logRkBd (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme:0 ≤ (m:ℝ)*K.logRk3 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.logRkPos 60).le
  rw [hnuAux]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).isUnitIffEval ((m:ℝ≥0) • (K.k:ℝ≥0)⁻¹ • f u))
        ((A.pl q).isUnitIffEval ((m:ℝ≥0) • (K.k:ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m*(4*K.logRk3 60)+m*K.logRk3 60+m*(4*K.logRk3 60) := by gcongr
    _ ≤ m*K.logRk3 59 := by linarith
end LevelLevel
end ExpBd.PrLevels
end
end

/- P.M78515 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
section Partial
variable (K dep)
/-- 逐分支定义dep54 -/
private def dep54 (u:ℤ) (c:InrD dep → ℕ) (v:DepCarrierCarrier K dep → ℤ) :
    DepCarrierCarrier K dep → ℤ
  | .inl x => if (x.2:ℕ)+1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2:ℕ)+2), u^((x.2:ℕ)+1-k)*v (zGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)
/-- 通过update构造dep77 -/
private def dep77 (u:ℤ) (β:InrD dep) (i:ℕ) (v:DepCarrierCarrier K dep → ℤ) :
    DepCarrierCarrier K dep → ℤ :=
  Function.update v (zGtSub K dep β (i+1)) (v (zGtSub K dep β (i+1))+u*v (zGtSub K dep β i))
variable {K dep}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点得dep54 K dep u 0=id -/
private theorem depEqE (u:ℤ):dep54 K dep u 0 = id := by
  funext v x
  cases x <;> simp [dep54]
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点，把dep54化为univA -/
private theorem depEqUniv2 (u:ℤ) :
    dep54 K dep u (fun β => dep29 K τ (G.InrD.submatId β)) = univA K dep τ u := by
  funext v x
  cases x <;> rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 核对zGtSub与inl相等 -/
private theorem depEqInl3 (β:InrD dep) {i:ℕ} (h:i < K.Q^13+1) :
    zGtSub K dep β (i+1) = .inl (β, ⟨i, h⟩) :=
  depEqInl6 (β, ⟨i, h⟩)
omit [Fintype ι] [DecidableEq ι] in
/-- 将dep54展开为有限和 -/
private theorem depEqRange4 (u:ℤ) (c:InrD dep → ℕ) (v:DepCarrierCarrier K dep → ℤ)
    (β:InrD dep) {i:ℕ} (hi:i ≤ c β) (hQ:i ≤ K.Q^13+1) :
    dep54 K dep u c v (zGtSub K dep β i) =
      ∑ k ∈ Finset.range (i+1), u^(i-k)*v (zGtSub K dep β k) := by
  cases i with
  | zero => simp [dep54, zGtSub]
  | succ j =>
    rw [depEqInl3 β (by omega)]
    simp [dep54, hi]
omit [Fintype ι] in
/-- 逐项，将dep54化为复合 -/
private theorem depEqUpdateTop (u:ℤ) (c:InrD dep → ℕ) (β:InrD dep)
    (hc:c β < K.Q^13+1) :
    dep54 K dep u (c+Pi.single β 1) =
      dep77 K dep u β (c β) ∘ dep54 K dep u c := by
  funext v x
  have hr := depEqInl3 (K := K) β hc
  simp only [Function.comp_apply, dep77]
  by_cases hx:x = zGtSub K dep β (c β+1)
  · subst hx
    rw [Function.update_self, depEqRange4 u c v β le_rfl hc.le, hr]
    simp only [dep54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β+1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β+1-k = c β-k+1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have hcondA:(i':ℕ)+1 ≤ (c+Pi.single β 1:InrD dep → ℕ) β' ↔ (i':ℕ)+1 ≤ c β' := by
        by_cases hb:β' = β
        · subst hb
          have hNeA:(i':ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [dep54, hcondA]
    · rfl
/-- 对N归纳传递SgDist条件 -/
private theorem sumEqDep2 (hs:DepCardDep K dep τ) {q:Nat.Primes}
    {Z:DepCarrierCarrier K dep → sm63} {pt:A.X q} {u:ℤ} {p δ:ℝ} (hZImpl: ∀ α, Loc (Z α))
    (hstepA: ∀ (β:InrD dep) (i:ℕ), i+1 ≤ dep29 K τ (G.InrD.submatId β) →
      SgDist Z pt (dep77 K dep u β i) p δ) (N:ℕ) :
    ∀ c:InrD dep → ℕ, (∀ β, c β ≤ dep29 K τ (G.InrD.submatId β)) → ∑ β, c β = N →
      SgDist Z pt (dep54 K dep u c) (N*p) (N*δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl:c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [depEqE] using explBds82
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩: ∃ β, c β ≠ 0 := by
      by_contra! hallAux
      simp [hallAux] at hsum
    set c₀ := Function.update c β (c β-1)
    have hsplit:c = c₀+Pi.single β 1 := by
      funext β'
      by_cases hb:β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfEqLog: ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have hTopEqBy: ∀ β', c₀ β' ≤ dep29 K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb:β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop:c₀ β+1 ≤ dep29 K τ (G.InrD.submatId β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ:c₀ β < K.Q^13+1 := by
      have := (oneLePow4 hs (G.InrD.submatId β)).2.1
      omega
    have algMap147 := (ih c₀ hTopEqBy hInfEqLog).comp hZImpl (hstepA β (c₀ β) htop)
    rw [← depEqUpdateTop u c₀ β hQ, ← hsplit] at algMap147
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]
end Partial
/-- 用mono推出SgDist -/
theorem univDep3 (h:K.AddLevel) (hs:DepCardDep K dep τ) {q:Nat.Primes}
    {Z:DepCarrierCarrier K dep → sm63} {pt:A.X q} {u:ℤ} {p δ:ℝ} (hZImpl: ∀ α, Loc (Z α))
    (hp:0 ≤ p) (hδ:0 ≤ δ)
    (hstepA: ∀ (β:InrD dep) (i:ℕ), i+1 ≤ dep29 K τ (G.InrD.submatId β) → SgDist Z pt
      (fun v => Function.update v (zGtSub K dep β (i+1))
        (v (zGtSub K dep β (i+1))+u*v (zGtSub K dep β i))) p δ) :
    SgDist Z pt (univA K dep τ u) ((K.Q:ℝ)^15*p) ((K.Q:ℝ)^15*δ) := by
  have hN: ∑ β:InrD dep, dep29 K τ (G.InrD.submatId β) ≤ K.Q^15 :=
    calc ∑ β:InrD dep, dep29 K τ (G.InrD.submatId β) ≤ ∑ _β:InrD dep, (K.Q^13+1) :=
          Finset.sum_le_sum fun β _ => (oneLePow4 hs _).2.1
      _ = Fintype.card (DepCarrier2 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q^15 := (cardBd13 h hs).2.1
  have hN':((∑ β:InrD dep, dep29 K τ (G.InrD.submatId β):ℕ):ℝ) ≤ (K.Q:ℝ)^15 := by
    exact_mod_cast hN
  have algMap147 := sumEqDep2 hs hZImpl hstepA _ _ (fun _ => le_rfl) rfl
  rw [depEqUniv2] at algMap147
  exact algMap147.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)
end ExpBd.PrLevels
end
end

/- P.M38777 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 用m*dist y y'控制距离 -/
private theorem distBd95 (q:Nat.Primes) (m:ℕ) (y y':A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m:ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m:ℝ≥0) • y')) ≤ m*dist y y' := by
  refine ((A.pl q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)
/-- 以乘m的积约束距离 -/
private theorem distBd99 (q:Nat.Primes) (g:sgEquiv) (m:ℕ) (y:A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m:ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m:ℝ≥0) • y)) ≤
      m*dist (g • y) y := by
  rw [← (A.placeEq q g _ y ((A.pl q).isUnitIffEval y)).1, A.toGsGeo.sgAbsEq]
  exact distBd95 q m (g • y) y
/-- 用2*c*(R:ℝ)^2控制对数 -/
private theorem logLePow20 {c:ℝ} (hc:0 ≤ c) {R:ℕ} (hR:1 ≤ R) :
    c*R*Real.log (2*R) ≤ 2*c*(R:ℝ)^2 := by
  have diffExp:Real.log (2*R) ≤ 2*R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c*R*Real.log (2*R) ≤ c*R*(2*R) := by gcongr
    _ = 2*c*(R:ℝ)^2 := by ring
omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 4096 in
/-- 改写证整数运算得1+1≤K.Q^59 -/
private theorem addLePow196 (h:K.AddLevel):1+1 ≤ K.Q^59 := by
  have := h.powBd56 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
set_option maxRecDepth 4096 in
/-- 由单调性得R.UnivDepH q m -/
theorem locNonneg (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    R.UnivDepH q m := by
  have hloc: ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hm:(0:ℝ) ≤ m := Nat.cast_nonneg m
  have hfam := (K.level3 h (Z' := R.Z) 1 R.hElimGt (fun α => (depBd10 h α).2)
    (cardBd13 h hs).1).2.1
  have hc := addLePow196 h
  have hy := (LevelLevel.LevelH.distLevel h hfam R.dep9 R.toPDet.2 (by norm_num) (by norm_num)
    hc).1
  have hd:dist ((A.pl q).isUnitIffEval ((m:ℝ≥0) • R.yp)) (R.iffLinIndepSubm q m) ≤
      m*(7/10*(K.Q:ℝ)^2*K.levelLam+(K.logRk3 60+K.logRk3 60+1)) := by
    refine (distBd95 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, levelLeLam4 h hs]
  have hp:(K.Q:ℝ)^15*(K.π/(K.Q:ℝ)^20) ≤ K.π/4 := by
    rw [h.pow64 K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.powBd37 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num) (by linarith)
  have e1:(K.Q:ℝ)^15*(m*K.logRk3 59) = m*K.logRk3 44 := by
    rw [mul_left_comm, h.logRkE (a := 15) (i := 44) rfl]
  have hQ2Aux := h.powBd37 (i := 0) (j := 2) (by norm_num)
  have hLog13 := h.logRkBd2 (i := 0) (j := 44) (by norm_num)
  have relIdx2 := h.logRkBd2 (i := 0) (j := 60) (by norm_num)
  rw [K.logEqLam2] at hLog13 relIdx2
  have hunit:K.logRk3 44 +
      2*(7/10*(K.Q:ℝ)^2*K.levelLam+(K.logRk3 60+K.logRk3 60+1)) ≤
      2*(K.Q:ℝ)^2*K.levelLam := by
    nlinarith [h.oneLeLevelLam]
  refine ((univDep3 h hs hloc (div_nonneg h.arithmeticOrder.1.le (h.powBd3 20).le)
    (mul_nonneg hm (h.logRkPos 59).le) hg.step).isTranscendenceBasisA (R.iffLinIndepSubm q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]
set_option maxRecDepth 4096 in
/-- 以乘m的积约束距离 -/
theorem distLeRk (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (_hg:Val4 R q m) (g:sgEquiv) (hoff:ExpBdH (sm91 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m) ≤ m*(3*K.logRk3 60) := by
  have elim171:LocMes4 (R.Z ∘ Sum.inl) (dep35 K dep ∘ Sum.inl) 0 :=
    smMes.1 R.Z (dep35 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
  have hfam := (K.level3 h (Z' := R.Z ∘ Sum.inl) 1 elim171 (fun α => (depBd10 h _).2)
    (cardBd13 h hs).2.1).2.1
  have hc := addLePow196 h
  have algMap147 := (R.inlDep.smul h g fun α => R.hElimGt.1 (Sum.inl α)).valEMem h (i := 99) hoff
  have hy := (LevelLevel.LevelH.distLevel h hfam algMap147 R.inlDep (by norm_num) (by norm_num) hc)
  have:dist (g • R.y₀) R.y₀ ≤ 3*K.logRk3 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.oneLeLogRk (i := 60) le_rfl]
  exact (distBd99 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)
set_option maxRecDepth 4096 in
/-- 用dist_nonneg推出LogDist2 -/
theorem levelLevel (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    LogDist2 K q (R.iffLinIndepSubm q m) := by
  have hfam := (K.level3 h (Z' := R.Z) 1 R.hElimGt (fun α => (depBd10 h α).2)
    (cardBd13 h hs).1).2.1
  have hc := addLePow196 h
  have hy := (LevelLevel.LevelH.distLevel h hfam R.dep9 R.dep9 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN:0 ≤ radius R.y₀.negShift := by
    rw [← GeoPlace.dist5 (A.pl q)]
    exact dist_nonneg
  have hlu:m*Real.log (q:ℕ) ≤ K.level2 := by linarith [hg.hi, h.powLeLog.1]
  have hLam6:K.logRk3 73*K.J ≤ (K.Q:ℝ)^8*K.levelLam/2*K.J := by
    have h1 := h.logRkBd2 (i := 0) (j := 73) (by norm_num)
    have h2 := h.powBd37 (i := 0) (j := 8) (by norm_num)
    rw [K.logEqLam2, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.levelLamPos]) h.valPos3.le
  unfold LogDist2 DepDep.iffLinIndepSubm
  rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
  calc Real.log (q:ℕ)*(m*radius R.y₀.negShift) = (m*Real.log (q:ℕ))*radius R.y₀.negShift := by ring
    _ ≤ K.level2*(SADifferentiable.extIffA K.level (dep32 K dep τ) 0+K.logRk3                                60) :=
        by
        gcongr
        · exact h.valPos36.le
        · linarith [(abs_le.1 hy).2]
    _ = K.level2*SADifferentiable.extIffA K.level (dep32 K dep τ) 0+K.logRk3                                 73 *
        K.J := by
        rw [mul_add, K.logRk2]
    _ ≤ (K.Q:ℝ)^8*K.levelLam*K.J := by
        linarith [levelLeLam2 h hs]
set_option maxRecDepth 4096 in
/-- 由smul_inv_smul推得val5 -/
theorem val5 (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    DependsRenaming.NumRed K.level R.I (fun y => -PrimesStep.log34 d q (R.iffLinIndepSubm q m) y)
      ((K.Q:ℝ)^8*K.levelLam*K.J) (K.logRk3 60*K.J) (K.J/(K.Q:ℝ)^60) := by
  have hvol:(A.pl q).intE (R.iffLinIndepSubm q m) = 0 := ((A.pl q).intgIdL _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (PrimesStep.sumBd.succBoxMem A d q (R.iffLinIndepSubm q m) hvol).2 K.level.rootAck y z
      K.level.dimCond K.level.rkRkPos2.box
      K.level.hOneLeDim hy.1 hz.1 hy.2.1 hz.2.1
    have := logLePow20 K.level.rkRkPos2.nonneg K.level.hOneLeDim
    linarith [h.powLeAdd]
  · obtain ⟨I', hdisj, hEval4⟩ := hg'
    have edge6:ExpBdH (sm91 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show sm91 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => ResGeo.Renaming.zId2 hEval4 hdisj.symm (R.dependsOnInl x)]
      exact (show ExpBdH (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [ExpBdH, ResGeo.eventProb]).trans
        h.arithmeticOrder.1.le
    have hd := hg.distLeRk h hs g edge6
    have e1 := (PrimesStep.sumBd.evalE25 A d q g (g⁻¹ • R.iffLinIndepSubm q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (PrimesStep.sumBd.lipschitz A d q (g⁻¹ • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m)
      ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist:dist (g⁻¹ • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m) =
        dist (g • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn:0 ≤ radius y.negShift := dist_nonneg
    have hMBound:3*(m*Real.log ((q:ℕ):ℝ)) ≤ K.J := by
      have := h.powBd37 (i := 0) (j := 13) (by norm_num)
      have := h.pow81
      nlinarith [hg.hi, h.powLeLog.1, h.valPos36]
    have hstepA:Real.log ((q:ℕ):ℝ)*(radius y.negShift*dist (g⁻¹ • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m))
        ≤ K.logRk3 60*K.J*radius y.negShift := by
      rw [hdist]
      calc Real.log ((q:ℕ):ℝ)*(radius y.negShift*dist (g • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m))
          ≤ Real.log ((q:ℕ):ℝ)*(radius y.negShift*(m*(3*K.logRk3 60))) := by gcongr
        _ = K.logRk3 60*radius y.negShift*(3*(m*Real.log ((q:ℕ):ℝ))) := by ring
        _ ≤ K.logRk3 60*radius y.negShift*K.J := by
          gcongr
          exact mul_nonneg (h.logRkPos 60).le hn
        _ = K.logRk3 60*K.J*radius y.negShift := by ring
    change -PrimesStep.log34 d q (R.iffLinIndepSubm q m) y-K.logRk3 60*K.J*radius y.negShift ≤
      -PrimesStep.log34 d q (R.iffLinIndepSubm q m) (A.toGsGeo.actFil g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -PrimesStep.log34 d q (R.iffLinIndepSubm q m) y
        ≤ Real.log ((q:ℕ):ℝ)*dist (R.iffLinIndepSubm q m) L2Pt.o*radius y.negShift :=
          (PrimesStep.sumBd.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q:ℝ)^8*K.levelLam*K.J*radius y.negShift :=
          mul_le_mul_of_nonneg_right (hg.levelLevel h hs) dist_nonneg
end Val4
end ExpBd.PrLevels
end
end

/- P.M17789 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 改写得LocMes4 V w 0 -/
private theorem leOfEq {β:Type} [Fintype β] {V:β → sm63} {w:β → ℝ}
    {I:Finset MAI} (h:DependsMes2 V w I):LocMes4 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
set_option maxRecDepth 4096 in
/-- 用K.level2控制和 -/
private theorem LevelLevel.AddLevel.levelBd2 (hK:K.AddLevel) :
    K.real15+K.level.real18 ≤ K.level2 := by
  have h1 := hK.powLeLog.2.2.1
  have h2 := hK.powBd113 hK.valPos3.le (show 13 < 60 by norm_num)
  have h3:0 ≤ K.J/(K.Q:ℝ)^60 := div_nonneg hK.valPos3.le (hK.powBd3 60).le
  unfold LevelLevel.level2
  linarith
/-- 反证证DepDep非空 -/
theorem LevelLevel.BaseMap.depA89 (h:K.BaseMap)
    (hs:DepCardDep K dep τ):Nonempty (DepDep K dep τ) := by
  have hN := h.level4
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := disjointH (∅ : Finset MAI) (dep35 K dep ∘ Sum.inl)
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := disjointH I₁ (dep35 K dep ∘ Sum.inr)
  have hDep8 := smRkH hDepInl (dep35 K dep ∘ Sum.inl) 0 0 hHdisjDep
      (fun _ _ => 0)
    (dep35 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [eventProb])
  have elim171:LocMes4 (Sum.elim hDepInl hHdisjDep) (dep35 K dep) 0 := by
    convert hDep8 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hElim9 := smCond16 _ _ _ elim171 ⟨_, injDep hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.level7 (Sum.elim hDepInl hHdisjDep ∘ Sum.inl)
    (dep35 K dep ∘ Sum.inl) (submatrixDep K dep τ)
    (fun x => ⟨(depBd10 hN _).1,
      smCond25 _ _ _ (smCond16 _ _ _ elim171 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (cardBd13 hN hs).2.1 (depBd14 hN hs).1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := h.level7 (Sum.elim hDepInl hHdisjDep) (dep35 K dep)
    (dep61 K dep τ)
        (fun x => ⟨(depBd10 hN x).1, smCond25 _ _ _ elim171 x⟩)
    (cardBd13 hN hs).1 (depBd14 hN hs).2.1
  choose Θ hΘ using fun ω => h.level7 (Sum.elim hDepInl hHdisjDep ∘ matDep6 K dep τ)
    (dep35 K dep ∘ matDep6 K dep τ) (matDep8 K dep τ ω)
    (fun x => ⟨(depBd10 hN _).1, smCond25 _ _ _ hElim9 x⟩)
    (cardBd13 hN hs).2.2 ((depBd14 hN hs).2.2 ω)
  have hw: ∀ x:DepCarrierCarrier K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      dep32 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim hDepInl hHdisjDep
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjointSpan := hdisj
    dependsOnInl := fun x => hIndepEqMono.1 x
    dependsOnInr := fun x => ratFunc_85.1 x
    hElimGt := elim171
    depFilter := hElim9
    inlDep := hy₀
    dep9 := hy₀.renameHom hN Sum.inl_injective (fun _ _ => rfl) hw
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depA16 := fun ω => (hΘ ω).2.1.renameHom hN (injDep hs)
      (depEqZero10 ω).1 (depEqZero10 ω).2 }⟩
/-- 用matLtLtLe推出K.FacCompletion -/
private theorem DepDep.dep109 (hK:K.AddLevel) (hs:DepCardDep K dep τ)
    (R:DepDep K dep τ) (β:InrD dep) (i:ℕ) (hi:i+1 ≤ dep29 K τ (G.InrD.submatId β)) :
    K.FacCompletion R.Z (dep35 K dep) (zGtSub K dep β (i+1)) (zGtSub K dep β i)
      (dep61 K dep τ) R.yp := by
  have hi1:i+1 ≤ K.Q^13+1 := hi.trans (oneLePow4 hs _).2.1
  have hi0Aux:i ≤ K.Q^13+1 := i.le_succ.trans hi1
  refine ⟨R.hElimGt, fun δ => (depBd10 hK δ).2, (cardBd13 hK hs).1, ?_, ?_,
    R.toPDet.1, R.toPDet.2, ?_, (depBd14 hK hs).2.1⟩
  · intro he
    have := (inlEqEq hi1 hi0Aux he).2
    omega
  · rw [depEqAdd β hi0Aux, depEqAdd β hi1]
    have h1 := hK.levelBd2
    have h2 := hK.powLeLog.2.1
    push_cast
    linarith
  · have e1:(fun j => dep61 K dep τ (zGtSub K dep β (i+1), j)) =
        arFm8 (G.InrD.matDep β) (i+1) := funext (depEqDep3 hs β hi)
    have e0:(fun j => dep61 K dep τ (zGtSub K dep β i, j)) =
        arFm8 (G.InrD.matDep β) i := funext (depEqDep3 hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact matLtLtLe hs β i
/-- 选取q满足Val4 -/
theorem LevelLevel.BaseMap.valDvdBd (h:K.BaseMap) (hs:DepCardDep K dep τ)
    (R:DepDep K dep τ) (rkBd7:List (ι → ℝ≥0)) (M:ℤ) (hRkBdBd:rkBd7.length ≤ K.Q)
    (hM:M ≠ 0) (hMle: |(M:ℝ)| ≤ Real.exp (K.Q*K.J)) :
    ∃ (q:Nat.Primes) (m:ℕ), Val4 R q m ∧ ¬ ((q:ℕ):ℤ) ∣ M ∧
      ∀ ω ∈ rkBd7, R.ScalarLevel q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := SADifferentiable.leRflPrimes
  have hN := h.level4
  have hμ := hN.valNonneg10
  have stepsA := biUnionUnion K.level (Finset.univ:Finset (DepCarrier2 K dep)) K.μ
    (fun x P => (x.2:ℕ)+1 ≤ dep29 K τ (G.InrD.submatId x.1) → ∀ m:ℕ,
      m*Real.log (P:ℕ)+dep35 K dep (zGtSub K dep x.1 x.2)+K.real15 ≤
        dep35 K dep (zGtSub K dep x.1 ((x.2:ℕ)+1)) →
      m*Real.log (P:ℕ) ≤ K.J → SgDist (A := A) (q := P) R.Z
        ((A.pl P).isUnitIffEval ((m:ℝ≥0) • R.yp))
        (fun v => Function.update v (zGtSub K dep x.1 ((x.2:ℕ)+1))
          (v (zGtSub K dep x.1 ((x.2:ℕ)+1))+((P:ℕ):ℤ)^m*v (zGtSub K dep x.1 x.2)))
        (K.π/(K.Q:ℝ)^20) (m*K.logRk3 59))
    fun x _ => by
      by_cases hx:(x.2:ℕ)+1 ≤ dep29 K τ (G.InrD.submatId x.1)
      · exact primes3 K.level _ _ _ _
          (h.levelLog (R.dep109 hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact primes3 K.level 0 _ _ _
          (primes4 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀:K.level.NumHt3 (((K.Q^24:ℕ):ℝ≥0) • R.y₀) :=
    (R.dep9.1.valLeSz hN (K.Q^24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
  have argument3 := biUnionUnion K.level rkBd7.toFinset K.level.rootAck2
    (fun ω P => A.scalarIm P (((K.Q^24:ℕ):ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => primes3 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.depMatrix ω).1.low hN (hN.oneLePow3 60))) le_rfl
      fun P _ hP => hP.1
  have hLevelE := filterPrimes4 K.level M (K.Q*K.J) hM (by simpa [Int.cast_abs] using hMle)
  have univInvFun := primesH K.level _ _ _ _ (primesH K.level _ _ _ _ stepsA argument3) hLevelE
  have hU:((Finset.univ:Finset (DepCarrier2 K dep)).card:ℝ) ≤ (K.Q:ℝ)^15 := by
    rw [Finset.card_univ]; exact_mod_cast (cardBd13 hN hs).2.1
  have hPowEqBy_17:(K.Q:ℝ) ≤ (K.Q:ℝ)^15 := by
    simpa using hN.powBd81 (show 1 ≤ 15 by norm_num)
  have hC:(rkBd7.toFinset.card:ℝ) ≤ (K.Q:ℝ)^15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hRkBdBd) hPowEqBy_17
  have real73:(K.Q:ℝ)*K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.powBd81 (show 1 ≤ 20 by norm_num))
      hN.valPos3.le).trans hN.powBd403
  have h2:(2:ℝ)*K.μ ≤ (K.Q:ℝ)^15*K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.starPosBdLe]) hμ
  have hUnits2 := mul_le_mul_of_nonneg_right hU hμ
  have hClMem := mul_le_mul hC hN.lamBinEnt2.2.1 hN.lamBinEnt2.1 (hN.powBd3 15).le
  have hmarkedA := mul_le_mul_of_nonneg_right (hN.powBd37 (show 15 < 60 by norm_num)) hμ
  have mvPowerSeriesConstantCoeff_6:0 ≤ (K.Q:ℝ)^15*K.μ := mul_nonneg (hN.powBd3 15).le hμ
  obtain ⟨q, hq, ⟨hqS, hqCAux⟩, hMBd, -⟩ :=
    cardCast K.level _ _ univInvFun (hN.xLtLevel (by linarith))
  have hlq:Real.log (q:ℕ) ≤ K.level.real18 := (K.level.hLogBd17 q hq).2
  have hLqNonneg:0 < Real.log (q:ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hMidMem := hN.levelBd2
  have hLogEqLogNonneg_34 := hN.powLeLog.2.1
  have hzJ := hN.powLeLog.2.2.1
  have fldRange3:K.level2 ≤ K.J := div_le_self hN.valPos3.le (hN.powBd51 13)
  set m := ⌊(K.level2-K.real15)/Real.log (q:ℕ)⌋₊
  have hpos:0 ≤ (K.level2-K.real15)/Real.log (q:ℕ) :=
    div_nonneg (by linarith) hLqNonneg.le
  have hhi:(m:ℝ)*Real.log (q:ℕ) ≤ K.level2-K.real15 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo:K.level2-K.real15 < ((m:ℝ)+1)*Real.log (q:ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos:0 < m := Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨q, m, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hMBd,
    fun ω hω => hqCAux ω (List.mem_toFinset.2 hω)⟩
  have hi1:i < K.Q^13+1 := Nat.lt_of_succ_le (hi.trans (oneLePow4 hs _).2.1)
  have hMatBd:(m:ℝ)*Real.log (q:ℕ)+dep35 K dep (zGtSub K dep β i)+K.real15 ≤
      dep35 K dep (zGtSub K dep β (i+1)) := by
    rw [depEqAdd β hi1.le, depEqAdd β hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith [hN.powLeLog.1])
end ExpBd.PrLevels
end
end

/- P.M46515 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
section ValuationSubringSurjectiveCondition
variable {B σ:Type} [Fintype B] [DecidableEq σ]
/-- 推出sm211 (topBot5 top bot c) Z=Z -/
private theorem topBotEqZ (top bot:B → σ) {c:B → ℤ}
    (Z:σ → sm63) (hc: ∀ β, c β = 0):sm211 (topBot5 top bot c) Z = Z := by
  funext α ω
  simp [sm211, topBot5, hc]
/-- 逐点，将sm211值化为Z (bot β) -/
private theorem topBotEqBot {top bot:B → σ} (hs:InjTop top bot)
    (c:B → ℤ) (Z:σ → sm63) (β:B) :
    sm211 (topBot5 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [sm211, topBot5, hs.2]
/-- 逐项，把sm211化为sm131 -/
private theorem topBot3 [DecidableEq B] {top bot:B → σ}
    (hs:InjTop top bot) (c:B → ℤ) (Z:σ → sm63) {b:B} {s:Finset B}
    (hb:b ∉ s) :
    sm211 (topBot5 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      sm131 (sm211 (topBot5 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [sm131, topBotEqBot hs]
  by_cases hα:α = top b
  · subst hα
    simp only [Function.update_self, sm211, topBot5, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, sm211, topBot5]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ:top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]
end ValuationSubringSurjectiveCondition
namespace LevelLevel
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
set_option maxRecDepth 4096 in
/-- 选取g满足ExpBdH -/
theorem AddLevel.exSgTopBot (h:K.AddLevel) {σ:Type} [Fintype σ] [DecidableEq σ]
    {B:Type} [Fintype B] {top bot:B → σ} (c:B → ℤ) {Z:σ → sm63} {z:σ → ℝ}
    (hs:InjTop top bot) (hB:Fintype.card B ≤ K.Q) (hZImpl:LocMes4 Z z 0)
    (hc: ∀ β, |(c β:ℝ)| * Real.exp (z (bot β)+K.real15) ≤ Real.exp (z (top β))) :
    ∃ g:sgEquiv, ExpBdH (sm91 g Z) (sm211 (topBot5 top bot c) Z) (K.π/4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, botA3, hZAux⟩ := smMes
  set ε := 2*Real.exp (-K.real15)
  have hε: ∀ β, 2 * |(c β:ℝ)| * Real.exp (z (bot β)-z (top β)) ≤ ε := fun β => by
    rw [show z (bot β)-z (top β) = z (bot β)+K.real15+(-K.real15-z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β:ℝ)| * (Real.exp (z (bot β)+K.real15)*Real.exp (-K.real15-z (top β)))
        = 2*(|(c β:ℝ)| * Real.exp (z (bot β)+K.real15)) *
            Real.exp (-K.real15-z (top β)) := by ring
      _ ≤ 2*Real.exp (z (top β))*Real.exp (-K.real15-z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key: ∀ s:Finset B,
      LocMes4 (sm211 (topBot5 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card*ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [topBotEqZ] using hZImpl
    | insert b s hb ih =>
      rw [topBot3 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := botA3 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := hZAux Z _ z 0 _ hZImpl (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ:100*(K.Q:ℝ)^1 ≤ (K.Q:ℝ)^60 := h.powBd37 (by norm_num)
  have hcard:(Fintype.card B:ℝ) ≤ K.Q := by exact_mod_cast hB
  have he:0 < Real.exp (-K.real15) := Real.exp_pos _
  nlinarith [h.arithmeticOrder.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]
/-- 用LevelH刻画K.LevelH -/
theorem levelIff2 {σ:Type} [Fintype σ] [DecidableEq σ] {B:Type}
    [Fintype B] {top bot:B → σ} (c:B → ℤ) (Z:σ → sm63) (a:σ × Fin n → ℝ≥0)
    (y:A.M.F) (e:ℝ) (i m:ℕ) (hs:InjTop top bot)
    (hc: ∀ β, c β = 0 ∨
      ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) :
    K.LevelH (sm211 (topBot5 top bot c) Z) a y e i m ↔ K.LevelH Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botA3, -⟩ :=
    SADifferentiable.leRflPrimes
  refine and_congr_right' ?_
  have key: ∀ s:Finset B, SADifferentiable.ExpBd2 K.level
      (sm211 (topBot5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i*K.π)
        (m*K.μ) ↔ SADifferentiable.ExpBd2 K.level Z a y e (i*K.π) (m*K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [topBotEqZ]
    | insert b s hb ih =>
      rw [topBot3 hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, sm131]
      · have h := botA3 K.level
          (sm211 (topBot5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i*K.π)
          (m*K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ
/-- 用LevelH刻画K.LevelH -/
theorem levelIff {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
    (F:mat2 dep → sm63) (z:ι → ℤ) (s t:InrD dep → ℝ≥0) (ξ:ℝ≥0) (y:A.M.F)
    (e:ℝ)
    (i m:ℕ) (hst: ∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = 0) :
    K.LevelH (G.rkE dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.LevelH F (ξ • G.wt dep s t) y e i m := by
  have hfr:G.rkE dep z F =
      sm211 (topBot5 (fun β:InrD dep => ((β, false):mat2 dep)) (fun β => (β, true))
        fun β => z (G.InrD.submatId β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.rkE, sm211, topBot5]
  rw [hfr]
  refine levelIff2 _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]
end LevelLevel
end ExpBd.PrLevels
end
end

/- P.M21430 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
set_option maxRecDepth 4096 in
/-- 以乘N的积约束乘ℓ的积 -/
private theorem addLeLam (h:K.AddLevel) {ℓ N X₀ dstA:ℝ} (hN:1 ≤ N)
    (hLe_97:ℓ ≤ K.level2) (hVal3:0 ≤ X₀)
    (hMulBd39:K.level2*X₀ ≤ (K.Q:ℝ)^8*K.levelLam*K.J/2) (hValueNonneg_97:0 ≤ dstA)
    (hLamBd9:dstA ≤ N*(K.Q*K.levelLam)) :
    ℓ*(N*K.logRk3 50*X₀+K.logRk3 60*(dstA+2*(N*K.logRk3 50))+1) ≤
      N*((K.logRk3 9-2*K.logRk3 10)*K.levelLam*K.J) := by
  have hJA := h.valPos3
  have hlam := h.levelLamPos
  have inlInr:0 ≤ N := zero_le_one.trans hN
  set P := N*(K.levelLam*K.J) with hP
  have hP0:0 ≤ P := by positivity
  have hPowEqPow2:(K.Q:ℝ)^8*K.logRk3 50 = K.logRk3 42 := h.logRkE rfl
  have hPowEqPow:(K.Q:ℝ)^31*K.logRk3 73 = K.logRk3 42 := h.logRkE rfl
  have eL:K.level2*K.logRk3 60 = K.logRk3 73*K.J := K.logRk2 60
  have hLamEqZeroLe := (h.logRkPos 50).le
  have relIdx2 := (h.logRkPos 60).le
  have b₁:ℓ*(N*K.logRk3 50*X₀) ≤ K.logRk3 42*P/2 := by
    have hX:ℓ*X₀ ≤ (K.Q:ℝ)^8*K.levelLam*K.J/2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hVal3).trans hMulBd39
    calc ℓ*(N*K.logRk3 50*X₀) = N*K.logRk3 50*(ℓ*X₀) := by ring
      _ ≤ N*K.logRk3 50*((K.Q:ℝ)^8*K.levelLam*K.J/2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr hLamEqZeroLe)
      _ = K.logRk3 42*P/2 := by rw [← hPowEqPow2]; ring
  have b₂:ℓ*(K.logRk3 60*(dstA+2*(N*K.logRk3 50))) ≤ K.logRk3 42*P := by
    have hLogRk7:K.logRk3 50 ≤ K.levelLam := K.logEqLam2 ▸ h.logRkBd2 (by norm_num)
    have hQ2Aux:(K.Q:ℝ)+2 ≤ (K.Q:ℝ)^31 := by
      have := h.powBd37 (i := 1) (j := 31) (by norm_num)
      linarith [h.leOnePosLe2, pow_one (K.Q:ℝ)]
    calc ℓ*(K.logRk3 60*(dstA+2*(N*K.logRk3 50)))
        ≤ K.level2*(K.logRk3 60*(N*(K.Q*K.levelLam)+2*(N*K.levelLam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left (by nlinarith) relIdx2)
            (mul_nonneg relIdx2 (add_nonneg hValueNonneg_97 (mul_nonneg zero_le_two (mul_nonneg inlInr hLamEqZeroLe))))
            h.valPos36.le
      _ = K.logRk3 73*((K.Q:ℝ)+2)*P := by
          linear_combination (K.Q+2)*(N*K.levelLam)*eL
      _ ≤ K.logRk3 73*(K.Q:ℝ)^31*P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux (h.logRkPos 73).le) hP0
      _ = K.logRk3 42*P := by rw [← hPowEqPow]; ring
  have b₃:ℓ ≤ K.logRk3 42*P := by
    have fldRange3:K.level2 ≤ K.J := div_le_self hJA.le (h.powBd51 13)
    have h1:1 ≤ K.logRk3 42*N*K.levelLam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneLeLogRk (by norm_num)) hN) h.oneLeLevelLam
    calc ℓ ≤ K.J := hLe_97.trans fldRange3
      _ ≤ K.logRk3 42*N*K.levelLam*K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.logRk3 42*P := by ring
  have hm:2*K.logRk3 10+3*K.logRk3 42 ≤ K.logRk3 9 := by
    have c₁ := h.logRkBd (i := 9) (j := 10) (by norm_num)
    have c₂ := h.logRkBd (i := 41) (j := 42) (by norm_num)
    have c₃ := h.logRkBd2 (i := 9) (j := 41) (by norm_num)
    linarith [h.logRkPos 10, h.logRkPos 42]
  have hMBd2 := mul_le_mul_of_nonneg_right hm hP0
  have hLamEqMulNonneg := mul_nonneg (h.logRkPos 42).le hP0
  clear_value P
  subst hP
  linarith
omit [Fintype ι] [DecidableEq ι] in
/-- 层级中传递Loc条件 -/
private theorem locGt3 {σ:Type} [Finite σ] (Z:σ → sm63) (hZImpl: ∀ α, Loc (Z α))
    (f:(σ → ℤ) → ℤ):Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (ResGeo.Loc.prodSubms hZImpl).comp f
omit [Fintype ι] [DecidableEq ι] in
/-- 分情形核对G.rkE的等式 -/
private theorem rkIdId14 (z:ι → ℤ) (E:mat2 dep → sm63) (α:mat2 dep) (ω:MSS) :
    G.rkE dep z E α ω = G.rkE dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 核对G.rkE dep z E与函数相等 -/
private theorem depE6 (z:ι → ℤ) (E:mat2 dep → sm63) :
    G.rkE dep z E = fun α ω => G.rkE dep z (fun α' => E α' ω) α :=
  funext₂ (rkIdId14 z E)
omit [Fintype ι] [DecidableEq ι] in
/-- 分情形证sm91与rkE换序 -/
private theorem smEqRk (g:sgEquiv) (z:ι → ℤ) (E:mat2 dep → sm63) :
    sm91 g (G.rkE dep z E) = G.rkE dep z (sm91 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
/-- 构造DepMat5所需见证 -/
theorem fldDep (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    DepMat5 K q (R.iffLinIndepSubm q m) R.fldE (dep35 K dep ∘ matDep6 K dep τ) := by
  intro N s t y hN hst hy
  have diffExp := Real.log_natCast_nonneg (q:ℕ)
  have hℓ:0 ≤ (m:ℝ)*Real.log (q:ℕ) := mul_nonneg m.cast_nonneg diffExp
  have hLe_97:(m:ℝ)*Real.log (q:ℕ) ≤ K.level2 := hg.hi.trans (by linarith [h.powLeLog.1])
  obtain ⟨a, hDep_11, hDst_2, hDep_12, hDst_3⟩ :=
    levelE h hs N s t (m*Real.log (q:ℕ)) hst hg.lo
  have hya:K.LevelH R.Z a y (N*K.logRk3 50) 10 (K.Q^10) :=
    hy.renameHom h (injDep hs) hDep_11 hDst_2
  have hfam := (K.level3 h (Z' := R.Z) 1 R.hElimGt (fun x => (depBd10 h x).2)
    (cardBd13 h hs).1).2.1
  have hc:K.Q^10+1 ≤ K.Q^59 := by
    have := h.powBd56 (i := 10) (j := 59) (by norm_num)
    have := h.oneLePow3 10
    omega
  have hip := (abs_le.1 (hya.distLevel h hfam R.dep9 le_rfl (by norm_num) hc).2.1).1
  have hDistLeIdeal := ((A.pl q).matEqDist y ((m:ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at hDistLeIdeal
  have hErrBd := addLeLam h (Nat.one_le_cast.2 hN) hLe_97 (X₀ := SADifferentiable.extIffA K.level
      (dep32 K dep τ) 0)
    (Real.sqrt_nonneg _) (levelLeLam2 h hs) (dstA := SADifferentiable.extIffA
        K.level a 0)
    (Real.sqrt_nonneg _) hDep_12
  have := mul_le_mul_of_nonneg_left hDistLeIdeal diffExp
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold DepDep.iffLinIndepSubm
  linarith
set_option maxRecDepth 4096 in
/-- 构造ExpEquiv所需映射 -/
theorem fldGt (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    ExpEquiv K q (fun l => m*dep29 K τ l) (R.iffLinIndepSubm q m) R.fldE := by
  obtain ⟨-, -, -, -, hzA2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, lift216,
    dvdTrans_2, -, -, -, -, -⟩ := smMes
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨continuousLinearMapProj_3, hDep_6, hDifferentiableBd⟩ := hg.locNonneg h hs
  have hZImpl: ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := h.arithmeticOrder.1
  have iSupConstZero:InjTop (fun β:InrD dep => (.inr (β, false):DepCarrierCarrier K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have model11: ∀ β:InrD dep, |((y (G.InrD.submatId β):ℤ):ℝ)| *
      Real.exp (dep35 K dep (.inr (β, true))+K.real15) ≤
        Real.exp (dep35 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.InrD.submatId β):ℤ):ℝ)| * Real.exp (K.real15+K.real15)
        ≤ Real.exp (K.J/(K.Q:ℝ)^12)*Real.exp (K.real15+K.real15) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J/(K.Q:ℝ)^12+2*K.real15) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.real22 := Real.exp_le_exp.2 h.powLeLog.2.2.2.1
  obtain ⟨subalgebraEqTop, hIntLtIndicator⟩ := h.exSgTopBot (fun β => y (G.InrD.submatId β)) iSupConstZero
    hs.hCardBd10 R.hElimGt model11
  change ExpBdH _ (sm211 (dep70 K dep y) R.Z) _ at hIntLtIndicator
  have hSmGtDep:ExpBdH (sm91 subalgebraEqTop (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π/4) := by
    have := hzA2 _ _ _ hIntLtIndicator fun (x:DepCarrier2 K dep) v => v (.inl x)
    simp only [sm211, depEqInl5] at this
    exact this
  have hWEqPoly:dist (subalgebraEqTop • R.iffLinIndepSubm q m) (R.iffLinIndepSubm q m) ≤ m*(3*K.logRk3 60) :=
    hg.distLeRk h hs subalgebraEqTop (hSmGtDep.trans (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹*subalgebraEqTop*continuousLinearMapProj_3, ?_, ?_⟩
  ·
    set Λ := R.iffLinIndepSubm q m
    have hdist:dist ((continuousLinearMapProj_3⁻¹*subalgebraEqTop*continuousLinearMapProj_3) • Λ) Λ ≤ 2*dist (continuousLinearMapProj_3 • Λ) Λ+dist (subalgebraEqTop • Λ) Λ := by
      calc dist ((continuousLinearMapProj_3⁻¹*subalgebraEqTop*continuousLinearMapProj_3) • Λ) Λ = dist (subalgebraEqTop • continuousLinearMapProj_3 • Λ) (continuousLinearMapProj_3 • Λ) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • Λ) (subalgebraEqTop • Λ)+dist (subalgebraEqTop • Λ) Λ+dist Λ (continuousLinearMapProj_3 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2*dist (continuousLinearMapProj_3 • Λ) Λ+dist (subalgebraEqTop • Λ) Λ := by
            rw [dist_smul, dist_comm Λ]; ring
    have hLogBd54:(m:ℝ)*Real.log (q:ℕ) ≤ K.level2 :=
      hg.hi.trans (by linarith [h.powLeLog.1])
    have e11:K.level2*((K.Q:ℝ)^2*K.levelLam) = K.logRk3 11*K.J := by
      have h1 := K.logRk2 0
      have h2:(K.Q:ℝ)^2*K.logRk3 13 = K.logRk3 11 := h.logRkE rfl
      rw [K.logEqLam2] at h1
      linear_combination (K.Q:ℝ)^2*h1+K.J*h2
    have hPowEqPow := K.logRk2 60
    have hLam6:K.logRk3 73 ≤ K.logRk3 11 := h.logRkBd2 (by norm_num)
    have h11Aux:100*K.logRk3 11 ≤ K.logRk3 10 := h.logRkBd (by norm_num)
    have hB:0 ≤ 4*((K.Q:ℝ)^2*K.levelLam)+3*K.logRk3 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (h.powBd3 2).le h.levelLamPos.le))
        (mul_nonneg (by norm_num) (h.logRkPos 60).le)
    calc Real.log (q:ℕ)*dist ((continuousLinearMapProj_3⁻¹*subalgebraEqTop*continuousLinearMapProj_3) • Λ) Λ
        ≤ Real.log (q:ℕ)*(2*(m*(2*(K.Q:ℝ)^2*K.levelLam)) +
            m*(3*K.logRk3 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m*Real.log (q:ℕ))*(4*((K.Q:ℝ)^2*K.levelLam)+3*K.logRk3 60) := by
          ring
      _ ≤ K.level2*(4*((K.Q:ℝ)^2*K.levelLam)+3*K.logRk3 60) :=
          mul_le_mul_of_nonneg_right hLogBd54 hB
      _ = (4*K.logRk3 11+3*K.logRk3 73)*K.J := by
          linear_combination 4*e11+3*hPowEqPow
      _ ≤ K.logRk3 10*K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.logRkPos 11]) h.valPos3.le
  ·
    set u:ℤ := ((q:ℕ):ℤ)^m with hu
    have E1A:ExpBdH (sm91 continuousLinearMapProj_3 R.fldE)
        (fun α ω => univA K dep τ u (fun α' => R.Z α' ω) (matDep6 K dep τ α)) (K.π/4) :=
      hzA2 _ _ _ hDep_6 fun α v => v (matDep6 K dep τ α)
    have hLoc4: ∀ α, Loc (sm91 continuousLinearMapProj_3 R.fldE α) := fun α => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3: ∀ α, Loc ((fun α ω => univA K dep τ u (fun α' => R.Z α' ω)
        (matDep6 K dep τ α):mat2 dep → sm63) α) :=
      fun α => locGt3 R.Z hZImpl fun v => univA K dep τ u v (matDep6 K dep τ α)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLoc4 hLocGt_3 E1A
    have SubPairwise:ExpBdH (sm91 subalgebraEqTop
        fun α ω => univA K dep τ u (fun α' => R.Z α' ω) (matDep6 K dep τ α))
        (fun α ω => univA K dep τ u (dep70 K dep y fun α' => R.Z α' ω) (matDep6 K dep τ α))
        (K.π/4) :=
      hzA2 _ _ _ hIntLtIndicator fun α v => univA K dep τ u v (matDep6 K dep τ α)
    have FullCondition:(fun α (ω:MSS) => univA K dep τ u (dep70 K dep y fun α' => R.Z α' ω)
          (matDep6 K dep τ α)) =
        G.rkE dep (fun l => y l*((q:ℕ):ℤ)^(m*dep29 K τ l))
          (fun α ω => univA K dep τ u (fun α' => R.Z α' ω) (matDep6 K dep τ α)) := by
      funext α ω
      rw [rkIdId14]
      simp only [pow_mul, ← hu]
      exact congrFun (univEqRk3 hs u y fun α' => R.Z α' ω) α
    rw [FullCondition] at SubPairwise
    have E6 := hzA2 _ _ _ (lift216 _ _ _ E1A) fun α v =>
      G.rkE dep (fun l => y l*((q:ℕ):ℤ)^(m*dep29 K τ l)) v α
    rw [← depE6, ← depE6] at E6
    have T := dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwise) E6
    have hLocEqBy: ∀ α, Loc (sm91 subalgebraEqTop (sm91 continuousLinearMapProj_3 R.fldE) α) :=
        fun α => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion: ∀ α, Loc (G.rkE dep (fun l => y l*((q:ℕ):ℤ)^(m*dep29 K τ l))
        (sm91 continuousLinearMapProj_3 R.fldE) α) := by
      intro α
      rw [depE6]
      exact locGt3 (sm91 continuousLinearMapProj_3 R.fldE) hLoc4 fun v =>
        G.rkE dep (fun l => y l*((q:ℕ):ℤ)^(m*dep29 K τ l)) v α
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv:sm91 continuousLinearMapProj_3⁻¹ (sm91 continuousLinearMapProj_3 R.fldE) = R.fldE := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH:sm91 (continuousLinearMapProj_3⁻¹*subalgebraEqTop*continuousLinearMapProj_3) R.fldE = sm91 continuousLinearMapProj_3⁻¹ (sm91 subalgebraEqTop (sm91 continuousLinearMapProj_3
        R.fldE)) := by
      rw [hComp, hComp]
    rw [smEqRk, hInv, ← hH] at E7
    exact E7.trans (by linarith)
end Val4
end ExpBd.PrLevels
end
end
