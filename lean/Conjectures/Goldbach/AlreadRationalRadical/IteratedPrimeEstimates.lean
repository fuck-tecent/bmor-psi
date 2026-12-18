import Conjectures.Goldbach.AlreadRationalRadical.CoprimeHeightBounds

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

/- P.M72146 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 改写证证rkDist对并次可加 -/
private theorem addBd39 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b+RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']
/-- 改写证证rkDist对交次可加 -/
private theorem addBd31 {L:Type*} [Lattice L] [RLat L] (a a' b b':L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b+RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']
set_option maxRecDepth 4096 in
/-- 用K.μ控制乘2的积 -/
private theorem powBd309 {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
    (h:K.AddLevel) {c c':ℕ} (hc:c+c' ≤ K.Q^9) :
    2*(((c:ℝ)+c')*K.D₀)/(1/(K.Q:ℝ)^60) ≤ K.μ := by
  have hc':(c:ℝ)+c' ≤ (K.Q:ℝ)^9 := by exact_mod_cast hc
  have hPowBdE14 := h.powBd37 (i := 9) (j := 20) (by norm_num)
  have hQ := h.powBd3 60
  have hη:K.level.η*K.μ ≤ K.μ/(K.Q:ℝ)^60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.valNonneg10
  have hμ:(K.Q:ℝ)^20*K.D₀*(K.Q:ℝ)^60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.lamBinEnt2.2.2.trans hη)
  have h2:2*(((c:ℝ)+c')*K.D₀) ≤ (K.Q:ℝ)^20*K.D₀ := by
    nlinarith [h.valPos12, h.powBd3 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
/-- 推出a.HasFderiv T U real38 c' -/
theorem HasFderiv.mono (h:K.AddLevel) (_hs:DepCardDep K dep τ) {T:A.M.Sub Unit}
    {U:primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ} (hT:a.HasFderiv T U ϱ c)
    (hLamBd3:ϱ ≤ real38) (hc:c ≤ c'):a.HasFderiv T U real38 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := maxCard
  obtain ⟨hTMem2, natLeIffEqZeroCoeffEq, addMembership⟩ := hT
  have hc':(c:ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨hTMem2, natLeIffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' h.valPos12.le),
    hmono K.level _ _ _ _ addMembership (mul_le_mul_of_nonneg_right hc' h.valNonneg10)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hLamBd3⟩⟩
set_option maxRecDepth 4096 in
/-- 线性组合传递a.HasFderiv条件 -/
private theorem HasFderiv.valPrimesEqZero (h:K.AddLevel) {T T':A.M.Sub Unit}
    {U U':primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ} (hT:a.HasFderiv T U ϱ c)
    (hT':a.HasFderiv T' U' real38 c') (hc:c+c' ≤ K.Q^9) :
    a.HasFderiv (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ+real38+1/(K.Q:ℝ)^60) (c+c'+1) ∧
      a.HasFderiv (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ+real38+1/(K.Q:ℝ)^60)
        (c+c'+1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := maxCard
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := AtomNonneg.atomNonpos
  obtain ⟨hTMem2, natLeIffEqZeroCoeffEq, addMembership⟩ := hT
  obtain ⟨hHT2, hHTAux3, hHTAux⟩ := hT'
  obtain ⟨-, hi, hLevel_5, hMatNe5⟩ := hI A d T T' hTMem2 hHT2
  have hD := h.valPos12
  have hdefAux: ∀ s:Finset Nat.Primes,
      ∑ P ∈ s, A.locJoinDefect P T T'*Real.log (P:ℕ) ≤ ((c:ℝ)+c')*K.D₀ := by
    intro s
    have le: ∑ P ∈ s, Real.log (P:ℕ)*A.locJoinDefect P T T' ≤
        ∑' P:Nat.Primes, Real.log (P:ℕ)*A.locJoinDefect P T T' :=
      (APF.AddNeTopLeAdd.summGtLog3 d hTMem2 hHT2).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AtomNonneg.primesLog4 at hi
    simp only [mul_comm (A.locJoinDefect _ T T')]
    linarith
  have idealMvPowerSeries_4 := hsum K.level (fun P => A.locJoinDefect P T T') _ (1/(K.Q:ℝ)^60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.powBd3 60; positivity) hdefAux
  have hBothE := hand K.level _ _ _ _ (hand K.level _ _ _ _ addMembership hHTAux) idealMvPowerSeries_4
  have hcountA:(c:ℝ)*K.μ+c'*K.μ+2*(((c:ℝ)+c')*K.D₀)/(1/(K.Q:ℝ)^60) ≤
      ((c+c'+1:ℕ):ℝ)*K.μ := by
    push_cast; linarith [powBd309 h hc]
  refine ⟨⟨AGG.smsSup hTMem2 hHT2, ?_, hmono K.level _ _ _ _ hBothE hcountA
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨AGG.smsInf hTMem2 hHT2, ?_, hmono K.level _ _ _ _ hBothE hcountA
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMem2 hHT2).1, addBd39 (A.red P T) (A.red P T') (U P E) (U' P E),
      RLat.relBd4 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMem2 hHT2).2, addBd31 (A.red P T) (A.red P T') (U P E) (U' P E),
      RLat.relBd4 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
/-- 用mono推出a.HasFderiv -/
private theorem HasFderiv.evalGt39 (h:K.AddLevel) (hs:DepCardDep K dep τ) {α:Type}
    (f:α → A.M.Sub Unit) (U:α → primesSm A n (mat2 dep)) (ϱ:ℝ) (c:ℕ) (x:sm6 α)
    (hx:x.ForAllA fun i => a.HasFderiv (f i) (U i) ϱ c) (hw:saMvP2 x*(c+1) ≤ K.Q^9) :
    a.HasFderiv (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x*ϱ+((saMvP2 x:ℝ)-1)*(1/(K.Q:ℝ)^60)) (saMvP2 x*(c+1)-1) := by
  induction x with
  | atom i => exact HasFderiv.mono h hs hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c+1) (PPM.WittGeo.oneBd17 x)
    have hwy := Nat.mul_le_mul_right (c+1) (PPM.WittGeo.oneBd17 y)
    change (saMvP2 x+saMvP2 y)*(c+1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).valPrimesEqZero h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [saMvP2]; push_cast; ring
    · simp only [saMvP2]; rw [add_mul]; omega
set_option maxRecDepth 4096 in
/-- 由单调性传递a.HasFderiv条件 -/
theorem HasFderiv.eval (h:K.AddLevel) (hs:DepCardDep K dep τ) {α:Type}
    (f:α → A.M.Sub Unit) (U:α → primesSm A n (mat2 dep)) (ϱ:ℝ) (c:ℕ) (x:sm6 α)
    (hx:x.ForAllA fun i => a.HasFderiv (f i) (U i) ϱ c) (hw:saMvP2 x*(c+1) ≤ K.Q^9) :
    a.HasFderiv (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x*(ϱ+1/(K.Q:ℝ)^60)) (saMvP2 x*(c+1)) := by
  refine (HasFderiv.evalGt39 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have:(1:ℝ) ≤ saMvP2 x := by exact_mod_cast PPM.WittGeo.oneBd17 x
  have:(0:ℝ) ≤ 1/(K.Q:ℝ)^60 := by positivity
  nlinarith
/-- 以乘2的积约束RLat.rkDist -/
theorem HasFderiv.powBd464 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    {T T':A.M.Sub Unit} {U:primesSm A n (mat2 dep)} {ϱ real38:ℝ} {c c':ℕ}
    (hT:a.HasFderiv T U ϱ c) (hT':a.HasFderiv T' U real38 c') (hc:c+c' ≤ K.Q^9) :
    RLat.rkDist T T' ≤ 2*(ϱ+real38+1/(K.Q:ℝ)^60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.valPrimesEqZero h hT' hc
  obtain ⟨B₃, hEncardLePow, h₃⟩ := (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBd13 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    smMes
  have h2:((c+c'+1:ℕ):ℝ)*2 ≤ (K.Q:ℝ)^60 := by
    have := h.powBd56 (i := 9) (j := 60) (by norm_num)
    have := h.oneLePow3 9
    exact_mod_cast (by omega:(c+c'+1)*2 ≤ K.Q^60)
  obtain ⟨P, hPW, logHt8⟩: ∃ P ∈ K.level.idealNeZero, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! hNeA
    have hcard:(K.level.idealNeZero.card:ℝ) ≤ B₁.card+B₂.card+B₃.card := by
      have := (Finset.card_le_card fun P hP => hNeA P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.logBd, mul_le_mul_of_nonneg_right h2 h.valNonneg10]
  obtain ⟨E, hE⟩ := h₃ P hPW fun hB => logHt8 (by simp [hB])
  have hEImpl := hmono ((P:ℕ)^n) a.frame E (10*K.π) (90*K.π) hE (by linarith [h.arithmeticOrder.1])
  have hd₁ := (h₁ P hPW fun hB => logHt8 (by simp [hB])).2 E hEImpl
  have hd₂ := (h₂ P hPW fun hB => logHt8 (by simp [hB])).2 E hEImpl
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := RLat.subBd (A.red P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.red P (T ⊓ T')) (U P E)
  rw [show RLat.val (A.red P (T ⊔ T')) = RLat.val (T ⊔ T') from A.rank_red P _, abs_le] at v₁
  rw [show RLat.val (A.red P (T ⊓ T')) = RLat.val (T ⊓ T') from A.rank_red P _, abs_le] at v₂
  change RLat.val (T ⊔ T')-RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
/-- 由单调性验证K.LevelH -/
private theorem IterateClass.levelGeDep (h:K.AddLevel) (V:a.IterateClass) {g:sgEquiv} {z:ι → ℤ}
    {s t:InrD dep → ℝ≥0} (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff:ExpBdH (sm91 g a.frame) (G.rkE dep z a.frame) K.π) :
    K.LevelH (G.rkE dep z a.frame) (((1:ℕ):ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1:ℕ)*K.logRk3 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.hElimGt.1).valEMem (i := 99) h hoff).mono h
    (h.logRkBd2 (by norm_num:52 ≤ 60)) (by norm_num:90 ≤ 99) le_rfl
  simpa using this
/-- 由单调性验证a.HasFderiv -/
private theorem IterateClass.repStep2 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (V:a.IterateClass) {g:sgEquiv} {z:ι → ℤ} {s t:InrD dep → ℝ≥0} (l:ℤ) (hw:Dep13 s t)
    (hy:K.LevelH (G.rkE dep z a.frame) (((1:ℕ):ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1:ℕ)*K.logRk3 52) 90 1) :
    a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat z s t l) (1/(K.Q:ℝ)
        ^ 32) 3 :=
  (a.stepLam h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl
/-- 构造a.HasFderiv所需见证 -/
theorem IterateClass.repStep (h:K.AddLevel) (hs:DepCardDep K dep τ) (V:a.IterateClass)
    (g:sgEquiv) (z:ι → ℤ) (s t:InrD dep → ℝ≥0) (l:ℤ) (hw:Dep13 s t)
    (hoff:ExpBdH (sm91 g a.frame) (G.rkE dep z a.frame) K.π) :
    a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat z s t l) (1/(K.Q:ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.HasFderiv (PrimesStep.sub99 A g ((V.rep s t).step l)) (a.primesMat 0 s t l)
        (1/(K.Q:ℝ)^32) 3) := by
  have hy := V.levelGeDep h hw.1 hoff
  refine ⟨V.repStep2 h hs l hw hy, fun hle => V.repStep2 h hs l hw ?_⟩
  exact (LevelLevel.levelIff _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((LevelLevel.levelIff _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)
/-- 构造a.HasFderiv所需见证 -/
theorem IterateClass.level8 (h:K.AddLevel) (hs:DepCardDep K dep τ) (V:a.IterateClass)
    (x:G.DepTight dep (ι → ℤ)) (hx:a.Dep24 x) :
    a.HasFderiv (V.sub29 x) (V.primesMat2 x) (1/(K.Q:ℝ)^32) 3 ∧
      a.HasFderiv (V.sub29 x) (a.primesMat x.y x.s x.t (x.β*K.level5)) (5/(K.Q:ℝ)^4)
        3 := by
  have hoff := a.im2 x.y hx.1
  refine ⟨(V.repStep h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have hIcoInclusion := V.hLevelBd x.s x.t x.β
  have hl: |((V.level x.s x.t x.β:ℤ):ℝ)/((1:ℕ):ℝ)-x.β*K.level5| ≤
      2*K.logRk3 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have hT := a.stepLam h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.levelGeDep h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e:2*(2*K.logRk3 4)/K.levelLam = 4/(K.Q:ℝ)^4 := by
    rw [LevelLevel.logEqLam]
    field_simp [h.levelLamPos.ne', (h.powBd3 4).ne']
    ring
  have h32:1/(K.Q:ℝ)^32 ≤ 1/(K.Q:ℝ)^4 :=
    one_div_le_one_div_of_le (h.powBd3 4) (h.powBd81 (by norm_num))
  rw [e]
  linarith [show 1/(K.Q:ℝ)^4+4/(K.Q:ℝ)^4 = 5/(K.Q:ℝ)^4 by ring]
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M86149 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 将actFil值化为L2F.ofLatEl S -/
private theorem arEq10 {F':Type} [Field F'] (B:GsGeo F') (g:sgEquiv)
    {S:B.M.Sub Unit} (hS:(B.act.hom g).app Unit S = S):B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
/-- 推出w*(1/q^32+1/q^60)≤(1/q^15)^2 -/
private theorem powBd1641 {q w:ℝ} (hq:2 ≤ q) (hw:w ≤ q) :
    w*(1/q^32+1/q^60) ≤ (1/q^15)^2 := by
  have hq₀:0 < q := by linarith
  have h₁:1/q^60 ≤ 1/q^32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂:q*(2/q^32) = 2/q^31 := by field_simp
  have h₃:(1/q^15)^2 = q/q^31 := by field_simp
  calc w*(1/q^32+1/q^60) ≤ q*(2/q^32) :=
        mul_le_mul hw (by linarith [show 2/q^32 = 1/q^32+1/q^32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1/q^15)^2 := by
        rw [h₂, h₃]
        gcongr
/-- 把APF.RMA.box化为negShift -/
private theorem addNegRevEq2 {L:Type*} [CRL L] (u v:L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 用和控制半径 -/
private theorem addBd684 {A:AGG} (y:A.M.F) (T:A.M.Sub Unit) (k:ℕ) :
    radius (APF.RMA.box y ((k:ℝ≥0) • L2F.ofLatEl T)).negShift ≤ radius y.negShift+k := by
  have hm:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁:radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← addNegRevEq2, L2F.eqNeSimpEq]
  have h₄:radius (APF.RMA.box y.negShift ((k:ℝ≥0) • (L2F.ofLatEl T).negShift)) ≤
      radius y.negShift+radius ((k:ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k:ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
/-- 用k*K.logRk3 3控制和 -/
private theorem lamLeMul (h:K.AddLevel) (k casesZero ny:ℝ) (hk₁:K.logRk3 4 ≤ k)
    (hk₂:k ≤ 2*K.logRk3 4) (hnx:casesZero ≤ K.Q*K.levelLam) (hny:ny ≤ casesZero+k) :
    K.logRk3 10*ny +
        (K.Q:ℝ)^11*K.levelLam*(K.logRk3 60+k/(K.Q:ℝ)^15+K.level.dim2)
            +
        K.logRk3 40+2*K.logRk3 9*K.levelLam+k^2/2 +
        K.logRk3 10*(2*casesZero+k)+1/(K.Q:ℝ)^60 ≤
      k*K.logRk3 3 := by
  have hlev := h.levelLamPos
  have hk₀:0 ≤ k := (h.logRkPos 4).le.trans hk₁
  have e₁:(K.Q:ℝ)^11*K.logRk3 60 = K.logRk3 49 := h.logRkE rfl
  have e₂:(K.Q:ℝ)^11*K.logRk3 19 = K.logRk3 8 := h.logRkE rfl
  have e₃:k/(K.Q:ℝ)^15 ≤ 2*K.logRk3 19 := by
    rw [div_le_iff₀ (h.powBd3 15)]
    have:(K.Q:ℝ)^15*K.logRk3 19 = K.logRk3 4 := h.logRkE rfl
    linarith
  have e₄:K.levelLam*K.level.dim2 ≤ K.logRk3 60 := by
    rw [LevelLevel.logEqLam, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 hlev.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity:(0:ℝ) ≤ (K.Q:ℝ)^11*K.levelLam)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.powBd3 11).le
  have f₃:(K.Q:ℝ)^11*K.levelLam*(2*K.logRk3 19) =
      2*K.levelLam*K.logRk3 8 := by
    rw [← e₂]; ring
  have f₄:(K.Q:ℝ)^11*K.levelLam*(K.logRk3 60+k/(K.Q:ℝ)^15 +
      K.level.dim2) =
      K.levelLam*((K.Q:ℝ)^11*K.logRk3 60) +
        (K.Q:ℝ)^11*K.levelLam*(k/(K.Q:ℝ)^15) +
        (K.Q:ℝ)^11*(K.levelLam*K.level.dim2) := by ring
  have hRenameE := (h.logRkPos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny hRenameE
  have a₂ := mul_le_mul_of_nonneg_left hnx hRenameE
  have a₃:K.logRk3 10*(K.Q*K.levelLam) = K.logRk3 9*K.levelLam := by
    rw [← h.logRk4 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁:1/(K.Q:ℝ)^60 ≤ K.logRk3 60 := by
    rw [LevelLevel.logEqLam]; gcongr; exact h.oneLeLevelLam
  have c₁ := mul_le_mul_of_nonneg_left (h.logRkBd (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.logRkBd (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:8 < 9)) hlev.le
  have c₄ := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:7 < 8)) hlev.le
  have diagonal6 := mul_le_mul_of_nonneg_left (h.logRkBd (by norm_num:7 < 49)) hlev.le
  have c₆ := h.logRkBd (show 7 < 40 by norm_num)
  have hComputableGt_3 := h.logRkBd (show 7 < 49 by norm_num)
  have hLevel := h.logRkBd (show 7 < 60 by norm_num)
  have hMapNat:K.logRk3 7 ≤ K.levelLam*K.logRk3 7 :=
    le_mul_of_one_le_left (h.logRkPos 7).le h.oneLeLevelLam
  have p₁:K.logRk3 4*K.logRk3 3 = K.logRk3 7*K.levelLam :=
    K.logRkId3 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.logRkPos 3).le
  have hLevelLamEqMulNonneg:0 ≤ K.levelLam*K.logRk3 7 := mul_nonneg hlev.le (h.logRkPos 7).le
  rw [f₄, e₁]
  linarith
/-- 验证差满足A.StepGen -/
theorem evalLeLevel (h:K.AddLevel) (hs:DepCardDep K dep τ) (x:sm6 (G.DepTight dep (ι → ℤ)))
    (hx:x.ForAllA a.Dep24) (hw:saMvP2 x ≤ K.Q) :
    A.StepGen (x.eval V.sub29) ∧ -d.deg (x.eval V.sub29) ≤ (K.Q:ℝ)^9*K.D₀ ∧
      ∀ N:ℕ, DependsRenaming.NatDeg2 K.level a.frame ((N:ℝ≥0) • L2F.ofLatEl (x.eval V.sub29))
        (N/(K.Q:ℝ)^15) (90*K.π) ((K.Q:ℝ)^9*K.μ) := by
  have hc:saMvP2 x*(3+1) ≤ K.Q^9 := by
    have := h.powBd56 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc':((saMvP2 x*(3+1):ℕ):ℝ) ≤ (K.Q:ℝ)^9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtE⟩ := DepPrimesDep.HasFderiv.eval h hs V.sub29 V.primesMat2 _ _ x
    (hx.mono fun i hi => (V.level8 h hs i hi).1) hc
  have hfix := a.evalGt22 V.primesMat2 x fun i =>
    a.levelIsExact i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.valNonneg10), fun P hP logHt8 E hE => ?_⟩⟩
  · nlinarith [h.valPos12]
  obtain ⟨real31, hd⟩ := hDepGtE P hP logHt8
  refine ⟨(N:ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.primesMat2 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).actFil g _ = _
    rw [GsGeo.sgAbsEq, arEq10 _ g (hfix P hP real31 E hE.1 g hg)]
  · rw [AGG.resE, RMA.distE, AGG.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [L2F.InfEqLeftStep.dist19]
    exact (hd E hE).trans (powBd1641 (by linarith [h.starPosBdLe])
      (by exact_mod_cast hw))
set_option maxRecDepth 4096 in
/-- 用和控制degLog -/
theorem degLeMat (h:K.AddLevel) (hs:DepCardDep K dep τ) (ω:ι → ℝ≥0)
    (p:A.X a.q) (x:sm6 (G.DepTight dep (ι → ℤ))) (hω: ∀ l, ω l ≤ 1) (hp:(A.pl a.q).intE p = 0)
    (log154:LevelDepH K a.q a.Λ a.frame ω p) (hx:x.ForAllA a.Dep24) (hw:saMvP2 x ≤ K.Q) :
    PrimesStep.degLog d a.q p (x.eval V.sub29) ≤
      K.J*cPair (L2F.ofLatEl (x.eval V.sub29)).negShift (V.rep 0 fun β => ω (G.InrD.submatId β)).negShift +
        K.logRk3 3*K.J := by
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep_spec 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.rep3 0 (fun β => ω (G.InrD.submatId β))
  generalize V.rep 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDeg2, hLam_21⟩ := V.evalLeLevel h hs x hx hw
  generalize x.eval V.sub29 = T at hPtSmBd hNatDeg2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrt22⟩ := h.logRkBd3
  generalize ⌈K.logRk3 4⌉₊ = k at hk₁ hk₂ hk₀ sqrt22
  have hQ:1 ≤ K.Q^10 := h.oneLePow3 10
  have hlowAux:K.level.NumHt3 y := (hrp.1.monoLeRight h hQ).low h
  have hind := LevelLevel.valPosPrGe h k hPtSmBd hNatDeg2 sqrt22 hrp.1
  have hLevelEqLow:K.level.NumHt3 ((k:ℝ≥0) • L2F.ofLatEl T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := log154 y (hrp.mono h (h.logRkBd2 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, shift6, -, -, primesH5, -⟩ :=
    DependsRenaming.lawMass smMes maxCard SADifferentiable.leRflPrimes
  have hπ:0 ≤ K.π := h.arithmeticOrder.1.le
  have hμ := h.valNonneg10
  have hLevel2 := primesH5 K.level a.frame y _ _ _ (K.logRk3 60) (10*K.π) K.μ (hrp.levelA h) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevel3 := primesH5 K.level a.frame _ _ _ _ (k/(K.Q:ℝ)^15) (10*K.π) ((K.Q:ℝ)^9*K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm:K.μ+(K.Q:ℝ)^9*K.μ+K.level.rootAck2 ≤ (K.Q:ℝ)^10*K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.powBd37 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.powBd51 9) hμ
    linarith [h.lamBinEnt2.2.1]
  have hsh := primesH5 K.level a.frame _ _ _ _ _ (10*K.π) ((K.Q:ℝ)^10*K.μ)
    (shift6 K.level a.frame y _ _ _ _ _ _ hLevel2 hLevel3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.logRkPos 60).le (by positivity)) (Real.sqrt_nonneg _)) hsh
  have hValueEqZero_15:k ≤ K.level.dimCond :=
    sqrt22.trans ((Nat.le_mul_of_pos_left _ (h.oneLePow3 60)).trans h.low.1)
  have hubAux := degLeLog d K.level.rkRkPos2.box K.level.hOneLeDim hValueEqZero_15 hfin hlowAux.2.1
      hPtSmBd a.intE hp
    h.valPos3.le (h.logRkPos 10).le hdist (hb y) htop hDx
  have hC:K.level.rootAck*(K.level.dimCond:ℝ)*Real.log (2*K.level.dimCond) ≤
      K.J*(1/(K.Q:ℝ)^60) := by
    have hR:(1:ℝ) ≤ K.level.dimCond := by exact_mod_cast K.level.hOneLeDim
    have diffExp:Real.log (2*K.level.dimCond) ≤ 2*K.level.dimCond :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.rootAck*(K.level.dimCond:ℝ)*Real.log (2*K.level.dimCond)
        ≤ K.level.rootAck*K.level.dimCond*(2*K.level.dimCond) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.level.rkRkPos2.nonneg (by linarith))
      _ = 2*K.level.rootAck*(K.level.dimCond:ℝ)^2 := by ring
      _ ≤ K.J/(K.Q:ℝ)^60 := h.powLeAdd
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul h k _ _ hk₁ hk₂ hnx
    (addBd684 y T k)) h.valPos3.le
  have htrAux: √(8*(K.level.dimCond:ℝ)*K.level.η) = K.level.dim2 := rfl
  rw [htrAux] at hubAux
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀:(0:ℝ) < k)
  linarith
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M42109 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 用外延性证ZMod为单位 -/
private theorem isUnitMod3 {q P:Nat.Primes} (h:P ≠ q) (k:ℕ) :
    IsUnit (((q:ℕ):ZMod ((P:ℕ)^k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k
set_option maxRecDepth 4096 in
/-- 由mem_ofPred_eq推得levelFld -/
theorem levelFld (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (R:DepDep K dep τ) (q:Nat.Primes) (m:ℕ) (g:sgEquiv)
    (hoff:ExpBdH (sm91 g R.Z) (sm211 (univA K dep τ (((q:ℕ):ℤ)^m)) R.Z) (K.π
        / 4)) :
    DependsRenaming.SmMod30 K.level R.I R.fldE g⁻¹ (10*K.π) 1 := by
  set u:ℤ := ((q:ℕ):ℤ)^m
  set L:mat2 dep → sm63 :=
      fun β ω => sm211 (univA K dep τ u) R.Z (matDep6 K dep τ β) ω
  have hπ:0 < K.π := h.arithmeticOrder.1
  obtain ⟨B, hB, hallAux⟩ := (LevelLevel.level3 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (smCond16 R.Z (dep35 K dep) 0 R.hElimGt Function.Embedding.inr)
    (fun α => (depBd10 h (.inr α)).2) (cardBd13 h hs).2.2).1
  have hDepGt:ExpBdH L (sm91 g R.fldE) (K.π/4) :=
    sm13 _ _ _ (sm11 _ _ _ hoff fun β v => v (matDep6 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP logHt8 => ?_⟩
  · have:((insert q B).card:ℝ) ≤ B.card+1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have real31:P ≠ q := fun e => logHt8 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, dist12⟩ := hallAux P hP fun h => logHt8 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (DependsRenaming.lawMass smMes maxCard
      SADifferentiable.leRflPrimes).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInr α) R.disjointSpan dist12
  let U := (isUnitMod3 real31 n).unit^m
  let f:InrD dep → (DepCarrier2 K dep → ℤ) → ℤ := fun β => (univEqInl hs u β).choose
  let Y:ResGeo.ExpDep.SzCarrier2 R.I → DepCarrier2 K dep → ℤ :=
    fun c x => R.Z (.inl x) (extendZero R.I c)
  let w:mat2 dep → (ZMod ((P:ℕ)^n))ˣ := fun α =>
    if α.2 then 1 else U^dep29 K τ (G.InrD.submatId α.1)
  let s:ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep → ZMod ((P:ℕ)^n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c):ℤ):ZMod ((P:ℕ)^n))
  let e:ResGeo.ExpDep.SzCarrier2 R.I →
      (mat2 dep → ZMod ((P:ℕ)^n)) ≃ (mat2 dep → ZMod ((P:ℕ)^n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁:mat2 dep → MSS → ZMod ((P:ℕ)^n) := fun α ω =>
    e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key: ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω:ℤ):ZMod ((P:ℕ)^n))) → ∀ β,
      E₁ β ω = ((L β ω:ℤ):ZMod ((P:ℕ)^n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY:Y (ResGeo.smSz R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x) ω
      change s (ResGeo.smSz R.I ω) (β, false)+(w (β, false):ZMod ((P:ℕ)^n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, sm211, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (univEqInl hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (ResGeo.smSz R.I ω) (β, true)+(w (β, true):ZMod ((P:ℕ)^n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, sm211, matDep6, univA]
  have hCoeffMemBd:ZMod2 ((P:ℕ)^n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hMonoE := locZMod _ (sm91 g R.fldE) E₁ _ (addLeAdd _ _ _ E₁ K.π (K.π /
      4) hCoeffMemBd hDepGt)
    (fun β => (R.hElimGt.1 (matDep6 K dep τ β)).locA g) g⁻¹
  have hback:sm91 g⁻¹ (sm91 g R.fldE) = R.fldE := by
    funext β
    change moveVar (g⁻¹*g) (R.fldE β) = R.fldE β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoE
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), expBd70 _ _ _ _ _ hMonoE (by linarith), ?_⟩
  have hfix:(fun ω α => moveVar g⁻¹⁻¹ (moveVar g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g⁻¹⁻¹*g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
set_option maxRecDepth 4096 in
/-- 线性组合证积的上下界 -/
private theorem mulLeLog17 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (hg:Val4 R q m) (l:ι) :
    τ l*K.J ≤ (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ∧
      (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ≤ 2*K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := oneLePow4 hs l
  have inl57:(0:ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr':(dep29 K τ l:ℝ) ≤ (K.Q:ℝ)^13+1 := by exact_mod_cast hr
  have hQ := h.powBd37 (i := 0) (j := 13) (by norm_num)
  have hJA:(K.Q:ℝ)^13*K.level2 = K.J := h.pow81
  have hb:(K.Q:ℝ)^13*(K.J/(K.Q:ℝ)^60) = K.J/(K.Q:ℝ)^47 :=
    h.pow64 K.J (by norm_num)
  have hb':100*(K.J/(K.Q:ℝ)^47) ≤ K.level2 :=
    h.powBd113 h.valPos3.le (by norm_num)
  have hX := h.powLeLog.1
  have hL := h.valPos36
  rw [Nat.cast_mul, mul_comm (m:ℝ), mul_assoc]
  have hx0:0 ≤ (m:ℝ)*Real.log (q:ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.powBd3 13).le inl57]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith:_ ≤ K.level2)) hx0 (by positivity)]
/-- 由单调性估计指数的下界 -/
private theorem expDep (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (hg:Val4 R q m) {z:ι → ℤ}
    (hz:Exp31 K q (fun l => m*dep29 K τ l) z) (β:InrD dep) :
    |(z (G.InrD.submatId β):ℝ)| * Real.exp (dep35 K dep (.inr (β, true))+K.real15) ≤
      Real.exp (dep35 K dep (matDep6 K dep τ (β, false))) := by
  set r := dep29 K τ (G.InrD.submatId β)
  have hW:dep35 K dep (matDep6 K dep τ (β, false)) = K.real22+r*K.level2 :=
    depEqAdd β (oneLePow4 hs _).2.1
  have hr:(1:ℝ) ≤ r := by exact_mod_cast (oneLePow4 hs _).1
  have hq:(0:ℝ) < (q:ℕ) := Nat.cast_pos.2 q.2.pos
  have hpowA:((q:ℕ):ℝ)^(m*r) ≤ Real.exp (r*K.level2) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.powLeLog.1))
      (by positivity:(0:ℝ) ≤ r)
    linarith
  rw [hW, show dep35 K dep (.inr (β, true)) = K.real15 from rfl]
  calc |(z (G.InrD.submatId β):ℝ)| * Real.exp (K.real15+K.real15)
      ≤ Real.exp (r*K.level2)*Real.exp (K.J/(K.Q:ℝ)^12) *
          Real.exp (K.real15+K.real15) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.real22+r*K.level2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.powLeLog.2.2.2.1]
/-- 用sm11推出ExpBdH -/
theorem relativeGtInl (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    (∀ l, τ l*K.J ≤ (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ∧
        (m*dep29 K τ l:ℕ)*Real.log (q:ℕ) ≤ 2*K.J) ∧
      ∃ mv:(ι → ℤ) → sgEquiv, mv 0 = 1 ∧
        ∀ z, Exp31 K q (fun l => m*dep29 K τ l) z →
          ExpBdH (sm91 (mv z) R.Z) (sm211 (dep52 K dep τ z) R.Z) K.π ∧
            ExpBdH (sm91 (mv z) R.fldE) (G.rkE dep z R.fldE) K.π := by
  refine ⟨hg.mulLeLog17 h hs, ?_⟩
  have hsep:InjTop (fun β:InrD dep => matDep6 K dep τ (β, false))
      fun β => (.inr (β, true):DepCarrierCarrier K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (injDep hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (injDep hs e)).2⟩
  have hex: ∀ z, ∃ g:sgEquiv, Exp31 K q (fun l => m*dep29 K τ l) z →
      ExpBdH (sm91 g R.Z) (sm211 (dep52 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz:Exp31 K q (fun l => m*dep29 K τ l) z
    · obtain ⟨g, hg'⟩ := h.exSgTopBot (fun β => z (G.InrD.submatId β)) hsep hs.hCardBd10
        R.hElimGt (hg.expDep h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.arithmeticOrder.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key:ExpBdH (sm91 (if z = 0 then 1 else (hex z).choose) R.Z)
      (sm211 (dep52 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e:sm211 (dep52 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [sm211, dep52, topBot5]
      rw [e, show sm91 1 R.Z = R.Z from rfl]
      simp [ExpBdH, ResGeo.eventProb, h.arithmeticOrder.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e:G.rkE dep z R.fldE =
      fun α ω => sm211 (dep52 K dep τ z) R.Z (matDep6 K dep τ α) ω := by
    funext α ω
    have e := congrFun (depEqRk hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.rkE, DepDep.fldE, sm211] using e.symm
  rw [e]
  exact sm11 _ _ _ key fun α v => v (matDep6 K dep τ α)
end Val4
end ExpBd.PrLevels
end
end

/- P.M19756 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
/-- 推出Q^19≤2^(19*(Nat.log 2 Q+1)) -/
private theorem powLeLog30 (Q:ℕ):Q^19 ≤ 2^(19*(Nat.log 2 Q+1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19
/-- 用Q^50控制积 -/
private theorem logLePow69 {Q:ℕ} (hQ:16 ≤ Q) :
    2^(2*(19*(Nat.log 2 Q+1)))*2 ≤ Q^50 := by
  have h₁:2^(Nat.log 2 Q+1) ≤ 2*Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂:2^39 ≤ Q^12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2^(2*(19*(Nat.log 2 Q+1)))*2 = (2^(Nat.log 2 Q+1))^38*2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2*Q)^38*2 := by gcongr
    _ = 2^39*Q^38 := by ring
    _ ≤ Q^12*Q^38 := by gcongr
    _ = Q^50 := by ring
set_option maxRecDepth 4096 in
/-- 构造LevelLog所需见证 -/
theorem fld11 (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m) :
    LevelLog K q (R.iffLinIndepSubm q m) R.fldE := by
  intro y e hy he hLevelFrame
  set Λ := R.iffLinIndepSubm q m
  obtain ⟨g, hoff, hdist⟩ := hg.locNonneg h hs
  obtain ⟨-, -, -, -, finish7, -, -, leMod2, -⟩ := DependsRenaming.lawMass smMes
      maxCard SADifferentiable.leRflPrimes
  have hsym:DependsRenaming.SmRes K.level R.I (g • y) e ((K.Q:ℝ)^10*K.μ+1) := by
    simpa using leMod2 K.level R.I R.fldE g⁻¹ y e _ _ 1 hLevelFrame
      (levelFld h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm:radius (g • y).negShift = radius y.negShift := LevelLevel.levelEq2 g hy.1
  have hY:0 ≤ radius y.negShift := valNN _
  have hQ:16 ≤ K.Q := le_trans (by norm_num) h.hLe_4
  have hk₁ := powLeLog30 K.Q
  have hk₂ := logLePow69 hQ
  have hk₃:2*(19*(Nat.log 2 K.Q+1)) ≤ 38*K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19*(Nat.log 2 K.Q+1) = k at hk₁ hk₂ hk₃
  have hAlgNeHinj:(K.Q:ℝ)^19 ≤ 2^k := by exact_mod_cast hk₁
  have hTotalDeg:(2:ℝ)^(2*k)*2 ≤ (K.Q:ℝ)^50 := by exact_mod_cast hk₂
  have hMul467:((2*k:ℕ):ℝ) ≤ 38*K.Q := by exact_mod_cast hk₃
  have hNNRealEqBy: √2^(2*k) = 2^k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have isLt6:2^(2*k)*(K.Q^10*K.ρ) ≤ K.level.dimCond :=
    calc 2^(2*k)*(K.Q^10*K.ρ) ≤ K.Q^50*(K.Q^10*K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q^60*K.ρ := by ring
      _ ≤ K.level.dimCond := h.low.1
  have hD := h.valPos12
  have hρ:(1:ℝ) ≤ K.ρ := by exact_mod_cast h.matZEqPow
  have hX:(1:ℝ) ≤ (K.Q:ℝ)^10*K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.powBd51 10) hρ
  have hc:2*K.level.rootAck*(K.level.dimCond:ℝ)^2 ≤ (K.Q:ℝ)^10*K.ρ *
      K.D₀ :=
    calc _ ≤ K.J/(K.Q:ℝ)^60 := h.powLeAdd
      _ ≤ K.J := div_le_self h.valPos3.le (h.powBd51 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q:ℝ)^10*K.ρ*K.D₀ := le_mul_of_one_le_left hD.le hX
  have hMaxBd2:(2:ℝ)^(2*k)*((K.Q:ℝ)^10*K.ρ*K.D₀ +
      2*K.level.rootAck*(K.level.dimCond:ℝ)^2) ≤ K.level.ackCondition :=
    calc _ ≤ (2:ℝ)^(2*k)*(2*((K.Q:ℝ)^10*K.ρ*K.D₀)) := by gcongr; linarith
      _ = (2:ℝ)^(2*k)*2*((K.Q:ℝ)^10*K.ρ*K.D₀) := by ring
      _ ≤ (K.Q:ℝ)^50*((K.Q:ℝ)^10*K.ρ*K.D₀) := by gcongr
      _ = (K.Q:ℝ)^60*K.ρ*K.D₀ := by ring
      _ ≤ K.level.ackCondition := h.low.2.1
  have hcard:(K.Q:ℝ)^10*K.μ+1+2*((2*k:ℕ):ℝ)*K.level.rootAck2 <
      K.level.idealNeZero.card := by
    apply h.xLtLevel
    have e₁ := h.powBd37 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.powBd37 (i := 10) (j := 60) (by norm_num)
    have e₃:2*((2*k:ℕ):ℝ)*K.level.rootAck2 ≤ 2*(38*K.Q)*K.μ := by
      gcongr
      exacts [h.lamBinEnt2.1, h.lamBinEnt2.2.1]
    rw [pow_one] at e₁
    nlinarith [h.powBd51 10, h.oneBd22, h.starPos]
  have ha:0 ≤ (K.Q:ℝ)^8*K.levelLam*K.J := by
    have := h.levelLamPos; have := h.valPos3; positivity
  have ha':0 ≤ K.logRk3 60*K.J := mul_nonneg (h.logRkPos 60).le h.valPos3.le
  have main := finish7 K.level R.I _ _ _ _ (hg.val5 h hs) ha ha'
    (div_nonneg h.valPos3.le (h.powBd3 60).le) h.lamBinEnt2.1 (2*k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 isLt6 hMaxBd2 hsym he hcard
  rw [hNNRealEqBy, hnorm] at main
  have hvol:(A.pl q).intE Λ = 0 := ((A.pl q).intgIdL ((m:ℝ≥0) • R.y₀) 0).2.1
  have hInt2:(A.pl q).intE (g • Λ) = 0 := (A.intE3 q g _).1.trans hvol
  have hinv:PrimesStep.log34 d q (g • Λ) (g • y) = PrimesStep.log34 d q Λ y :=
    (PrimesStep.degAct A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((PrimesStep.hnPolyLog A d q _ _ hInt2 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have homMove:Real.log (q:ℕ)*(radius y.negShift*dist (g • Λ) Λ) ≤
      2*K.logRk3 11*K.J*radius y.negShift :=
    calc _ ≤ Real.log (q:ℕ)*(radius y.negShift*(m*(2*(K.Q:ℝ)^2*K.levelLam))) := by
          gcongr
      _ = (m*Real.log (q:ℕ))*(2*(K.Q:ℝ)^2*K.levelLam)*radius y.negShift := by ring
      _ ≤ K.level2*(2*(K.Q:ℝ)^2*K.levelLam)*radius y.negShift := by
          have := h.levelLamPos
          gcongr
          linarith [hg.hi, h.powLeLog.1]
      _ = 2*K.logRk3 11*K.J*radius y.negShift := by
          have h₁ := K.logRk2 0
          rw [zero_add, K.logEqLam2] at h₁
          rw [← h.logRkE (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2*(K.Q:ℝ)^2*radius y.negShift)*h₁
  have hJA := h.valPos3
  have hE: ∀ {i j:ℕ}, i ≤ j → K.logRk3 j*K.J ≤ K.logRk3 i*K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.logRkBd2 hij) hJA.le
  have hEImpl: ∀ {i j:ℕ}, i < j → 100*(K.logRk3 j*K.J) ≤ K.logRk3 i*K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.logRkBd hij) hJA.le
  have c₀:(K.Q:ℝ)^8*K.levelLam*K.J/2^k ≤ K.logRk3 11*K.J :=
    calc _ ≤ (K.Q:ℝ)^8*K.levelLam*K.J/(K.Q:ℝ)^19 :=
          div_le_div_of_nonneg_left ha (h.powBd3 19) hAlgNeHinj
      _ = K.logRk3 11*K.J := by
          have := h.starPos.ne'
          rw [K.logEqLam]
          field_simp
  have c₁:((K.Q:ℝ)^8*K.levelLam*K.J/2^k+2*(K.logRk3 60*K.J) +
      2*K.logRk3 11*K.J)*radius y.negShift ≤ K.logRk3 10*K.J*radius y.negShift := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), hEImpl (i := 10) (j := 11) (by norm_num),
      mul_pos (h.logRkPos 11) hJA]
  have hB:4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
      2*(K.logRk3 60*K.J)) ≤ (K.Q:ℝ)^11*K.levelLam*K.J := by
    have hP:0 < K.levelLam*K.J := mul_pos h.levelLamPos hJA
    have b₁:K.logRk3 60*K.J ≤ (K.Q:ℝ)^8*K.levelLam*K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.logEqLam2] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.powBd51 8))).trans_eq (by ring)
    have b₂ := h.powBd37 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.powBd37 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152*K.Q)*(3*((K.Q:ℝ)^8*K.levelLam*K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456*(K.Q:ℝ)^9*(K.levelLam*K.J) := by ring
      _ ≤ (K.Q:ℝ)^11*(K.levelLam*K.J) := by
          gcongr
          linarith [h.powBd3 9]
      _ = (K.Q:ℝ)^11*K.levelLam*K.J := by ring
  have c₂:4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
      2*(K.logRk3 60*K.J))*K.level.dim2 ≤ K.logRk3 49*K.J :=
    calc _ ≤ 4*((2*k:ℕ):ℝ)*((K.Q:ℝ)^8*K.levelLam*K.J +
          2*(K.logRk3 60*K.J))*(1/(K.Q:ℝ)^60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q:ℝ)^11*K.levelLam*K.J*(1/(K.Q:ℝ)^60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.logRk3 49*K.J := by
          have := h.starPos.ne'
          rw [K.logEqLam]
          field_simp
  have c₃:K.logRk3 49*K.J+K.J/(K.Q:ℝ)^60 ≤ K.logRk3 40*K.J := by
    have f:K.J/(K.Q:ℝ)^60 ≤ K.logRk3 60*K.J := by
      rw [K.logEqLam, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left hJA.le h.oneLeLevelLam
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      hEImpl (i := 40) (j := 41) (by norm_num), mul_pos (h.logRkPos 41) hJA]
  linarith [mul_le_mul_of_nonneg_right hB he]
end Val4
end ExpBd.PrLevels
end
end

/- P.M11911 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 层级中半径不超过一 -/
private theorem oneBd281 (A:AGG) (q:Nat.Primes) (T:A.M.Sub Unit) :
    radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  refine (L2F.rBd2 hm (L2F.ofLatEl T)).trans ((sq_le_one_iff₀ (valNN _)).1 ?_)
  exact (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
/-- 用degLog控制差 -/
private theorem degLogBd {A:AGG} (d:ArakDeg A) {q:Nat.Primes} {p:A.X q}
    (hp:(A.pl q).intE p = 0) {T T':A.M.Sub Unit} (hdegAux:d.deg T' = d.deg T) :
    PrimesStep.degLog d q p T-Real.log (q:ℕ)*(√(RLat.rkDist T T')*dist p L2Pt.o) ≤
        PrimesStep.degLog d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((PrimesStep.sumBd.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [PrimesStep.degLog, hdegAux]
  linarith
/-- 清分母时用积控制对数 -/
private theorem logLeMul7 {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n}
    (h:K.AddLevel) {q:Nat.Primes} {δ r:ℝ} (hδ:δ ≤ 1/(K.Q:ℝ)^30) (hr0:0 ≤ r)
    (hr:Real.log (q:ℕ)*r ≤ (K.Q:ℝ)^8*K.levelLam*K.J) :
    Real.log (q:ℕ)*(√δ*r) ≤ K.logRk3 7*K.J := by
  have hs: √δ ≤ 1/(K.Q:ℝ)^15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have diffExp:0 ≤ Real.log (q:ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.powBd3 7).ne'
  calc Real.log (q:ℕ)*(√δ*r) = √δ*(Real.log (q:ℕ)*r) := by ring
    _ ≤ 1/(K.Q:ℝ)^15*((K.Q:ℝ)^8*K.levelLam*K.J) :=
        mul_le_mul hs hr (mul_nonneg diffExp hr0) (by positivity)
    _ = K.logRk3 7*K.J := by
        rw [K.logEqLam, show (K.Q:ℝ)^15 = (K.Q:ℝ)^8*(K.Q :     ℝ)^7 by ring]
        field_simp
/-- 用商控制RLat.rkDist -/
private theorem powBd1890 {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type}
    [Fintype ι] [DecidableEq ι] {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
    {a:DepPrimesDep K dep τ} (h:K.AddLevel) (hs:DepCardDep K dep τ) {T T':A.M.Sub Unit}
    {U:primesSm A n (mat2 dep)} (hT:a.HasFderiv T U (1/(K.Q:ℝ)^32) 3)
    (hT':a.HasFderiv T' U (1/(K.Q:ℝ)^32) 3):RLat.rkDist T T' ≤ 1/(K.Q:ℝ)^30 := by
  have hc:3+3 ≤ K.Q^9 := by
    have := h.powBd56 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have relIdx2:1/(K.Q:ℝ)^60 ≤ 1/(K.Q:ℝ)^32 :=
    one_div_le_one_div_of_le (h.powBd3 32) (h.powBd81 (by norm_num))
  have hPowBd74 := h.powBd113 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos:0 ≤ 1/(K.Q:ℝ)^32 := by positivity
  linarith [hT.powBd464 h hs hT' hc]
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
/-- 清分母时用积控制a.degLog -/
theorem degLeRk (h:K.AddLevel) (hs:DepCardDep K dep τ) (z:ι → ℤ)
    (x:sm6 (G.DepTight dep (ι → ℤ))) (hz:a.NatAbsMin z) (hx:x.ForAllA a.Dep24)
    (hw:saMvP2 x ≤ K.Q):a.degLog z (x.eval V.sub29) ≤ K.logRk3 2*K.J := by
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := V.evalLeLevel h hs x hx hw
  set T := x.eval V.sub29
  set g := a.move z
  set y:A.M.F := ((1:ℕ):ℝ≥0) • L2F.ofLatEl T
  have hy:K.ArHyperbolic9 y := (LevelLevel.valPosPrGe h 1 injectiveWord hdegAux h.matZEqPow
    ((LevelLevel.evalIffZeroMul h).mono h zero_le_one)).1
  have hsh:DependsRenaming.NatDeg2 K.level a.frame (g⁻¹ • y) (1/(K.Q:ℝ)^15) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    refine locRk K.level a.hElimGt.1 (a.im2 z hz) ?_
    refine DependsRenaming.sm9 maxCard K.level a.frame y _ _ _ _ _ _ (hLevelFrame 1)
      (by norm_num) (by linarith [h.arithmeticOrder.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.powBd81 (by norm_num)) h.valNonneg10
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) hsh
  have hΛ:(A.pl a.q).intE (g • a.Λ) = 0 := (A.intE3 a.q g a.Λ).1.trans a.intE
  have hSpanGtWithLp := (PrimesStep.sumBd.evalE25 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toGsGeo.actFil g (g⁻¹ • y) = y from smul_inv_smul g y,
    (PrimesStep.sumBd.succBoxMem A d a.q _ hΛ).1] at hSpanGtWithLp
  have hn:radius (g⁻¹ • y).negShift ≤ 1 := by
    rw [LevelLevel.levelEq2 g⁻¹ hy.1, L2F.eqNeSimpEq, val3]
    simpa using oneBd281 A a.q T
  have hJA := h.valPos3
  have e₁:K.logRk3 10*K.J*radius (g⁻¹ • y).negShift ≤ K.logRk3 10*K.J :=
    mul_le_of_le_one_right (mul_pos (h.logRkPos 10) hJA).le hn
  have e₂:(K.Q:ℝ)^11*K.levelLam*K.J*(1/(K.Q:ℝ)^15) = K.logRk3 4*K.J := by
    have := (h.powBd3 4).ne'
    rw [K.logEqLam, show (K.Q:ℝ)^15 = (K.Q:ℝ)^11*(K.Q:ℝ)^4 by ring]
    field_simp
  have e₃:K.logRk3 10+K.logRk3 4+K.logRk3 40 ≤ K.logRk3 2 := by
    linarith [h.logRkBd2 (i := 4) (j := 10) (by norm_num),
      h.logRkBd2 (i := 4) (j := 40) (by norm_num),
      h.logRkBd (i := 2) (j := 4) (by norm_num), h.logRkPos 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at hSpanGtWithLp
  change PrimesStep.degLog d a.q (g • a.Λ) T ≤ _
  linarith
/-- 用a.degLog控制相反数 -/
theorem logRkLeLog (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (z:ι → ℤ) (x:G.DepTight dep (ι → ℤ)) (hz:a.NatAbsMin z) (hx:a.Dep24 x)
    (hcaseA:x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ Exp19 K a.q a.natural13 x.y)) :
    -(K.logRk3 2*K.J) ≤ a.degLog z (V.sub29 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have depH7: -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ T₀ := V.hLe_43 _ _ _
      hW.1
  have hadm0:a.NatAbsMin 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have honeA: ∀ T, PrimesStep.sub99 A (a.move 0) T = T := fun T => by
    rw [a.evalIff2]
    exact A.act.one Unit T
  have htrAux := V.repStep h hs
  have hT0Aux := htrAux (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.im2 0 hadm0)
  simp only [honeA] at hT0Aux
  have hinv: ∀ g:sgEquiv, PrimesStep.degLog d a.q (g • a.Λ) (PrimesStep.sub99 A g T₀) =
      PrimesStep.degLog d a.q a.Λ T₀ :=
    fun g => (PrimesStep.sumBd.evalE25 A d a.q g a.Λ).2.1 T₀ hT0Aux.1.1
  have hdegAux: ∀ g:sgEquiv, d.deg (PrimesStep.sub99 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ hT0Aux.1.1
  have hJA := h.valPos3
  have hsum:K.logRk3 4+K.logRk3 7+K.logRk3 10 ≤ K.logRk3 2 := by
    linarith [h.logRkBd2 (i := 4) (j := 7) (by norm_num),
      h.logRkBd2 (i := 4) (j := 10) (by norm_num),
      h.logRkBd (i := 2) (j := 4) (by norm_num), h.logRkPos 4]
  have hMulLeNonnegRight33 := mul_le_mul_of_nonneg_right hsum hJA.le
  have h7 := mul_pos (h.logRkPos 7) hJA
  have h10Aux := mul_pos (h.logRkPos 10) hJA
  change -(K.logRk3 2*K.J) ≤ PrimesStep.degLog d a.q (a.move z • a.Λ)
      (PrimesStep.sub99 A (a.move x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmAux⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, honeA]
    have hd := powBd1890 h hs ((htrAux (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.im2 z hz)).2 hst) (hT0Aux.2 hst)
    have hc := degLogBd d ((A.intE3 a.q (a.move z) a.Λ).1.trans a.intE)
      (hdegAux (a.move z)).symm
    rw [hinv] at hc
    have hdist:dist (a.move z • a.Λ) L2Pt.o = dist a.Λ L2Pt.o := by
      calc dist (a.move z • a.Λ) L2Pt.o
          = dist (a.move z • a.Λ) (a.move z • (L2Pt.o:A.X a.q)) := by
            rw [(A.intE3 a.q (a.move z) L2Pt.o).2]
        _ = dist a.Λ L2Pt.o := dist_smul _ _ _
    have hm := logLeMul7 h hd (r := dist (a.move z • a.Λ) L2Pt.o) dist_nonneg
      (by rw [hdist]; exact a.evalBd)
    linarith
  · rw [hz0Aux, a.evalIff2, one_smul]
    obtain ⟨g, hSmall_11, hoff⟩ := a.small x.y hsmAux
    have hd := powBd1890 h hs (htrAux g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (htrAux (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.im2 x.y hxa)).1
    have hc := degLogBd d a.intE ((hdegAux (a.move x.y)).trans (hdegAux g).symm)
    have hm := logLeMul7 h hd (r := dist a.Λ L2Pt.o) dist_nonneg a.evalBd
    have homMove := (abs_le.1 ((PrimesStep.sumBd.lipschitz A d a.q a.Λ (g • a.Λ) a.intE
      ((A.intE3 a.q g a.Λ).1.trans a.intE)).1 (PrimesStep.sub99 A g T₀))).1
    rw [hinv, dist_comm] at homMove
    linarith
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end
