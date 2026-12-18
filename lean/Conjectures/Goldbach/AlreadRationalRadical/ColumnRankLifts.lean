import Conjectures.Goldbach.AlreadRationalRadical.ParallelogramBounds
import Conjectures.Goldbach.AlreadRationalRadical.CoordinateRenamings
import Conjectures.Goldbach.AlreadRationalRadical.GeneratedSystemRanks
import Conjectures.Goldbach.AlreadRationalRadical.WeightedPolynomialDuality

/-! 研究缩放列对积分秩的影响，并在条件允许时将系统提升到素数阶剩余域上。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M89238 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 要求逐行具备单位列 -/
def GsReal [DecidableEq ρ] (v:Matrix ρ κ ℤ):Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0
/-- 用差定义stepCard -/
def stepCard (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) (b:ℝ):ℝ :=
  FMS.rank (colSpan v fun i => (y i).step (b-β i))-if b < 0 then (Fintype.card ρ:ℝ) else 0
/-- 用积分定义jd -/
def jd (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ):ℝ := ∫ b, stepCard v y β b
/-- 核对colSpan与isUnitGtElim相等 -/
theorem sms5 (v:Matrix ρ κ ℤ) (U:κ → M.Sub Unit):colSpan v U = SMS.Sub.isUnitGtElim (matZ K v) U :=
  (FMS.sms7 (matZ K v) U).symm
/-- 用real定义gsReal -/
def gsReal (d b:ℝ):ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d*z}
/-- 取sub78为(y p.1).step p.2 -/
def sub78 {A:Type} (y:A → M.F) (p:A × ℝ):M.Sub Unit := (y p.1).step p.2
end APF
end
end

/- P.M85829 -/
section
open scoped BigOperators
noncomputable section
namespace APF.FromSupSum
open SMS.Sub FMS
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
/-- 高斯模型中有0≤rank A -/
theorem valNonneg5 (A:M.Sub ρ):0 ≤ rank A := CRL.padicNonneg A
/-- 比较rank在A和B处 -/
theorem powSucc {A B:M.Sub ρ} (h:A ≤ B):rank A ≤ rank B := strictrank.monotone h
/-- 用rank A-rank B控制差 -/
theorem infLeInfRightSm (t:Matrix ρ' ρ K) {A B:M.Sub ρ} (h:B ≤ A) :
    rank (M := M) (A.map t)-rank (M := M) (B.map t) ≤ rank A-rank B := by
  have := powSucc (inf_le_inf_right (comap t ⊥) h)
  linarith [rankMapKer t A, rankMapKer t B]
/-- 用rank A控制秩 -/
theorem subBd3 (t:Matrix ρ' ρ K) (A:M.Sub ρ):rank (M := M) (A.map t) ≤ rank A := by
  simpa only [SMS.Sub.subEqBot2, FMS.rank_bot, sub_zero] using infLeInfRightSm t (bot_le: ⊥ ≤ A)
/-- 改写证映射保持秩 -/
theorem addZero [DecidableEq ρ] {t:Matrix ρ' ρ K} {s:Matrix ρ ρ' K} (h:s*t = 1) (A:M.Sub ρ) :
    rank (M := M) (A.map t) = rank A := by
  rw [rankMapKer t A, comapSmEqBot h, inf_bot_eq, FMS.rank_bot, add_zero]
/-- 用RLat.rel A B控制RLat.rel -/
theorem relBd5 (t:Matrix ρ' ρ K) (A B:M.Sub ρ) :
    RLat.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ RLat.rel A B :=
  (sub_le_sub_left (powSucc (leInfInfLeLeftLe t A B)) _).trans (infLeInfRightSm t inf_le_left)
section
omit [Fintype κ] [Fintype κ']
/-- 用colSpan v U控制colImage -/
theorem scalarBd5 (v:Matrix ρ κ ℤ) (U:κ → M.Sub Unit) (i:κ) :
    colImage (fun j => (v j i:K)) (U i) ≤ colSpan v U := le_iSup (fun i => colImage (fun j => (v j i:K)) (U i)) i
/-- 高斯模型中有colSpan v U≤S -/
theorem sBd10 {v:Matrix ρ κ ℤ} {U:κ → M.Sub Unit} {S:M.Sub ρ}
    (h: ∀ i, colImage (fun j => (v j i:K)) (U i) ≤ S):colSpan v U ≤ S := iSup_le h
/-- 高斯模型中colSpan单调 -/
theorem monotone11 (v:Matrix ρ κ ℤ):Monotone (colSpan (M := M) v) :=
  fun _ _ h => iSup_mono fun i => scalarInc _ (h i)
/-- 高斯模型中colSpan为底元 -/
theorem leBotIffBd (v:Matrix ρ κ ℤ):colSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (sBd10 fun _ => (SMS.Sub.subEqBot2 _).le)
/-- 逐点得colSpan v U=⊤ -/
theorem top27 [DecidableEq ρ] {v:Matrix ρ κ ℤ} {U:κ → M.Sub Unit}
    (h: ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0):colSpan v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, hvAux⟩ := h j
  refine scalarBd5 v U i (scalarImIff.2 ⟨x j, hU ▸ xMemSub _, funext fun j' => ?_⟩)
  by_cases e:j' = j <;> simp [hvAux, e]
/-- 按定义证colSpan为顶元 -/
theorem topImp [DecidableEq ρ] {v:Matrix ρ κ ℤ} (hvAux:GsReal v):colSpan (M := M) v ⊤ = ⊤ :=
  top27 fun j => (hvAux j).imp fun _ h => ⟨rfl, h⟩
/-- 逐点，把映射化为colSpan -/
theorem mul349 (p:Matrix ρ' ρ ℤ) (v:Matrix ρ κ ℤ) (U:κ → M.Sub Unit) :
    (colSpan v U).map (matZ K p) = colSpan (p*v) U := by
  refine ((galConnectionSub2 (matZ K p)).l_iSup (f := fun i => colImage (fun j => (v j i:K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [scalarIm3]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- 将colSpan化为并 -/
theorem matEqInl2 (v:Matrix ρ κ ℤ) (v':Matrix ρ κ' ℤ) (U:κ ⊕ κ' → M.Sub Unit) :
    colSpan (Matrix.fromCols v v') U = colSpan v (fun i => U (.inl i)) ⊔ colSpan v' fun i => U (.inr i) :=
  iSup_sum
/-- 逐点证colSpan为底元 -/
theorem matEqBot8 (U:κ → M.Sub Unit):colSpan (0:Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (sBd10 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := scalarImIff.1 hx
    exact subIff3.2 (by funext j; simp))
/-- 将colImage值化为colImage w U -/
theorem matEqMul24 {q:K} (hq:q ≠ 0) (w:ρ → K) (U:M.Sub Unit):colImage (fun j => q*w j) U = colImage w U :=
  smulSmulEq hq.isUnit (Matrix.of fun j (_:Unit) => w j) U
end
/-- 用和式控制RLat.rel -/
theorem relBd75 (v:Matrix ρ κ ℤ) (U V:κ → M.Sub Unit) :
    RLat.rel (colSpan v U) (colSpan v V) ≤ ∑ i, RLat.rel (U i) (V i) := by
  rw [colSpan, ← Finset.sup_univ_eq_iSup]
  exact (RLat.relBd42 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (RLat.relBd _ (scalarBd5 v V i)).trans (relBd5 _ _ _))
/-- 用和式控制差 -/
theorem subLeRel (v:Matrix ρ κ ℤ) (U V:κ → M.Sub Unit) :
    rank (colSpan v U)-rank (colSpan v V) ≤ ∑ i, RLat.rel (U i) (V i) :=
  (sub_le_sub_left (powSucc inf_le_right) _).trans (relBd75 v U V)
/-- 逐项时用和式控制差 -/
theorem subLeSum2 (v:Matrix ρ κ ℤ) (U V:κ → M.Sub Unit) (h:V ≤ U) :
    rank (colSpan v U)-rank (colSpan v V) ≤ ∑ i, (rank (U i)-rank (V i)) := by
  refine (subLeRel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [RLat.rel, inf_eq_right.2 (h i)]
  rfl
/-- 线性组合，将rank展开为求和 -/
theorem matEqSum8 [DecidableEq ρ] (U:ρ → M.Sub Unit) :
    rank (colSpan (1:Matrix ρ ρ ℤ) U) = ∑ j, rank (U j) := by
  have up := subLeSum2 (1:Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := subLeSum2 (1:Matrix ρ ρ ℤ) ⊤ U le_top
  rw [topImp fun j => ⟨j, fun j' => Matrix.one_apply⟩, rankmass] at low
  simp only [leBotIffBd, Pi.bot_apply, FMS.rank_bot, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FMS.mass] at low
  linarith
omit [Fintype κ'] in
/-- 推出colSpan (v*q) U'≤colSpan v U -/
theorem mulBd94 (v:Matrix ρ κ ℤ) (q:Matrix κ κ' ℤ) {U:κ → M.Sub Unit} {U':κ' → M.Sub Unit}
    (h: ∀ i i', q i i' ≠ 0 → U' i' ≤ U i):colSpan (v*q) U' ≤ colSpan v U := by
  refine sBd10 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := scalarImIff.1 hx
  have e:(fun j => (((v*q) j i':ℤ):K) • w) = ∑ i, (q i i':K) • fun j => (v j i:K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (scalarBd5 v U i (scalarImIff.2 ⟨w, h i i' h₀ hw, rfl⟩))
section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v:Matrix ρ κ ℤ) (w:Matrix ρ κ' ℤ) (v':Matrix ρ' κ' ℤ)
  (U:κ ⊕ κ' → M.Sub Unit)
omit [DecidableEq ρ'] in
/-- 化简证核对colSpan对秩的影响 -/
private theorem mat602 (V:κ → M.Sub Unit) :
    rank (colSpan (Matrix.fromRows v (0:Matrix ρ' κ ℤ)) V) = rank (colSpan v V) := by
  have e:Matrix.fromRows v (0:Matrix ρ' κ ℤ) = Matrix.fromRows (1:Matrix ρ ρ ℤ) (0:Matrix ρ' ρ ℤ)*v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← mul349]
  refine addZero (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]
/-- 用秩控制和 -/
theorem inlLeMat:rank (colSpan v fun i => U (.inl i))+rank (colSpan v' fun i => U (.inr i)) ≤
    rank (colSpan (Matrix.fromBlocks v w 0 v') U) := by
  let p:Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image:(colSpan (Matrix.fromBlocks v w 0 v') U).map (matZ K p) = colSpan v' fun i => U (.inr i) := by
    rw [mul349, Matrix.fromCols_mul_fromBlocks, matEqInl2]
    simp [matEqBot8]
  have ker:colSpan (Matrix.fromRows v (0:Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      colSpan (Matrix.fromBlocks v w 0 v') U ⊓ comap (matZ K p) ⊥ := by
    refine le_inf ?_ (comapSmIff.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matEqInl2]
      exact le_sup_left
    · rw [mul349, Matrix.fromCols_mul_fromRows]
      simp [matEqBot8]
  rw [rankMapKer (matZ K p) (colSpan (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← mat602 (ρ' := ρ') v]
  exact add_le_add le_rfl (powSucc ker)
/-- 双向比较，将rank化为和 -/
theorem matEqInl3:rank (colSpan (Matrix.fromBlocks v 0 0 v') U) =
    rank (colSpan v fun i => U (.inl i))+rank (colSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (inlLeMat v 0 v' U)
  have e:Matrix.fromRows v (0:Matrix ρ' κ ℤ) = Matrix.fromRows (1:Matrix ρ ρ ℤ) (0:Matrix ρ' ρ ℤ)*v := by
    simp [Matrix.fromRows_mul]
  have e':Matrix.fromRows (0:Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0:Matrix ρ ρ' ℤ) (1:Matrix ρ' ρ' ℤ)*v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matEqInl2, e, e', ← mul349, ← mul349]
  refine le_trans (le_add_of_nonneg_right (valNonneg5 _)) ((rankinf _ _).trans_le ?_)
  exact add_le_add (subBd3 _ _) (subBd3 _ _)
end Blocks
end APF.FromSupSum
end
end

/- P.M05780 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA FromSupSum
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v:Matrix ρ κ ℤ}
/-- 验证高斯模型的IsL2Fil -/
theorem stepGt3 (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ) :
    IsL2Fil fun b => colSpan v fun i => (y i).step (b-β i) :=
  L2F.stepGt4 (monotone11 v) (topImp hvAux) (leBotIffBd v) (subLeSum2 v)
    fun i => (y i).shift (β i)
/-- 由L2F.ofIsFil构造sub98 -/
def sub98 (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ):L2F (M.Sub ρ) :=
  L2F.ofIsFil (fun b => colSpan v fun i => (y i).step (b-β i)) (stepGt3 hvAux y β)
/-- 按定义，把阶梯值化为colSpan -/
theorem step14 (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ) (b:ℝ) :
    (sub98 hvAux y β).step b = colSpan v fun i => (y i).step (b-β i) := rfl
/-- 用量化式刻画阶梯值 -/
theorem stepIffSubmSys (hvAux:GsReal v) {y:κ → M.F} {β:κ → ℝ} {b:ℝ} {S:M.Sub ρ} :
    (sub98 hvAux y β).step b ≤ S ↔ ∀ i, SMS.Sub.colImage (fun j => (v j i:K)) ((y i).step (b-β i)) ≤ S :=
  iSup_le_iff
omit [DecidableEq ρ] in
/-- 把totalRank化为基数 -/
theorem subEqCard3 (hm:M.mass = 1):totalRank (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ:ℝ), ← hm]
  exact FMS.rankmass
/-- 按定义，把stepCard化为差 -/
theorem step12 (hm:M.mass = 1) (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ) :
    stepCard v y β = fun b => val ((sub98 hvAux y β).step b)-if b < 0 then totalRank (M.Sub ρ) else 0 := by
  rw [subEqCard3 hm]
  rfl
/-- 把jd v y β化为mom1 -/
theorem stepEq2 (hm:M.mass = 1) (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ) :
    jd v y β = (sub98 hvAux y β).mom1 := by
  rw [jd, step12 hm hvAux, L2F.stepE7]
/-- 逐点，把sub98化为平移 -/
theorem addEqAbs (hvAux:GsReal v) (y:κ → M.F) (β:κ → ℝ) (c:ℝ) :
    sub98 hvAux y (fun i => β i+c) = (sub98 hvAux y β).shift c := by
  apply APF.L2F.ext
  funext b
  simp only [step14, L2F.natAbsEqStep, sub_sub, add_comm c]
/-- 证明sub98与数乘相容 -/
theorem mul310 (hvAux:GsReal v) (ξ:ℝ≥0) (y:κ → M.F) (β:κ → ℝ) :
    sub98 hvAux (fun i => ξ • y i) (fun i => ξ*β i) = ξ • sub98 hvAux y β := by
  apply APF.L2F.ext
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [step14, RMA.valEqZero3, NNReal.coe_zero, zero_mul, sub_zero, L2F.stepEqBot]
    split_ifs
    exacts [topImp hvAux, leBotIffBd v]
  · simp only [step14, L2F.stepBd h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]
/-- 线性组合估计阶梯值的上界 -/
theorem stepBd20 (hvAux:GsReal v) (y:κ → M.F) (β β':κ → ℝ) {s t:ℝ≥0} (hs:s ≠ 0) (ht:t ≠ 0)
    (hst:(s:ℝ)+t = 1) (c:ℝ):(sub98 hvAux y fun i => s*β i+t*β' i).step c ≤
      (APF.RMA.box (s • sub98 hvAux y β) (t • sub98 hvAux y β')).step c := by
  have hs':(0:ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht':(0:ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [L2F.stepEqIcc]
  refine le_iInf₂ fun c' hc' => (stepIffSubmSys hvAux).2 fun i => ?_
  obtain ⟨a, ha⟩: ∃ a, a = c-(s*β i+t*β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s*(a+β i)) (le_inf ?_ ?_)
  · rw [L2F.stepBd hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (stepIffSubmSys hvAux (y := y) (β := β) (b := a+β i)).1 le_rfl i
  · rw [L2F.stepBd ht]
    refine le_trans (SMS.Sub.scalarInc _ ((y i).anti ?_)) ((stepIffSubmSys hvAux).1 le_rfl i)
    have e:c = s*(a+β i)+t*(a+β' i) := by linear_combination -ha-a*hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']
end APF
end
end

/- P.M36620 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.FromSupSum
universe u
/-- 化简证明tendstoGt15 -/
theorem tendstoGt15 {I:Type*} {l:Filter I} {g:I → ℝ → ℝ} {G:ℝ → ℝ} (hg: ∀ i, Antitone (g i))
    (hG:Antitone G) (cont:ContinuousAt G 0)
    (h: ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low: ∀ {f:ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b-a)*f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high: ∀ {f:ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b-a)*f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    have hLe_2:0 < δ-0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' hLe_2).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) hLe_2.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0:ℝ)))).exists
    have hLe_2:0 < 0-δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' hLe_2)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) hLe_2.le
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 用秩定义stepA6 -/
def stepA6 (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) (b:ℝ):ℝ :=
  FMS.rank (colSpan v fun i => (y i).step (b-β i))
omit [Fintype κ] in
/-- 高斯模型中stepA6反单调 -/
theorem antitoneStep (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ):Antitone (stepA6 v y β) :=
  fun _ _ h => powSucc (monotone11 v fun i => (y i).anti (sub_le_sub_right h _))
/-- (stepA6 v y β) b点态连续 -/
theorem contStep (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) {b:ℝ}
    (h: ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b-β i)):ContinuousAt (stepA6 v y β) b := by
  have bound: ∀ c c', c ≤ c' → stepA6 v y β c-stepA6 v y β c' ≤
      ∑ i, |val ((y i).step (c-β i))-val ((y i).step (c'-β i))| := fun c c' hc =>
    (subLeSum2 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b-β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (antitoneStep v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (antitoneStep v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)
variable [DecidableEq ρ]
omit [Fintype ρ] [Fintype κ] in
/-- 构造GsReal所需见证 -/
theorem matCols2 (v:Matrix ρ κ ℤ):GsReal (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩
omit [Fintype κ] in
/-- 分类，把stepA6化为基数 -/
theorem stepEqCard2 (hm:M.mass = 1) (v:Matrix ρ κ ℤ) {y:κ ⊕ ρ → M.F} (hy: ∀ j, y (.inr j) = 0)
    (β:κ → ℝ) (φ b:ℝ):stepA6 (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ:ℝ) else stepA6 v (fun i => y (.inl i)) β b := by
  simp only [stepA6, matEqInl2, hy, Sum.elim_inl, Sum.elim_inr, L2F.stepEqBot, sub_nonpos]
  split_ifs
  · rw [show colSpan (1:Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from topImp fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, FMS.rankmass, hm, mul_one]
  · rw [show colSpan (1:Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from leBotIffBd _, sup_bot_eq]
/-- 环化简，把积分化为差 -/
theorem stepEqCard (hm:M.mass = 1) (v:Matrix ρ κ ℤ) {y:κ ⊕ ρ → M.F} (hy: ∀ j, y (.inr j) = 0)
    (β:κ → ℝ) (a b:ℝ): ∫ t in a..b, stepA6 v (fun i => y (.inl i)) β t = (b-a)*Fintype.card ρ -
      (jd (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        jd (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab:a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int: ∀ φ:ℝ, Integrable (stepCard (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    step12 hm (matCols2 v) y _ ▸ L2F.intgGtStep5 _
  have diff: ∀ t, stepCard (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      stepCard (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ-stepA6 v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change stepA6 _ _ _ t-stepA6 _ _ _ t = _
    rw [stepEqCard2 hm v hy, stepEqCard2 hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂:t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [jd, jd, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (antitoneStep _ _ _).intervalIntegrable]
  simp
end APF.FromSupSum
end
end

/- P.M21999 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 FromSupSum
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ]
omit [Fintype κ] in
/-- 按定义核对jd条件 -/
theorem diteEqLeftFintypeGt {N:Type} [CoordAlph N] [DecidableEq N] (F:PathP N → M.F) (s:FCS N ρ κ) :
    integratedColRank F s = jd s.v (fun i => F (s.x i)) s.β := by
  rw [integratedColRank, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl
section
variable [DecidableEq ρ] {v:Matrix ρ κ ℤ} (hm:M.mass = 1) (hvAux:GsReal v)
include hm hvAux
/-- 高斯模型中stepCard可积 -/
theorem intg2 (y:κ → M.F) (β:κ → ℝ):Integrable (stepCard v y β) :=
  step12 hm hvAux y β ▸ L2F.intgGtStep5 _
/-- 逐点，把jd v y β化为jd -/
theorem natAbs12 (y:κ → M.F) (β:κ → ℝ):jd v y β = jd v (fun i => (y i).shift (β i)) 0 := by
  rw [stepEq2 hm hvAux, stepEq2 hm hvAux]
  congr 1
  apply APF.L2F.ext
  funext b
  simp only [step14, L2F.natAbsEqStep, Pi.zero_apply, sub_zero]
/-- 用和式控制差 -/
private theorem subLeDist38 (y y':κ → M.F) (β:κ → ℝ):jd v y β-jd v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int: ∀ i, Integrable fun b => RLat.rel ((y i).step (b-β i)) ((y' i).step (b-β i)) := fun i =>
    L2F.intgGtRel2 ((y i).shift (β i)) ((y' i).shift (β i))
  calc jd v y β-jd v y' β = ∫ b, (stepCard v y β b-stepCard v y' β b) :=
        (integral_sub (intg2 hm hvAux y β) (intg2 hm hvAux y' β)).symm
    _ ≤ ∫ b, ∑ i, RLat.rel ((y i).step (b-β i)) ((y' i).step (b-β i)) :=
        integral_mono ((intg2 hm hvAux y β).sub (intg2 hm hvAux y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (subLeRel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← L2F.dist17 (y i) (y' i) (β i)]
        exact L2F.relLeDist3 (L := M.Sub Unit) hm ((y i).shift (β i)) ((y' i).shift (β i))
/-- 用和式控制两项之差 -/
theorem subLeDist8 (y y':κ → M.F) (β:κ → ℝ): |jd v y β-jd v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨subLeDist38 hm hvAux y y' β, by simpa only [dist_comm] using subLeDist38 hm hvAux y' y β⟩
/-- 将jd值化为ξ*jd v y β -/
theorem mul317 (ξ:ℝ≥0) (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun i => ξ • y i) (fun i => ξ*β i) = ξ*jd v y β := by
  rw [stepEq2 hm hvAux, stepEq2 hm hvAux, mul310, L2F.mul2]
/-- 推出ConvexOn ℝ Set.univ (jd v y) -/
theorem convexUniv (y:κ → M.F):ConvexOn ℝ Set.univ (jd v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := L2F.mesAeLe
    (stepBd20 hvAux y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [L2F.addE, L2F.mul2, L2F.mul2, ← stepEq2 hm, ← stepEq2 hm, ← stepEq2 hm] at le
end
/-- 用外延性，将jd展开为积分 -/
theorem max9 (hm:M.mass = 1) (y y':M.F) (ϑ:ℝ) :
    jd (fun (_:Unit) (_:Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2+ϑ) ∂ L2F.rankMeas y y' := by
  have hvAux:GsReal (fun (_:Unit) (_:Bool) => (1:ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have smsEqU: ∀ U:M.Sub Unit, SMS.Sub.colImage (fun _:Unit => ((1:ℤ):K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (SMS.Sub.matEqS U)
  have measGt:Measurable fun p:ℝ × ℝ => max p.1 (p.2+ϑ) := by fun_prop
  rw [stepEq2 hm hvAux, L2F.mom1, L2F.mesIciEq _ (μ := (L2F.rankMeas y y').map fun p => max p.1 (p.2+ϑ)) fun b => ?_,
    integral_map measGt.aemeasurable (by fun_prop)]
  have step:(sub98 hvAux (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b-ϑ) ⊔ y.step b := by
    refine (step14 hvAux _ _ b).trans ?_
    simp only [colSpan, smsEqU, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre:(fun p:ℝ × ℝ => max p.1 (p.2+ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b-ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := L2F.rankMeas y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b-ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, L2F.jointIci, L2F.mesEqStep2,
    L2F.mesEqStep3] at union
  rw [map_measureReal_apply measGt measurableSet_Ici, pre, step, sup_comm (y'.step (b-ϑ))]
  linarith [RLat.val_sup_add_val_inf (y.step b) (y'.step (b-ϑ))]
/-- 分类，将jd展开为求和 -/
theorem matEqSum3 [DecidableEq ρ] (hm:M.mass = 1) (y:ρ → M.F) (β:ρ → ℝ) :
    jd (1:Matrix ρ ρ ℤ) y β = ∑ j, ((y j).mom1+β j) := by
  have e: ∀ j, (y j).mom1+β j = ((y j).shift (β j)).mom1 := fun j => by
    rw [L2F.natAbsEqAdd, show totalRank (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [L2F.stepE7]
  rw [← integral_finsetSum _ fun j _ => L2F.intgGtStep5 _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, matEqSum8, Finset.sum_sub_distrib, show totalRank (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp
/-- 由stepA6推得tendstoGtElim -/
theorem tendstoGtElim {I:Type*} (l:Filter I) {A:Type} (M:I → FMS.{u} K) (hM: ∀ i, (M i).mass = 1)
    (y: ∀ i, A → (M i).F) (N:FMS.{u} K) (hN:N.mass = 1) (z:A → N.F) (sumLeMul: ∀ a b, (z a).rankMes {b} = 0)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → Option A) (β:κ → ℝ),
      GsReal v → Tendsto (fun i => jd v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (jd v (fun k => (a k).elim 0 z) β)))
    (v:Matrix ρ κ ℤ) (a:κ → Option (A × ℝ)) :
    Tendsto (fun i => FMS.rank (colSpan v fun k => (a k).elim ⊤ (sub78 (y i)))) l
      (𝓝 (FMS.rank (colSpan v fun k => (a k).elim ⊤ (sub78 z)))) := by
  classical
  let β:κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a':κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read: ∀ {P:FMS.{u} K} (x:A → P.F), FMS.rank (colSpan v fun k => (a k).elim ⊤ (sub78 x)) =
      stepA6 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [stepA6]
    congr 2
    funext k
    rcases hk:a k with _ | p <;> simp [β, a', hk, sub78, L2F.stepEqBot]
  simp only [read]
  refine tendstoGt15 (fun i => antitoneStep _ _ _) (antitoneStep _ _ _)
    (contStep _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk:a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0-β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, L2F.stepEqBot, hc.le]
    · exact L2F.contAtGtStep _ (by simpa [a', hk] using sumLeMul _ _)
  · simp only [fun i => stepEqCard (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      stepEqCard hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (matCols2 v)).sub (h _ a' _ (matCols2 v))).const_sub _
section Laws
variable {N:Type} [CoordAlph N] [DecidableEq N] {M:FMS.{u} ℚ} (hm:M.mass = 1) (Q:PathP N → Prop)
  (F:PathP N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
/-- 把联合stepCard分解为两项和 -/
private theorem elim76 {ρ' κ':Type} [Fintype ρ'] (t:Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s:FCS N ρ κ)
    (s':FCS N ρ' κ') (b:ℝ):stepCard t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      stepCard s.v (fun i => F (s.x i)) s.β b+stepCard s'.v (fun i => F (s'.x i)) s'.β b +
        (FMS.rank (colSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b-Sum.elim s.β s'.β i)) -
          (FMS.rank (colSpan s.v fun i => (F (s.x i)).step (b-s.β i)) +
            FMS.rank (colSpan s'.v fun i => (F (s'.x i)).step (b-s'.β i)))) := by
  simp only [stepCard, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
/-- 按定义证明add88 -/
theorem add88 {ρ' κ':Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s:FCS N ρ κ)
    (s':FCS N ρ' κ') (h:s.IsAdmissible Q) (h':s'.IsAdmissible Q) :
    integratedColRank F (s.directSum s') = integratedColRank F s+integratedColRank F s' := by
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt, diteEqLeftFintypeGt, jd, jd, jd,
    ← integral_add (intg2 hm h.2 _ _) (intg2 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (elim76 F _ s s' b).trans ?_)
  rw [show (s.directSum s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matEqInl3]
  simp
/-- 转换数域推导高斯模型界 -/
theorem cardMatLe {ρ' κ':Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s:FCS N ρ κ)
    (s':FCS N ρ' κ') (p:Matrix ρ' ρ ℤ) (p':Matrix ρ ρ' ℤ) (q:Matrix κ κ' ℤ) (h:s.IsAdmissible Q)
    (h':s'.IsAdmissible Q) (e:p*p' = 1) (e':p'*p = 1) (hvAux:s'.v = p*s.v*q)
    (hq: ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i):integratedColRank F s' ≤ integratedColRank F s := by
  have card:(Fintype.card ρ':ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt]
  refine integral_mono (intg2 hm h'.2 _ _) (intg2 hm h.2 _ _) fun b => ?_
  rw [stepCard, stepCard, card, hvAux, Matrix.mul_assoc, ← mul349]
  refine sub_le_sub_right ((subBd3 _ _).trans (powSucc (mulBd94 _ _ fun i i' hNeA => ?_))) _
  rw [(hq i i' hNeA).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' hNeA).2 b)
/-- 改写推导高斯模型界 -/
theorem addAddLe {ρ' κ':Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s:FCS N ρ κ)
    (w:Matrix ρ κ' ℤ) (s':FCS N ρ' κ') (h:s.IsAdmissible Q) (h':s'.IsAdmissible Q) (h'':(s.blockTriangular w s').IsAdmissible Q) :
    integratedColRank F (s.directSum s') ≤ integratedColRank F (s.blockTriangular w s') := by
  rw [add88 hm Q F s s' h h', diteEqLeftFintypeGt, diteEqLeftFintypeGt, diteEqLeftFintypeGt, jd, jd, jd,
    ← integral_add (intg2 hm h.2 _ _) (intg2 hm h'.2 _ _)]
  refine integral_mono ((intg2 hm h.2 _ _).add (intg2 hm h'.2 _ _))
    (intg2 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (elim76 F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (inlLeMat s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b-Sum.elim s.β s'.β i)))
/-- 由stepEq2推得addEqCard2 -/
theorem addEqCard2 [DecidableEq ρ] (s:FCS N ρ κ) (c:ℝ) (h:s.IsAdmissible Q) :
    integratedColRank F (s.withShifts fun i => s.β i+c) = integratedColRank F s+Fintype.card ρ*c := by
  have hvAux:GsReal s.v := h.2
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt, stepEq2 hm hvAux, mul_comm, ← subEqCard3 hm, ← L2F.natAbsEqAdd, ← addEqAbs]
  exact stepEq2 hm hvAux _ _
omit hm in
omit [Fintype κ] in
/-- 由stepCard推得intForallEq2 -/
theorem intForallEq2 [DecidableEq κ] (s:FCS N ρ κ) (i:κ) (q:ℤ) (hq:q ≠ 0) :
    integratedColRank F (s.scaleColumn i q 0) = integratedColRank F s := by
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, colSpan, FCS.scaleColumn, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using matEqMul24 (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws
end APF
end
end

/- P.M67106 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.VolumeLeInf
open RMA FromSupSum SMS.Sub FMS
universe u
variable {K:Type} [Field K] {M M':FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ] {v:Matrix ρ κ ℤ}
/-- 用交控制colImage -/
theorem scalarBd10 (w:ρ → K) (Z U:M.Sub Unit):colImage w (Z ⊓ U) ≤ Z.pow ρ ⊓ colImage w U := by
  refine le_inf ?_ (scalarInc w inf_le_right)
  have h := arMemLe (Matrix.of fun j (_:Unit) => w j) Z
  rw [nId] at h
  exact (scalarInc w inf_le_left).trans h
/-- 环化简，把mom1化为积 -/
theorem card29 (z:M.F):(sub49 ρ z).mom1 = Fintype.card ρ*z.mom1 := by
  rw [L2F.stepE7, L2F.stepE7, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepE9, subCardEq, subEqCard2, FMS.subEqCard3, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring
/-- 改写估计阶梯值的上界 -/
theorem stepBd21 [DecidableEq ρ] (hvAux:GsReal v) (z:M.F) (y:κ → M.F) (β:κ → ℝ) (b:ℝ) :
    (sub98 hvAux (fun i => (APF.RMA.box z (y i))) β).step b ≤ (APF.RMA.box (sub49 ρ z) (sub98 hvAux y β)).step b := by
  rw [L2F.stepEqIcc]
  refine le_iInf₂ fun c hc => (stepIffSubmSys hvAux).2 fun i => ?_
  have split:(APF.RMA.box z (y i)).step (b-β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c-β i-a) := by
    rw [L2F.stepEqIcc]
    exact iInf₂_le (c-β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (scalarInc _ split).trans ((FMS.smsEqSub _ _).trans_le (iSup_mono fun a => ?_))
  refine (scalarBd10 _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (stepIffSubmSys hvAux).1 le_rfl i
omit [Fintype κ] in
/-- 用d.app控制colSpan -/
theorem mapLeMonoLe (d:LaxHom M M') (U:κ → M.Sub Unit) :
    colSpan v (fun i => d.app Unit (U i)) ≤ d.app ρ (colSpan v U) :=
  sBd10 fun i => (d.map_le _ (U i)).trans ((d.app ρ).mono (scalarBd5 v U i))
omit [Fintype κ] in
/-- 比较rank第1参数的影响 -/
theorem transEqLe2 (d:LaxHom M M') (U:κ → M.Sub Unit) :
    rank (colSpan v fun i => d.app Unit (U i)) ≤ rank (colSpan v U) :=
  (FMS.powSucc (mapLeMonoLe d U)).trans_eq (d.rank_app ρ _)
/-- 分情形时用映射控制C.sub32 -/
theorem subMonoLe2 {ι:Type} [Fintype ι] (C:M.AntiD) {t:Matrix ρ ι K}
    (gEqInl: ∀ N:FMS.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S:M.Sub ι}
    (h: ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι):C.sub32 ρ (S.map t) ≤ (C.sub32 ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.subE49
  rw [← hφ, ← hφ]
  refine (φ.mono ((SMS.iffSubIffSub.2 fun j => ?_).trans_eq (SMS.subTheoreGt t _))).trans_eq (φ.app_map t _)
  rcases h j.castSucc with hj | hj
  · have top:sub31 (C.coeffLeCard j) ι S = ⊤ := by
      rw [← top_le_iff, ← top6 (C.coeffLeCard j) ι, iffSupLeIffIffLeft, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((gEqInl _).symm.trans (by rw [top]))
  · exact (leSubEq _ t hj).le
/-- 核对colSpan对秩的影响 -/
theorem leImGt [DecidableEq ρ] (hvAux:GsReal v) (C:M.AntiD) {U:κ → M.Sub Unit}
    (h: ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    rank (colSpan v fun i => C.sub32 Unit (U i)) = rank (colSpan v U) := by
  refine le_antisymm (transEqLe2 C.valPolyLe U) ((C.valPolyLe.rank_app ρ _).ge.trans (FMS.powSucc ?_))
  have image: ∀ {N:FMS.{u} K} (V:κ → N.Sub Unit),
      colSpan v V = (SMS.Sub.pi V).map (Matrix.of fun j (p:Unit × κ) => (v j p.2:K)) :=
    fun V => sms2 (matZ K v) V
  have pow: ∀ c:M.Sub Unit, c.pow (Unit × κ) = SMS.Sub.pi fun _ => c := fun c =>
    SMS.Sub.ext fun x => by
      rw [evalSm3, smsIff]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (subMonoLe2 C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.valPolyLe.smsId15 U))
  · rw [← subEqTop7, ← image]
    exact topImp hvAux
  · rw [pow]
    exact (h j).imp subBd5 subBd5
/-- 用基数控制差 -/
theorem subLeCard2 [DecidableEq ρ] (hvAux:GsReal v) (C:M.AntiD) {U:κ → M.Sub Unit}
    {A B:M.Sub Unit} (hB: ∀ i, B ≤ U i) (hA: ∀ i, U i ≤ A) (h: ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    rank (colSpan v U)-rank (colSpan v fun i => C.sub32 Unit (U i)) ≤ Fintype.card κ*(rank A-rank B) := by
  have up:rank (colSpan v U)-rank (colSpan v fun _ => B) ≤ Fintype.card κ*(rank A-rank B) := by
    refine (subLeSum2 v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (FMS.powSucc (hA i)) _
  have keep := leImGt hvAux C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low:rank (colSpan v fun _ => C.sub32 Unit B) ≤ rank (colSpan v fun i => C.sub32 Unit (U i)) :=
    FMS.powSucc (monotone11 v fun i => (C.sub32 Unit).mono (hB i))
  linarith
end APF.VolumeLeInf
end
end

/- P.M35907 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.VolumeLeInf
open RMA FromSupSum FMS
universe u
section BdH
variable {L:Type*} [CRL L] {Z y:L2F L} {ξ:ℝ}
/-- 用阶梯值控制Z.step (b+ξ) -/
theorem stepBd46 (hy:y.LowS ξ) (b:ℝ):Z.step (b+ξ) ≤ (APF.RMA.box Z y).step b := by
  have h := L2F.stepBd3 Z y (b+ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h
/-- 用Z.step (b-ξ)控制阶梯值 -/
theorem stepBd49 (hy:y.LowS ξ) (b:ℝ):(APF.RMA.box Z y).step b ≤ Z.step (b-ξ) := by
  refine L2F.stepBd5 (z := Z.shift ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le
/-- 用差定义cardBd -/
def cardBd (z:L2F L) (g r:ℝ):ℝ := val (z.step (g-r))-val (z.step (g+r))
/-- 线性组合得0≤cardBd z g r -/
theorem cardBdNonneg (z:L2F L) (g:ℝ) {r:ℝ} (hr:0 ≤ r):0 ≤ cardBd z g r :=
  sub_nonneg.2 (L2F.strictMonotoneLe (z.anti (by linarith)))
/-- 改写证极限为零 -/
theorem tendstoCardBd {z:L2F L} {g:ℝ} (sumLeMul:z.rankMes {g} = 0):Tendsto (cardBd z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.contAtGtStep sumLeMul).tendsto
  have low:Tendsto (fun r:ℝ => g-r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high:Tendsto (fun r:ℝ => g+r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end BdH
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v:Matrix ρ κ ℤ} (C:M.AntiD) {z:M.F} {g:Fin (C.n+1) → ℝ}
  (hg: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y:κ → M.F} {ξ:ℝ} (hy: ∀ i, (y i).LowS ξ)
  {ϱ:ℝ≥0} (hLamBd3:ϱ ≠ 0)
include hg hy hLamBd3
omit [Fintype κ] in
/-- 由stepBd推得stepBd57 -/
theorem stepBd57 {b:ℝ} (j:Fin (C.n+1)) (signE:b ∉ Ioo (ϱ*g j-ξ) (ϱ*g j+ξ)) :
    (∀ i, C.c j ≤ (APF.RMA.box (ϱ • z) (y i)).step b) ∨ ∀ i, (APF.RMA.box (ϱ • z) (y i)).step b ≤ C.c j := by
  have cut:z.step (g j) = (ϱ • z).step (ϱ*g j) := by
    rw [L2F.stepBd hLamBd3, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hLamBd3)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ*g j-ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (stepBd46 (hy i) b)
  · have h':ϱ*g j+ξ ≤ b := not_lt.1 fun l => signE ⟨h, l⟩
    exact .inr fun i => (stepBd49 (hy i) b).trans ((ϱ • z).anti (by linarith))
/-- 分类时用基数和控制差 -/
theorem stepLeIoo (hvAux:GsReal v) (hξ:0 ≤ ξ) (b:ℝ) :
    rank (colSpan v fun i => (APF.RMA.box (ϱ • z) (y i)).step b)-rank (colSpan v fun i => C.sub32 Unit ((APF.RMA.box (ϱ • z) (y i)).step b)) ≤
      ∑ j, (Ioo (ϱ*g j-ξ) (ϱ*g j+ξ)).indicator (fun _ => Fintype.card κ*cardBd z (g j) (2*ξ/ϱ)) b := by
  have pos:(0:ℝ) < ϱ := NNReal.coe_pos.2 hLamBd3.bot_lt
  have nonneg: ∀ j, 0 ≤ (Ioo (ϱ*g j-ξ) (ϱ*g j+ξ)).indicator
      (fun _ => Fintype.card κ*cardBd z (g j) (2*ξ/ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (cardBdNonneg z _ (by positivity))) b
  by_cases opTgt: ∃ j, b ∈ Ioo (ϱ*g j-ξ) (ϱ*g j+ξ)
  · obtain ⟨j, hj⟩ := opTgt
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine subLeCard2 hvAux C (fun i => le_trans ?_ (stepBd46 (hy i) b))
      (fun i => (stepBd49 (hy i) b).trans ?_) fun k => ?_
    · rw [L2F.stepBd hLamBd3]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [L2F.stepBd hLamBd3]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [leImGt hvAux C fun j => stepBd57 C hg hy hLamBd3 j fun hj => opTgt ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j
/-- 逐项时用基数和控制差 -/
theorem stepLeCard (hm:M.mass = 1) (hvAux:GsReal v) (hξ:0 ≤ ξ) :
    jd v (fun i => (APF.RMA.box (ϱ • z) (y i))) 0-jd v (fun i => C.stepH4 (APF.RMA.box (ϱ • z) (y i))) 0 ≤
      ∑ j, 2*ξ*(Fintype.card κ*cardBd z (g j) (2*ξ/ϱ)) := by
  have int := intg2 hm hvAux (fun i => (APF.RMA.box (ϱ • z) (y i))) 0
  have isIntIff := intg2 (C.valPolyLe.eNNRealLeMetric.trans hm) hvAux (fun i => C.stepH4 (APF.RMA.box (ϱ • z) (y i))) 0
  have contDiffEqFderiv: ∀ j, Integrable ((Ioo (ϱ*g j-ξ) (ϱ*g j+ξ)).indicator
      fun _ => Fintype.card κ*cardBd z (g j) (2*ξ/ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [jd, jd, ← integral_sub int isIntIff]
  refine le_of_le_of_eq (integral_mono (int.sub isIntIff) (integrable_finsetSum Finset.univ fun j _ => contDiffEqFderiv j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact stepLeIoo C hg hy hLamBd3 hvAux hξ b
  · rw [integral_finsetSum _ fun j _ => contDiffEqFderiv j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
omit hg hy hLamBd3 [Fintype ρ] [DecidableEq ρ] in
/-- 证明和式的收敛性 -/
theorem tendstoGeCard (sumLeMul: ∀ a, z.rankMes {a} = 0) :
    Tendsto (fun ϱ:ℝ≥0 => ∑ j, 2*ξ*(Fintype.card κ*cardBd z (g j) (2*ξ/ϱ))) atTop (𝓝 0) := by
  have radius:Tendsto (fun ϱ:ℝ≥0 => 2*ξ/ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendstoCardBd (sumLeMul (g j))).comp radius).const_mul (Fintype.card κ:ℝ)).const_mul (2*ξ)
end APF.VolumeLeInf
end
end

/- P.M89541 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ]
section
variable [DecidableEq ρ] {v:Matrix ρ κ ℤ} (hm:M.mass = 1) (hvAux:GsReal v)
include hm hvAux
/-- 用基数控制jd -/
theorem cardBd27 (z:M.F) (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun i => (APF.RMA.box z (y i))) β ≤ jd v y β+Fintype.card ρ*z.mom1 := by
  rw [stepEq2 hm hvAux, stepEq2 hm hvAux, ← VolumeLeInf.card29, add_comm, ← L2F.addE]
  exact L2F.mesAeLe (VolumeLeInf.stepBd21 hvAux z y β)
/-- 比较jd第2参数的影响 -/
theorem intIntgLe {M':FMS.{u} K} (d:FMS.LaxHom M M') (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun i => d.mapF (y i)) β ≤ jd v y β :=
  integral_mono (intg2 (d.eNNRealLeMetric.trans hm) hvAux _ β) (intg2 hm hvAux y β)
    fun _ => sub_le_sub_right (VolumeLeInf.transEqLe2 d _) _
/-- 化简证函数反单调 -/
theorem antitoneGe {z:M.F} (hz:z.mom1 = 0) (y:κ → M.F) (β:κ → ℝ) :
    Antitone fun ϱ:ℝ≥0 => jd v (fun i => (APF.RMA.box (ϱ • z) (y i))) β := by
  intro ϱ real38 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split: ∀ i, (APF.RMA.box ((ϱ+η) • z) (y i)) = (APF.RMA.box (η • z) (APF.RMA.box (ϱ • z) (y i))) := fun i => by
    rw [boxMidEqL, ← L2F.add144, boxMidEqL, boxMidEqL (y i)]
  simp only [split]
  simpa [L2F.mul2, hz] using cardBd27 hm hvAux (η • z) (fun i => (APF.RMA.box (ϱ • z) (y i))) β
/-- 比较jd第2参数的影响 -/
private theorem stepCondBd3 {z:M.F} (hz:z.mom1 = 0) (C:M.AntiD)
    (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y:κ → M.F) (β:κ → ℝ) (ϱ:ℝ≥0) :
    jd v (fun i => C.stepH4 (APF.RMA.box (ϱ • z) (y i))) β ≤ jd v (fun i => C.stepH4 (y i)) β := by
  have comapBd: ∀ x, cPair (C.valPolyLe.mapF z) (C.valPolyLe.mapF x) = cPair z x := fun x => C.dist6 hC (by
    rw [cPair, dist4, powEqMat, matEqPow]
    ring)
  have box: ∀ i, C.stepH4 (APF.RMA.box (ϱ • z) (y i)) = (APF.RMA.box (C.valPolyLe.mapF (ϱ • z)) (C.stepH4 (y i))) := fun i =>
    C.valPolyLe.contContEq (by rw [C.valPolyLe.contContEq2, mat4, mat4, comapBd])
  simp only [box]
  simpa [C.valPolyLe.matEq3, L2F.mul2, hz] using
    cardBd27 (C.valPolyLe.eNNRealLeMetric.trans hm) hvAux (C.valPolyLe.mapF (ϱ • z)) (fun i => C.stepH4 (y i)) β
/-- 化简证最终满足和条件 -/
private theorem stepCondBd2 {z:M.F} (hz:z.mom1 = 0) (sumLeMul: ∀ a, z.rankMes {a} = 0) (C:M.AntiD)
    (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y:κ → M.F} {ξ:ℝ≥0} (hy: ∀ i, (y i).LowS ξ)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ ϱ:ℝ≥0 in atTop, jd v (fun i => (APF.RMA.box (ϱ • z) (y i))) 0 ≤ jd v (fun i => C.stepH4 (y i)) 0+ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(VolumeLeInf.tendstoGeCard (κ := κ) (g := g) (ξ := ξ) C sumLeMul).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small hLamBd3
  linarith [VolumeLeInf.stepLeCard C hg hy hLamBd3 hm hvAux ξ.2, stepCondBd3 hm hvAux hz C hC y 0 ϱ]
/-- 逐项比较证最终满足和条件 -/
theorem atTopGe {z:M.F} (hz:z.mom1 = 0) (sumLeMul: ∀ a, z.rankMes {a} = 0) (C:M.AntiD)
    (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y:κ → M.F) (β:κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ:ℝ≥0 in atTop,
      jd v (fun i => (APF.RMA.box (ϱ • z) (y i))) β ≤ jd v (fun i => C.stepH4 (y i)) β+ε := by
  intro ε hε
  let x:κ → M.F := fun i => (y i).shift (β i)
  have clip:Tendsto (fun n:ℕ => ∑ i, dist (x i) ((x i).truncate n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => L2F.tendstoGtDist2 (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε/3 by positivity)).exists
  have hm':C.grA.mass = 1 := C.valPolyLe.eNNRealLeMetric.trans hm
  have hStepCondBd:jd v (fun i => C.stepH4 ((x i).truncate n)) 0-jd v (fun i => C.stepH4 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((subLeDist8 hm' hvAux _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FMS.AntiD.appGt, dist_comm] using C.valPolyLe.lipschitzWith2.dist_le_mul (x i) ((x i).truncate n)
  filter_upwards [stepCondBd2 hm hvAux hz sumLeMul C hC (fun i => L2F.lowEqLeft (x i) n)
    (show 0 < ε/3 by positivity)] with ϱ bounded
  have opTgt:jd v (fun i => (APF.RMA.box (ϱ • z) (x i))) 0-jd v (fun i => (APF.RMA.box (ϱ • z) ((x i).truncate n))) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((subLeDist8 hm hvAux _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using distBd (ϱ • z) (x i) (ϱ • z) ((x i).truncate n)
  have raise:jd v (fun i => (APF.RMA.box (ϱ • z) (y i))) β = jd v (fun i => (APF.RMA.box (ϱ • z) (x i))) 0 := by
    simp only [natAbs12 hm hvAux _ β, x, boxMidEqL (ϱ • z), L2F.natAbsE2]
  have hStep3:jd v (fun i => C.stepH4 (y i)) β = jd v (fun i => C.stepH4 (x i)) 0 := natAbs12 hm' hvAux _ β
  linarith
end
end APF
end
end

/- P.M03214 -/
section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace APF.SmMod7
open RMA
/-- 高斯模型中gaussianReal可积 -/
private theorem intgGtReal (d:ℝ):Integrable (fun z => d*z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d
/-- 将积分化为gsPosPart d ϑ -/
private theorem max54 (d ϑ:ℝ): ∫ z, max (-(d*z)-ϑ) 0 ∂gaussianReal 0 1 = gsPosPart d ϑ := by
  have sym:(gaussianReal 0 1).map (fun z:ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [gsPosPart, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]
/-- 把积化为幂 -/
theorem ioiEqPow3 (d:ℝ) :
    2 * ∫ ϑ in Ioi (0:ℝ), (gsPosPart d ϑ+gsPosPart d ϑ) = d^2 := by
  have anti:Antitone (gsPosPart d) := fun ϑ sumSubtypeAddSumSubtype h =>
    integral_mono (IntgIsMes.intgGtVolume (intgGtReal d) _) (IntgIsMes.intgGtVolume (intgGtReal d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := intOnIoi3 anti (valNonneg126 d) fun _ => le_rfl
  have second: ∫ t:ℝ, t^2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (IntgIsMes.intgEqIoi (by fun_prop) (intgGtReal d)
    (by simp only [max54]; exact int.add int)).2
  simp only [max54, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm
variable {L:Type*} [CRL L]
/-- 由evalIffEqX推得maxE18 -/
theorem maxE18 (y:L2F L) (ϑ:ℝ) :
    ∫ p, max (p.1-p.2-ϑ) 0 ∂ L2F.rankMeas y 0 = ∫ a, max (a-ϑ) 0 ∂y.rankMes := by
  have e := L2F.mes13 1 0 y y
  rw [L2F.evalIffEqX, L2F.evalIffEqConst, ← L2F.const2] at e
  rw [e, L2F.rankMes, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp
/-- 将y.rankMes化为积 -/
theorem gsReal5 {y:L2F L} {d:ℝ} (h: ∀ ϑ, ∫ a, max (a-ϑ) 0 ∂y.rankMes = gsPosPart d ϑ) :
    y.rankMes = (gaussianReal 0 1).map fun z => d*z := by
  refine IntgIsMes.mesIciEq2 ((L2F.memLpA y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (intgGtReal d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gsPosPart]
/-- 把real化为gsReal d b -/
theorem gsReal3 (d b:ℝ):((gaussianReal 0 1).map fun z => d*z).real (Ici b) = gsReal d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici
/-- 改写证gaussianReal为零 -/
theorem gsEqZero {d:ℝ} (hd:d ≠ 0) (b:ℝ):((gaussianReal 0 1).map fun z => d*z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _
/-- 改写证线性组合得y=ξ•x -/
theorem yE17 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {x y:X} {ξ:ℝ≥0}
    (hn:radius y = ξ*radius x) (hd:dist y x = |(ξ:ℝ)-1| * radius x):y = ξ • x := by
  have prod := intIoi y x
  have sq := intIoi y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [matE2, val3, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq-ξ*prod))
end APF.SmMod7
end
end

/- P.M47454 -/
section
open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace APF.CongrUnder
/-- 由同余性证gsReal点态连续 -/
theorem contAtGt2 {d:ℝ} (hd:d ≠ 0) (b:ℝ) :
    ContinuousAt (fun p:ℝ × ℝ => gsReal p.1 p.2) (d, b) := by
  have measGt: ∀ p:ℝ × ℝ, MeasurableSet {z:ℝ | p.2 ≤ p.1*z} :=
    fun p => measurableSet_le measurable_const (by fun_prop)
  simp only [gsReal, fun p => (integral_indicator_one (μ := gaussianReal 0 1) (measGt p)).symm]
  refine continuousAt_of_dominated (bound := fun _ => 1) (.of_forall fun p => ?_)
    (.of_forall fun p => .of_forall fun z => ?_) (integrable_const 1) ?_
  · exact aestronglyMeasurable_const.indicator (measGt p)
  · exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  · have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := NNReal))
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (b/d))] with z hz
    have ne:b ≠ d*z := fun e => hz (by rw [e, mul_div_cancel_left₀ _ hd]; rfl)
    have cont:Continuous fun p:ℝ × ℝ => p.1*z := by fun_prop
    refine (continuousAt_const (y := {z:ℝ | b ≤ d*z}.indicator 1 z)).congr ?_
    rcases ne.lt_or_gt with lt | gt
    · filter_upwards [continuous_snd.continuousAt.eventually_lt cont.continuousAt lt] with p hp
      simp [lt.le, hp.le]
    · filter_upwards [cont.continuousAt.eventually_lt continuous_snd.continuousAt gt] with p hp
      simp [gt.not_ge, hp.not_ge]
/-- 改写得mes5 p q r=mes5 p' q' r' -/
theorem linCombinationEq {p q r p' q' r':ℝ} (h₁:p^2 = p'^2) (h₂:p*q = p'*q')
    (h₃:q^2+r^2 = q'^2+r'^2):mes5 p q r = mes5 p' q' r' := by
  refine mesDualEq (mesAux9 _ _ _) (mesAux9 _ _ _) fun a _ b _ => ?_
  rw [exp24, exp24]
  congr 2
  linear_combination a^2*h₁+2*a*b*h₂+b^2*h₃
/-- 分情形合并幂与和的条件 -/
theorem pow56 {A B C:ℝ} (hA:0 ≤ A) (hC:0 ≤ C) (h:B^2 ≤ A*C) :
    √A^2 = A ∧ √A*(B / √A) = B ∧ (B / √A)^2 + √(C-(B / √A)^2)^2 = C := by
  rcases hA.eq_or_lt with rfl | pos
  · have:B = 0 := by simpa using h
    simp [this, hC]
  · have le:(B / √A)^2 ≤ C := by rwa [div_pow, Real.sq_sqrt hA, div_le_iff₀' pos]
    exact ⟨Real.sq_sqrt hA, mul_div_cancel₀ _ (Real.sqrt_pos.2 pos).ne', by
      rw [Real.sq_sqrt (sub_nonneg.2 le), add_sub_cancel]⟩
/-- 证明积分的收敛性 -/
theorem tendstoGtTop31 {p q r:ℕ → ℝ} {p' q' r':ℝ} (hp:Tendsto p atTop (𝓝 p'))
    (hq:Tendsto q atTop (𝓝 q')) (hr:Tendsto r atTop (𝓝 r')) {f:ℝ × ℝ → ℝ} (hf:Continuous f)
    (bound: ∀ z, |f z| ≤ 1) :
    Tendsto (fun k => ∫ z, f z ∂mes5 (p k) (q k) (r k)) atTop (𝓝 (∫ z, f z ∂mes5 p' q' r')) := by
  simp only [intEqReal _ _ _ hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => by fun_prop) (integrable_const 1)
    (fun k => .of_forall fun z => bound _) (.of_forall fun z => (hf.tendsto _).comp ?_)
  exact (hp.mul_const _).prodMk_nhds ((hq.mul_const _).add (hr.mul_const _))
end APF.CongrUnder
end
end

/- P.M27911 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF.SmMod7
universe u
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {A:Type}
/-- 选取矩阵满足所列等式 -/
private theorem smsEqElim (Z:A → Prop) (v:Matrix ρ κ ℚ) (a:κ → Option (A × ℝ)) :
    ∃ (v':Matrix ρ κ ℤ) (a':κ → Option ({a // ¬Z a} × ℝ)), ∀ (P:FMS.{u} ℚ) (y:A → P.F),
      (∀ a, Z a → y a = 0) → SMS.Sub.isUnitGtElim v (fun k => (a k).elim ⊤ (sub78 y)) =
        colSpan v' fun k => (a' k).elim ⊤ (sub78 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := subEqSubmSys3.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h:Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← sms5]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx:Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, sub78, hy x hx, L2F.stepEqBot]
    · simp only [hx, hb, hb.not_ge, sub78, hy x hx, L2F.stepEqBot, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, SMS.Sub.colImage,
        SMS.Sub.subEqBot2]
      exact (SMS.Sub.matEqBot _).symm
  · simp [hx, sub78]
/-- 由read推得tendstoGt22 -/
theorem tendstoGt22 {I:Type*} (l:Filter I) (M:I → FMS.{u} ℚ) (hM: ∀ i, (M i).mass = 1)
    (y: ∀ i, A → (M i).F) (N:FMS.{u} ℚ) (hN:N.mass = 1) (z:A → N.F) (Z:A → Prop) {a₀:A} (h₀:Z a₀)
    (hy: ∀ i a, Z a → y i a = 0) (hz: ∀ a, Z a → z a = 0) (sumLeMul: ∀ a, ¬Z a → ∀ b, (z a).rankMes {b} = 0)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → A) (β:κ → ℝ),
      GsReal v → Tendsto (fun i => jd v (fun k => y i (a k)) β) l (𝓝 (jd v (fun k => z (a k)) β)))
    (v:Matrix ρ κ ℚ) (a:κ → Option (A × ℝ)) :
    Tendsto (fun i => FMS.rank (M := M i) (SMS.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (sub78 (y i)))) l
      (𝓝 (FMS.rank (M := N) (SMS.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (sub78 z)))) := by
  obtain ⟨v', a', e⟩ := smsEqElim.{u} Z v a
  rw [e N z hz]
  refine (tendstoGtElim (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => sumLeMul a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read: ∀ {P:FMS.{u} ℚ} (x:A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]
/-- 化简证映射后jd不变 -/
theorem intForallGt {K:Type} [Field K] {M N:FMS.{u} K} {φ:M.toSMS.Hom N.toSMS} (hφ:FMS.SubAppH φ)
    (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun k => FMS.mapF φ (hφ Unit) (y k)) β = jd v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, sms5, SMS.Sub.isUnitGtElim, FMS.coneEqApp, ← φ.app6, ← φ.appEqSup, hφ ρ]
end APF.SmMod7
end
end

/- P.M82066 -/
section
open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace APF
/-- 高斯模型中gaussianReal可积 -/
private theorem intgGtReal (d:ℝ):Integrable (fun z => d*z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d
/-- 高斯模型中max可积 -/
private theorem intgGtMax2 (d ϑ:ℝ):Integrable (fun z => max (d*z-ϑ) 0) (gaussianReal 0 1) :=
  ((intgGtReal d).sub (integrable_const ϑ)).sup (integrable_const 0)
/-- 将gsPosPart化为积 -/
theorem mul184 {d:ℝ} (hd:0 ≤ d) (ϑ:ℝ):gsPosPart d (d*ϑ) = d*gsPosPart 1 ϑ := by
  simp only [gsPosPart, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]
/-- 分情形，把积分化为积 -/
theorem ioi2 {d:ℝ} (hd:0 ≤ d) :
    ∫ r in Ioi (0:ℝ), gsPosPart d r = d^2 * ∫ r in Ioi (0:ℝ), gsPosPart 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [gsPosPart, (Set.mem_Ioi.1 hr).le]]
    simp
  · have := integral_comp_mul_left_Ioi (gsPosPart d) 0 hd
    simp only [mul184 hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']
/-- 由gsPosPart推得tendstoGtTop50 -/
theorem tendstoGtTop50 (d β:ℝ) {φ:ℝ} (hφ:0 ≤ φ) :
    Tendsto (fun ξ => gsPosPart (ξ*d) (ξ*β-φ)-gsPosPart (ξ*d) (ξ*β)) atTop
      (𝓝 (φ*gsReal d β)) := by
  have hm:MeasurableSet {z:ℝ | β ≤ d*z} := measurableSet_le measurable_const (by fun_prop)
  simp only [gsPosPart, ← integral_sub (intgGtMax2 _ _) (intgGtMax2 _ _)]
  rw [gsReal, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((intgGtMax2 _ _).sub (intgGtMax2 _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ*d*z-(ξ*β-φ)-(ξ*d*z-ξ*β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h:β ≤ d*z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d*z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d*z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]
/-- 分类求gsReal的值 -/
theorem intgConstLe (β:ℝ):gsReal 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [gsReal, h]
/-- 证明1:ℝ可积 -/
theorem intgGtSub2 (d:ℝ):Integrable fun b => gsReal d b-if b < 0 then (1:ℝ) else 0 :=
  integrableGtReal (by fun_prop) (intgGtReal d)
/-- 改写证积分为零 -/
theorem intgEqZero3 (d:ℝ): ∫ b, (gsReal d b-if b < 0 then (1:ℝ) else 0) = 0 := by
  refine (realEqInt (by fun_prop) (intgGtReal d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
end APF
end
end

/- P.M53546 -/
section
open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace APF.AntitoneIoi
open SMS SMS.Sub
universe u
section PP
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 用isUnitGtElim控制colImage -/
theorem scalarBd2 (v:Matrix ρ κ R) (U:κ → M.Sub Unit) (i:κ):(U i).colImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).colImage fun j => v j i) (Finset.mem_univ i)
/-- 比较isUnitGtElim在U和V处 -/
theorem iSupMonoLe (v:Matrix ρ κ R) {U V:κ → M.Sub Unit} (h: ∀ i, U i ≤ V i):isUnitGtElim v U ≤ isUnitGtElim v V :=
  Finset.sup_mono_fun fun i _ => scalarInc _ (h i)
/-- 推出U.colImage v≤U.pow ρ -/
theorem scalarBd (v:ρ → R) (U:M.Sub Unit):U.colImage v ≤ U.pow ρ :=
  (Sub.monoE _ (nId U).ge).trans (arMemLe _ U)
/-- 推出isUnitGtElim v U≤V.pow ρ -/
theorem supLeLe (v:Matrix ρ κ R) {U:κ → M.Sub Unit} {V:M.Sub Unit} (h: ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ρ := Finset.sup_le fun i _ => (scalarInc _ (h i)).trans (scalarBd _ V)
/-- 逐点，将isUnitGtElim化为并 -/
theorem matEqInl4 [DecidableEq ρ] (v:Matrix ρ κ R) {U:κ ⊕ ρ → M.Sub Unit} {V:M.Sub Unit}
    (h: ∀ j, U (.inr j) = V):isUnitGtElim (Matrix.fromCols v 1) U = isUnitGtElim v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (scalarBd2 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (scalarBd _ _).trans le_sup_right
  · exact scalarBd2 (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => scalarBd2 (Matrix.fromCols v 1) U (.inr j)
      (scalarImIff.2 ⟨x j, h j ▸ evalSm3.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP
/-- 用和式控制M.rel -/
theorem relBd22 {R:Type} [CommRing R] (M:MSys.{u} R) {ρ κ:Type} [Fintype ρ] [Fintype κ]
    (v:Matrix ρ κ R) (U:κ → M.toSMS.Sub Unit) {V:κ → M.toSMS.Sub Unit} {B:M.toSMS.Sub ρ}
    (h: ∀ i, (V i).colImage (fun j => v j i) ≤ B):M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.relBd19 _ _ B)).trans
      (add_le_add ((M.relBd _ (h i)).trans (M.relBd5 _ _ _)) ih)
/-- 用和式控制差 -/
theorem eNNRealToRealSum {R:Type} [CommRing R] {M:FMS.{u} R} {ρ κ:Type} [Fintype ρ] [Fintype κ]
    (v:Matrix ρ κ R) {U V:κ → M.Sub Unit} (h: ∀ i, V i ≤ U i) :
    FMS.rank (M := M) (isUnitGtElim v U)-FMS.rank (M := M) (isUnitGtElim v V) ≤ ∑ i, (FMS.rank (U i)-FMS.rank (V i)) := by
  simp only [← FMS.relEqSub (h _), ← FMS.relEqSub (iSupMonoLe v h)]
  rw [← ENNReal.toReal_sum fun i _ => FMS.relNe _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FMS.relNe _ _)
    (relBd22 M.toMSys v U (scalarBd2 v V))
section Closed
variable {T:CSys} {ρ κ:Type} [Fintype ρ] [Fintype κ] {S S':T.Sub ρ}
/-- 高斯模型中T.rel与∞不等 -/
theorem relNe17 (ho:S ≤ T.o.pow ρ) (φ:ℝ):T.rel S (T.scale φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (CSys.hSTendstoMem φ (T.pow_mem ρ))).2 (T.relBd3 ho _)
/-- 比较normLeN在S和S'处 -/
theorem eNNRealToRealMonoLe (ho:S' ≤ T.o.pow ρ) (le:S ≤ S') (φ:ℝ):T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relNe17 ho φ) (T.relBd3 le _)
/-- 比较locRank第1参数的影响 -/
theorem inrBdBd3 (hS:S ∈ T.C ρ) (hS':S' ∈ T.C ρ) (ho:S' ≤ T.o.pow ρ) (le:S ≤ S') :
    T.locRank (T.inrBd S) ≤ T.locRank (T.inrBd S') := by
  refine le_of_tendsto_of_tendsto (CSys.inrBdBd hS (le.trans ho)).2.2 (CSys.inrBdBd hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (eNNRealToRealMonoLe ho le φ) hφ
/-- 把局部秩化为基数 -/
theorem inrEqCard:T.locRank (T.inrBd (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (CSys.inrBdBd2 CSys.hSSIdMem CSys.card5.1 le_rfl) (CSys.inrBdBd CSys.hSSIdMem le_rfl).2.1,
    CSys.card5.2]
/-- 化简证T.normLeN单调 -/
theorem monotoneGtIoi (hS:S ∈ T.C ρ) (ho:S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.normLeN S φ/φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero:T.normLeN S 0 = 0 := by
    rw [CSys.normLeN, CSys.sId CSys.hSSIdMem, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (CSys.convexIci hS ho).secant_mono Set.self_mem_Ici (Set.mem_Ici.2 hφ.le)
    (Set.mem_Ici.2 hφ'.le) (ne_of_gt hφ) (ne_of_gt hφ') h
/-- 用和式控制差 -/
theorem inrLeSum (v:Matrix ρ κ ℤ) {U V:κ → T.Sub Unit} (hU: ∀ i, T.IsPure (U i)) (hV: ∀ i, T.IsPure (V i))
    (h: ∀ i, V i ≤ U i) :
    T.locRank (T.inrBd (isUnitGtElim v U))-T.locRank (T.inrBd (isUnitGtElim v V)) ≤ ∑ i, (T.locRank (U i)-T.locRank (V i)) := by
  have o: ∀ {U:κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) → isUnitGtElim v U ≤ T.o.pow ρ :=
    fun hU => supLeLe v fun i => (hU i).2.1.trans (nId _).le
  have lim: ∀ {U:κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) →
      Tendsto (fun φ => T.normLeN (isUnitGtElim v U) φ/φ) atTop (𝓝 (T.locRank (T.inrBd (isUnitGtElim v U)))) :=
    fun hU => (CSys.inrBdBd (CSys.smsMem2 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg: ∀ i, 0 ≤ φ*(T.locRank (U i)-T.locRank (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (relNe17 (hU i).2.1 1) (T.relBd3 (h i) _)))
  have subA:T.rel (isUnitGtElim v U) (T.subA φ (isUnitGtElim v V)) ≤ ENNReal.ofReal (∑ i, φ*(T.locRank (U i)-T.locRank (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (relBd22 T.toMSys v U (V := fun i => T.subA φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC:T.o ∈ T.C Unit := nId T.o ▸ CSys.hSSIdMem
      simp only [CSys.subA, CSys.univSupEq φ hC, nId]
      exact (SMS.Sub.subSubmodules _ _ _).trans_le (sup_le_sup (scalarBd2 v V i) (scalarBd _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).relLeReal2 (hV i) hφ.le
  have triA := T.relBd2 (isUnitGtElim v U) (T.subA φ (isUnitGtElim v V)) (T.scale φ (T.o.pow ρ))
  rw [CSys.subA, T.relE] at triA
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, relNe17 (o hV) φ⟩)
    (triA.trans (add_le_add subA le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (relNe17 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed
end APF.AntitoneIoi
end
end

/- P.M23512 -/
section
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace APF.ToLeLeLeInf
open CSys SMS.Sub
variable {T:CSys} {ρ κ:Type} [Fintype ρ] [Fintype κ] {S S':T.Sub ρ}
/-- 高斯模型中有T.o∈T.C Unit -/
theorem smsSubMem:T.o ∈ T.C Unit := SMS.Sub.nId T.o ▸ hSSIdMem
omit [Fintype ρ] in
/-- 化简得ValFinty v -/
theorem matApply3 [DecidableEq ρ] {v:Matrix ρ κ ℤ} (h:GsReal v):ValFinty v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
/-- 把缩放化为colImage -/
theorem scalarIm2 (t:ℝ) (v:ρ → ℤ) {U:T.Sub Unit} (hU:U ∈ T.C Unit) :
    T.scale t (U.colImage v) = (T.scale t U).colImage v := mapEqUnits t _ hU
/-- 比较inrBd在S和S'处 -/
theorem inrBdInc (hS:S ∈ T.C ρ) (hS':S' ∈ T.C ρ) (ho:S' ≤ T.o.pow ρ) (le:S ≤ S'):T.inrBd S ≤ T.inrBd S' :=
  inrBdBd2 hS (inrBdBd hS' ho).1 (le.trans (inrBdBd hS' ho).2.1)
/-- 双向比较得T.inrBd S=S -/
theorem inrEqS2 (h:T.IsPure S):T.inrBd S = S := le_antisymm (inrBdBd2 h.1 h le_rfl) (inrBdBd h.1 h.2.1).2.1
/-- 用局部秩控制商 -/
theorem inrBdBd5 (hS:S ∈ T.C ρ) (ho:S ≤ T.o.pow ρ) {φ:ℝ} (hφ:0 < φ) :
    T.normLeN S φ/φ ≤ T.locRank (T.inrBd S) := by
  obtain ⟨pure, le, -⟩ := inrBdBd hS ho
  rw [div_le_iff₀' hφ, ← (mul63 pure.1 pure.2.1).1 pure φ hφ.le]
  exact SAIsRing.eNNRealToRealMonoLe pure.2.1 le hφ.le
/-- 推出T.locRank S≤Fintype.card ρ -/
theorem cardBd22 (ho:S ≤ T.o.pow ρ):T.locRank S ≤ Fintype.card ρ :=
  (SAIsRing.eNNRealToRealMonoLe le_rfl ho zero_le_one).trans_eq card5.2
variable {v:Matrix ρ κ ℤ} {U:κ → T.Sub Unit} (hU: ∀ i, T.IsPure (U i))
include hU
/-- 推出isUnitGtElim v U≤T.o.pow ρ -/
theorem smsSubLe4:isUnitGtElim v U ≤ T.o.pow ρ := AntitoneIoi.supLeLe v fun i => (hU i).2.1.trans (SMS.Sub.nId _).le
/-- 用和式控制局部秩 -/
theorem inrLeSum2:T.locRank (T.inrBd (isUnitGtElim v U)) ≤ ∑ i, T.locRank (U i) := by
  have h := AntitoneIoi.inrLeSum v hU (fun _ => subEqZero3.1) fun _ => bot_le
  have e:isUnitGtElim v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((AntitoneIoi.supLeLe v fun _ => le_rfl).trans SMS.Sub.subEqBot8.le)
  simpa only [e, inrEqS2 subEqZero3.1, subEqZero3.2, sub_zero] using h
/-- 用商控制和式 -/
theorem sumBd65 [DecidableEq ρ] {c:ρ → κ} (hc: ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ:ℝ}
    (hφ:0 < φ): ∑ j, T.locRank (U (c j)) ≤ T.normLeN (isUnitGtElim v U) φ/φ := by
  have nonneg: ∀ i, 0 ≤ φ*(1-T.locRank (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using cardBd22 (hU i).2.1))
  have subA:T.rel (T.o.pow ρ) (T.subA φ (isUnitGtElim v U)) ≤ ENNReal.ofReal (∑ j, φ*(1-T.locRank (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← mat133]
    refine (AntitoneIoi.relBd22 T.toMSys 1 _ (V := fun j => T.subA φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [CSys.subA, univSupEq φ smsSubMem, SMS.Sub.nId]
      refine (SMS.Sub.subSubmodules _ _ _).trans_le (sup_le_sup ?_ (AntitoneIoi.scalarBd _ _))
      simpa only [hc, Matrix.one_apply, colImage] using AntitoneIoi.scalarBd2 v U (c j)
    · have h := card5.1.relLeReal2 (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, card5.2, SMS.Sub.nId, Fintype.card_unit, Nat.cast_one] at h
  have split := SAIsRing.rel18 (smsSubLe4 (v := v) hU) φ
  rw [SAIsRing.relEqReal13 hφ.le, ← SAIsRing.eNNRealId3 (smsSubLe4 hU) hφ.le] at split
  have real := split.le.trans (add_le_add subA le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (SAIsRing.valNonneg34 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (SAIsRing.valNonneg34 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith
omit hU in
/-- 按定义得U.colImage w≤S -/
theorem scalarLeS {A:ℝ → T.Sub Unit} (hA: ∀ b, A b ∈ T.C Unit) {U:T.Sub Unit}
    (h:T.SubSub (Set.range fun b => T.scale (-b) (A b)) U) (w:ρ → ℤ) (hS:S ∈ T.C ρ)
    (le: ∀ b, T.scale (-b) ((A b).colImage w) ≤ S):U.colImage w ≤ S := by
  refine comapSmIff.2 ((h.2.2 _ (T.inf_comap_mem_C _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (comapSmIff.1 ((scalarIm2 (-b) w (hA b)).ge.trans (le b)))
end APF.ToLeLeLeInf
end
end

/- P.M04161 -/
section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace APF.AntitoneIoi
/-- 化简证gsPosPart d连续 -/
theorem cont20 (d:ℝ):Continuous (gsPosPart d) := by
  have int: ∀ ϑ, Integrable (fun z:ℝ => max (d*z-ϑ) 0) (gaussianReal 0 1) := fun ϑ =>
    ((((memLp_id_gaussianReal 1).integrable le_rfl).const_mul d).sub (integrable_const ϑ)).pos_part
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [dist_eq_norm, gsPosPart, gsPosPart, ← integral_sub (int s) (int t)]
  refine (norm_integral_le_of_norm_le_const (C := dist s t) (.of_forall fun z => ?_)).trans (by simp)
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]
/-- 将gsPosPart化为积 -/
theorem mul184 {c:ℝ} (hc:0 ≤ c) (d ϑ:ℝ):gsPosPart (c*d) (c*ϑ) = c*gsPosPart d ϑ := by
  simp only [gsPosPart, ← integral_const_mul, mul_max_of_nonneg _ _ hc, mul_zero, mul_sub, mul_assoc]
/-- 由mem_iInter推得tendstoGtSub -/
theorem tendstoGtSub (d b:ℝ) :
    Tendsto (fun ε => gsReal d (b-ε)) (𝓝[>] 0) (𝓝 (gsReal d b)) := by
  have inter: ⋂ ε > (0:ℝ), {z | b-ε ≤ d*z} = {z | b ≤ d*z} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => le_of_forall_pos_le_add fun ε hε => by linarith [h ε hε], fun h ε hε => by linarith⟩
  have lim := tendsto_measure_biInter_gt (μ := gaussianReal 0 1) (s := fun ε:ℝ => {z | b-ε ≤ d*z}) (a := 0)
    (fun ε _ => (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet)
    (fun ε ε' _ h z (hz:_ ≤ _) => (sub_le_sub_left h b).trans hz) ⟨1, one_pos, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
/-- 双向比较得g ϑ=h ϑ -/
theorem volumeRestrictEq {g h:ℝ → ℝ} (hg:IntegrableOn g (Ioi 0)) (hh:IntegrableOn h (Ioi 0))
    (le: ∀ t, g t ≤ h t) (int: ∫ t in Ioi 0, h t ≤ ∫ t in Ioi 0, g t) (anti:Antitone g) (cont:Continuous h)
    {ϑ:ℝ} (hValuePos_4:0 ≤ ϑ):g ϑ = h ϑ := by
  have ae:g =ᵐ[volume.restrict (Ioi 0)] h :=
    (integral_eq_iff_of_ae_le hg hh (.of_forall le)).1 (le_antisymm (integral_mono hg hh le) int)
  have dense:Dense {t | t ∈ Ioi (0:ℝ) → g t = h t} :=
    Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).1 ae)
  refine le_antisymm (le ϑ) (not_lt.1 fun lt => ?_)
  obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (mem_nhdsWithin_of_mem_nhds (cont.continuousAt.eventually (lt_mem_nhds lt)))
  obtain ⟨t, ht, e⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
  exact (lt_of_lt_of_eq (sub e) (ht (hValuePos_4.trans_lt e.1)).symm).not_ge (anti e.1.le)
/-- 用积分控制差 -/
theorem intLeIoi {E G:ℝ → ℝ} (hE:Continuous E) (hG:IntegrableOn G (Ioi 0)) (pos: ∀ t, 0 ≤ G t)
    {n ξ:ℝ} (hn:0 < n) (hξ:0 ≤ ξ) (h: ∀ t, n*E t-2 ≤ G (n*t)) :
    n^2*(∫ t in (0:ℝ)..ξ, E t)-2*n*ξ ≤ ∫ t in Ioi 0, G t := by
  have hLtOfLtOfLe8:0 ≤ n*ξ := by positivity
  have int:IntervalIntegrable G volume 0 (n*ξ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLtOfLtOfLe8).2 (hG.mono_set Ioc_subset_Ioi_self)
  have isIntIff:IntervalIntegrable (fun t => G (n*t)) volume 0 ξ := by
    simpa [hn.ne'] using int.comp_mul_left (c := n)
  calc n^2*(∫ t in (0:ℝ)..ξ, E t)-2*n*ξ = n * ∫ t in (0:ℝ)..ξ, (n*E t-2) := by
        rw [intervalIntegral.integral_sub ((hE.intervalIntegrable _ _).const_mul n) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
    _ ≤ n * ∫ t in (0:ℝ)..ξ, G (n*t) := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hξ
        (Continuous.intervalIntegrable (by fun_prop) _ _) isIntIff fun t _ => h t) hn.le
    _ = ∫ t in Ioc 0 (n*ξ), G t := by
        rw [← intervalIntegral.integral_of_le hLtOfLtOfLe8, intervalIntegral.mul_integral_comp_mul_left, mul_zero]
    _ ≤ ∫ t in Ioi 0, G t := setIntegral_mono_set hG (.of_forall pos) Ioc_subset_Ioi_self.eventuallySubset
/-- 清分母得∫ t in Ioi 0,E t≤A -/
theorem ioiLeA {E:ℝ → ℝ} (hE:IntegrableOn E (Ioi 0)) {A:ℝ}
    (h: ∀ n:ℕ, 0 < n → ∀ ξ, 0 ≤ ξ → (n:ℝ)^2*(∫ t in (0:ℝ)..ξ, E t)-2*n*ξ ≤ (n:ℝ)^2*A) :
    ∫ t in Ioi 0, E t ≤ A := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hE tendsto_id) ?_
  filter_upwards [eventually_ge_atTop 0] with ξ hξ
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (2*ξ)).const_add A
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos:(0:ℝ) < n := Nat.cast_pos.2 hn
  refine le_of_mul_le_mul_left ?_ (pow_pos pos 2)
  have e:(n:ℝ)^2*(A+2*ξ/n) = (n:ℝ)^2*A+2*n*ξ := by field_simp
  rw [e]
  exact sub_le_iff_le_add.1 (h n hn ξ hξ)
/-- 改写证线性组合得a≤b -/
theorem aLeB6 {a b C:ℝ} (h: ∀ ξ, 0 < ξ → ξ*a-C ≤ ξ*b):a ≤ b := by
  have lim := (tendsto_const_nhds (x := C).div_atTop tendsto_id).const_add b
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  rw [id, ← sub_le_iff_le_add', le_div_iff₀' hξ]
  linarith [h ξ hξ]
/-- 由diff推得int11 -/
theorem int11 {f g e:ℝ → ℝ} {m:ℝ} (hf:Antitone f) (hg:Antitone g)
    (hIntegrableGt_3: ∀ δ, Integrable fun t => (if t ≤ δ then m else f t)-e t)
    (evalEqZero_7: ∀ δ, Integrable fun t => (if t ≤ δ then m else g t)-e t)
    (h: ∀ δ, ∫ t, ((if t ≤ δ then m else f t)-e t) = ∫ t, ((if t ≤ δ then m else g t)-e t)) {a b:ℝ}
    (hab:a ≤ b): ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have diff: ∀ δ t, ((if t ≤ δ then m else f t)-e t)-((if t ≤ δ then m else g t)-e t) =
      (Ioi δ).indicator (fun t => f t-g t) t := fun δ t => by
    rcases le_or_gt t δ with ht | ht
    · simp [ht]
    · simp [ht, ht.not_ge]
  have int:IntegrableOn (fun t => f t-g t) (Ioi a) :=
    (integrable_indicator_iff measurableSet_Ioi).1 (((hIntegrableGt_3 a).sub (evalEqZero_7 a)).congr (.of_forall (diff a)))
  have zero: ∀ δ, ∫ t in Ioi δ, (f t-g t) = 0 := fun δ => by
    rw [← integral_indicator measurableSet_Ioi, ← sub_eq_zero.2 (h δ), ← integral_sub (hIntegrableGt_3 δ) (evalEqZero_7 δ)]
    simp only [diff]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable,
    ← intervalIntegral.integral_Ioi_sub_Ioi int hab, zero, zero, sub_self]
/-- 改写证线性组合得f 0≤g 0 -/
theorem limAddLe {f g u:ℝ → ℝ} (hf:Antitone f) (hg:Antitone g)
    (h: ∀ {a b}, a ≤ b → ∫ t in a..b, f t = ∫ t in a..b, g t) (hu:Tendsto u (𝓝[>] 0) (𝓝 0))
    (left: ∀ ε, 0 < ε → g (-ε)-g 0 ≤ u ε):f 0 ≤ g 0 := by
  have lim := hu.const_add (g 0)
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε:0 < ε)
  have le: -ε ≤ 0 := neg_nonpos.2 hε.le
  have low := intervalIntegral.integral_mono_on (μ := volume) le intervalIntegrable_const hf.intervalIntegrable
    fun t ht => hf ht.2
  have high := intervalIntegral.integral_mono_on (μ := volume) le hg.intervalIntegrable intervalIntegrable_const
    fun t ht => hg ht.1
  rw [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul] at low high
  have := le_of_mul_le_mul_left (low.trans ((h le).le.trans high)) hε
  linarith [left ε hε]
end APF.AntitoneIoi
end
end

/- P.M08215 -/
section
noncomputable section
namespace APF
namespace InfRows
open SMS SMS.Sub Matrix CSys
variable {M:FMS.{0} ℚ} {T:CSys} {A:Type} {U:A → M.Sub Unit} {V:A → T.Sub Unit}
  {ι κ:Type} [Fintype ι] [Fintype κ]
section
variable (pure: ∀ a, T.IsPure (V a))
include pure
/-- 构造smsMem的见证 -/
theorem smsMem {ρ:Type} [Fintype ρ] (v:Matrix ρ κ ℤ) (a:κ → A) :
    (isUnitGtElim v fun i => V (a i)) ∈ T.C ρ ∧ (isUnitGtElim v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨smsMem2 v fun _ => (pure _).1, supLeLe v fun _ => (pure _).2.1.trans (SMS.Sub.nId _).le⟩
omit pure in
/-- 把d.eval V化为映射 -/
theorem evalEqEval4 (d:PosLocally A ι):d.eval V = ((isUnitGtElim d.v fun i => V (d.a i)) ⊓ comap d.k ⊥).map d.p := by
  rw [PosLocally.eval, tId6, tId6, tId6]
/-- 构造d.eval所需见证 -/
theorem evalBd2 (d:PosLocally A ι):d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := smsMem pure d.v d.a
  rw [evalEqEval4]
  exact ⟨T.map_mem_C _ _ (T.inf_comap_mem_C _ _ h.1 _ (T.bot_mem' _)), monoLe _ (inf_le_left.trans h.2)⟩
/-- 线性组合，将T.locRank化为差 -/
theorem inrBd13 (d:PosLocally A ι):T.locRank (T.inrBd (d.eval V)) =
    T.locRank (T.inrBd (isUnitGtElim (fromRows d.k d.p*d.v) fun i => V (d.a i))) -
      T.locRank (T.inrBd (isUnitGtElim (d.k*d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := smsMem pure d.v d.a
  have h₁ := inrBd2 d.k hX ho
  have h₂ := inrBd2 (fromRows d.k d.p) hX ho
  have h₃ := inrBd2 d.p (T.inf_comap_mem_C d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← sub33] at h₃
  rw [← algSm3, ← algSm3, evalEqEval4]
  linarith
/-- 由subCarrier2构造evalEvalBd -/
def evalEvalBd (d:PosLocally A ι):SubCarrier T ι := subCarrier2 (d.eval V) (evalBd2 pure d).1 (evalBd2 pure d).2
/-- 改写证核对evalEvalBd与V a相等 -/
theorem pure2 (a:A):(evalEvalBd pure (PosLocally.gen a)).1 = V a := by
  change T.inrBd _ = _
  rw [PosLocally.gen9, inrEqS (pure a)]
/-- 用外延性，将evalEvalBd化为交 -/
theorem pureE (d d':PosLocally A ι):evalEvalBd pure (d.degLeN d') = evalEvalBd pure d ⊓ evalEvalBd pure d' := by
  refine Subtype.ext ?_
  change T.inrBd _ = T.inrBd _ ⊓ T.inrBd _
  rw [PosLocally.eval20, inrBdE4 (evalBd2 pure d).1 (evalBd2 pure d).2 (evalBd2 pure d').1 (evalBd2 pure d').2]
/-- 把evalEvalBd化为subCarrier -/
theorem pure3 (t:Matrix κ ι ℤ) (d:PosLocally A ι):evalEvalBd pure (d.map t) = subCarrier t (evalEvalBd pure d) := by
  refine Subtype.ext ?_
  change T.inrBd _ = T.inrBd (Sub.map t (T.inrBd _))
  rw [PosLocally.eval17, tId6, inrBdE5 t (evalBd2 pure d).1 (evalBd2 pure d).2]
end
/-- 用RLat.rkDist S S'控制RLat.rkDist -/
theorem subBd4 (t:Matrix κ ι ℚ) (S S':M.Sub ι) :
    RLat.rkDist (S.map t:M.Sub κ) (S'.map t) ≤ RLat.rkDist S S' :=
  (le_add_of_nonneg_right (RLat.valNonneg8 _ _)).trans (FMS.subBd17 t S S')
/-- 选取f满足SubCarrier -/
theorem sub26 (gen: ∀ (ι:Type) [Fintype ι], M.genCl (Set.range U) ι = Set.univ)
    (pure: ∀ a, T.IsPure (V a)) (top: ∃ a, U a = ⊤)
    (rk: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → A),
      T.locRank (T.inrBd (isUnitGtElim v fun i => V (a i))) = FMS.rank (colSpan v fun i => U (a i))) :
    ∃ f: ∀ (ι:Type) [Fintype ι], M.Sub ι → SubCarrier T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι:Type) [Fintype ι] (S:M.Sub ι), T.locRank (f ι S).1 = FMS.rank S) ∧
      (∀ (ι:Type) [Fintype ι] (S S':M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ:Type) [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι),
        f κ (S.map (matZ ℚ t)) = subCarrier t (f ι S) := by
  let P: ∀ (ι:Type) [Fintype ι], M.Sub ι → SubCarrier T ι → Prop := fun ι _ S X =>
    ∃ d:PosLocally A ι, d.eval U = S ∧ evalEvalBd pure d = X
  have val_eq: ∀ (ι:Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.locRank (T.inrBd (d.eval V)) = FMS.rank (M := M) (d.eval U)
    rw [inrBd13 pure, PosLocally.exMatSub, rk, rk, sms5, sms5]
  have inf: ∀ (ι:Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.degLeN d', PosLocally.eval20 U d d', pureE pure d d'⟩
  have dense: ∀ (ι:Type) [Fintype ι] (S:M.Sub ι), S ∈ RLat.isAlgIsRing {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, opTgt⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := PosLocally.evalEqX top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, opTgt⟩
  choose f ext toPIdentitySubringEq valEqInf using fun (ι:Type) [Fintype ι] => RLat.appEqRel (val_eq ι) (inf ι) (dense ι)
  have evalBd: ∀ (ι:Type) [Fintype ι] (S S':M.Sub ι), RLat.rkDist (f ι S) (f ι S') ≤ RLat.rkDist S S' := fun ι _ =>
    RLat.subBd4 (Monotone.of_map_inf (valEqInf ι)) (toPIdentitySubringEq ι)
  refine ⟨f, fun a => ?_, toPIdentitySubringEq, valEqInf, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨PosLocally.gen a, PosLocally.gen9 U a, rfl⟩, pure2]
  · refine RLat.leLePosLeAddEq (dense ι) (fun _ _ => (evalBd κ _ _).trans (subBd4 ..))
      (fun _ _ => (subCarrierBd ..).trans (evalBd ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, PosLocally.eval17 U t d, rfl⟩, pure3]
end InfRows
end APF
end
end

/- P.M88680 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open SMS SMS.Sub
namespace ToOrderEmbOfMapLEIffThry
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 取值为T.scale 1 (T.o.pow ι) -/
abbrev low (T:CSys) (ι:Type) [Fintype ι]:T.Sub ι := T.scale 1 (T.o.pow ι)
/-- 推出low T ι∈T.C ι -/
theorem lowMem:low T ι ∈ T.C ι := T.scaleC 1 _ CSys.hSSIdMem
/-- 推出low T ι≤T.o.pow ι -/
theorem lowBd:low T ι ≤ T.o.pow ι := T.scale_le 1 zero_le_one _ CSys.hSSIdMem
/-- 子模系中有T.o∈T.C Unit -/
theorem smsSubMem:T.o ∈ T.C Unit := nId T.o ▸ CSys.hSSIdMem
/-- 推出low T ι=(T.scale 1 T.o).pow ι -/
theorem low13:low T ι = (T.scale 1 T.o).pow ι := CSys.univSupEq 1 smsSubMem
/-- 改写得(low T ι).map t≤low T κ -/
theorem lowBd5 (t:Matrix κ ι ℤ):(low T ι).map t ≤ low T κ := by
  rw [low13, low13]
  exact arMemLe t _
/-- 把low化为直和 -/
theorem lowE3:low T (ι ⊕ κ) = (low T ι).directSum (low T κ) := by
  rw [low13, low13, low13, dirSubmodules2]
/-- 推出T.rel S (low T ι)≠∞ -/
theorem relNe7 {S:T.Sub ι} (ho:S ≤ T.o.pow ι):T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (CSys.hSTendstoMem 1 (T.pow_mem ι))).2 (T.relBd3 ho _)
/-- 推出S.map t≤T.o.pow κ -/
theorem monoLe (t:Matrix κ ι ℤ) {S:T.Sub ι} (ho:S ≤ T.o.pow ι):S.map t ≤ T.o.pow κ :=
  (monoE t ho).trans (arMemLe t _)
/-- 用T.o.pow控制直和 -/
theorem dirBd2 {S:T.Sub ι} {B:T.Sub κ} (ho:S ≤ T.o.pow ι) (ho':B ≤ T.o.pow κ) :
    S.directSum B ≤ T.o.pow (ι ⊕ κ) := (dirBd ho ho').trans (dirSubmodules2 _).ge
/-- 推出T.subA 1 S∈T.C ι -/
theorem hSMem {S:T.Sub ι} (hS:S ∈ T.C ι):T.subA 1 S ∈ T.C ι := (T.C ι).sup_mem hS lowMem
/-- 推出T.subA 1 S≤T.o.pow ι -/
theorem matGt10 {S:T.Sub ι} (ho:S ≤ T.o.pow ι):T.subA 1 S ≤ T.o.pow ι := sup_le ho lowBd
/-- 子模系中有T.subA 1 S=S -/
theorem sE30 {S:T.Sub ι} (h:low T ι ≤ S):T.subA 1 S = S := sup_eq_left.2 h
/-- Lift含M及above -/
structure Lift (T:CSys) (R:Type) [CommRing R] where
  M:FMS.{0} R
  above: ∀ {ι:Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range: ∀ {ι} [Fintype ι] (S:T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  logAbs: ∀ {ι} [Fintype ι] (X:M.Sub ι), FMS.rank X = T.locRank (above X)
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (X:M.Sub ι),
    above (X.map (matZ R t)) = (above X).map t ⊔ low T κ
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (X:M.Sub κ),
    above (X.comap (matZ R t)) = (above X).comap t ⊓ T.o.pow ι
namespace Lift
variable {R:Type} [CommRing R] (l:Lift T R)
/-- 按定义得l.above X∈T.C ι -/
theorem zModIff (X:l.M.Sub ι):l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
/-- 按定义得low T ι≤l.above X -/
theorem lowBd (X:l.M.Sub ι):low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
/-- 按定义得l.above X≤T.o.pow ι -/
theorem aboveBd (X:l.M.Sub ι):l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
/-- 将above的顶元值化为pow -/
theorem subEqSucc:l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨CSys.hSSIdMem, ToOrderEmbOfMapLEIffThry.lowBd, le_rfl⟩
  exact le_antisymm (l.aboveBd ⊤) (hX ▸ l.above.monotone le_top)
/-- 将above的底元值化为low -/
theorem aboveEqLow:l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨lowMem, le_rfl, ToOrderEmbOfMapLEIffThry.lowBd⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.lowBd ⊥)
/-- 证明above保持并 -/
theorem aboveE (X Y:l.M.Sub ι):l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.zModIff X) (l.zModIff Y), le_sup_of_le_left (l.lowBd X), sup_le (l.aboveBd X) (l.aboveBd Y)⟩
  refine le_antisymm (hZImpl ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ le_sup_left), l.above.le_iff_le.1 (hZImpl ▸ le_sup_right)]
/-- 证明above保持交 -/
theorem above2 (X Y:l.M.Sub ι):l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.zModIff X) (l.zModIff Y), le_inf (l.lowBd X) (l.lowBd Y), inf_le_of_left_le (l.aboveBd X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (hZImpl ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ inf_le_left), l.above.le_iff_le.1 (hZImpl ▸ inf_le_right)]
/-- 把l.above化为直和 -/
theorem above3 (X:l.M.Sub ι) (Y:l.M.Sub κ) :
    l.above (X.directSum Y:l.M.Sub (ι ⊕ κ)) = (l.above X).directSum (l.above Y) := by
  have cast: ∀ {α β:Type} (f:α → β), selA R f = matZ R (selA ℤ f) := fun f =>
    (mulLin2 (Int.castRingHom R) f).symm
  rw [dirEqComap, above2, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← dirEqComap,
    inf_eq_left.2 (dirBd2 (l.aboveBd X) (l.aboveBd Y))]
/-- 改写得l.M.mass=1 -/
theorem eNNRealLeMetric:l.M.mass = 1 := by
  rw [FMS.mass, l.logAbs, subEqSucc, CSys.card5.2, Fintype.card_unit, Nat.cast_one]
/-- 取子模系中的并 -/
def isTranscendenceBasisA (l:Lift T ℤ) {N:FMS.{0} R} (B:FMS.AppSMul l.M N):Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  logAbs X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.hSubGt] using l.logAbs A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.kroneckerMapApplyOneApplyEq, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.comap (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).comap t ⊓ _
    rw [← B.hAppE, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift
/-- 推出T.scale 1 T.o≤T.o -/
theorem powZeroLeOneLe:T.scale 1 T.o ≤ T.o := T.scale_le 1 zero_le_one _ smsSubMem
/-- 推出T.rel T.o (T.scale 1 T.o)≠∞ -/
theorem relNe3:T.rel T.o (T.scale 1 T.o) ≠ ∞ := by
  simpa only [low, nId] using relNe7 (le_refl (T.o.pow Unit))
/-- 通过sNeMass构造smMem2 -/
abbrev smMem2 (T:CSys):FMS.{0} ℤ := T.toCMS.sNeMass T.o (T.scale 1 T.o) powZeroLeOneLe relNe3
/-- 通过ofMapLEIff构造val6 -/
def val6:(smMem2 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (MapIffInf.up ι).symm (CMS.lift X)) fun _ _ =>
    (MapIffInf.up ι).symm.le_iff_le.trans CMS.liftIff
/-- 将up值化为CMS.lift X -/
theorem valEqLift (X:(smMem2 T).Sub ι):MapIffInf.up ι (val6 X) = CMS.lift X := (MapIffInf.up ι).apply_symm_apply _
/-- 证明val6保持交 -/
theorem val35 (X Y:(smMem2 T).Sub ι):val6 (X ⊓ Y) = val6 X ⊓ val6 Y :=
  (congrArg (MapIffInf.up ι).symm (CMS.infEqRk X Y)).trans ((MapIffInf.up ι).symm.map_inf _ _)
/-- 证明val6保持并 -/
theorem val38 (X Y:(smMem2 T).Sub ι):val6 (X ⊔ Y) = val6 X ⊔ val6 Y :=
  (congrArg (MapIffInf.up ι).symm (CMS.lift3 X Y)).trans ((MapIffInf.up ι).symm.map_sup _ _)
/-- 将val6的底元值化为low -/
theorem valEqLow:val6 (⊥ : (smMem2 T).Sub ι) = low T ι :=
  (MapIffInf.up ι).symm_apply_eq.2 <| CMS.liftEqSucc.trans <| by rw [low13, MapIffInf.powLeAdd3]
/-- 将val6的顶元值化为pow -/
theorem val40:val6 (⊤ : (smMem2 T).Sub ι) = T.o.pow ι :=
  (MapIffInf.up ι).symm_apply_eq.2 <| CMS.liftEqCastSucc.trans <| by rw [MapIffInf.powLeAdd3]
/-- 将val6化为并 -/
theorem val33 (t:Matrix κ ι ℤ) (X:(smMem2 T).Sub ι) :
    val6 (X.map t:(smMem2 T).Sub κ) = (val6 X).map t ⊔ low T κ :=
  (MapIffInf.up κ).symm_apply_eq.2 <| (CMS.liftIdL t X).trans <| by
    rw [OrderIso.map_sup, MapIffInf.mapMat4, low13, MapIffInf.powLeAdd3, valEqLift]
/-- 将val6化为交 -/
theorem val42 (t:Matrix κ ι ℤ) (X:(smMem2 T).Sub κ) :
    val6 (X.comap t:(smMem2 T).Sub ι) = (val6 X).comap t ⊓ T.o.pow ι :=
  (MapIffInf.up ι).symm_apply_eq.2 <| (CMS.lift6 t X).trans <| by
    rw [OrderIso.map_inf, MapIffInf.comapSm17, MapIffInf.powLeAdd3, valEqLift]
/-- 按定义，将T.rel化为rel -/
theorem relEqSmMem (X Y:(smMem2 T).Sub ι):T.rel (val6 X) (val6 Y) = (smMem2 T).rel X Y := by
  rw [← MapIffInf.rel16 T.toMSys, valEqLift, valEqLift]
  rfl
/-- 选取X使val6 X=S -/
theorem spaceNeZero {S:T.Sub ι} (h:low T ι ≤ S) (ho:S ≤ T.o.pow ι): ∃ X:(smMem2 T).Sub ι, val6 X = S :=
  ⟨CMS.rkBd powZeroLeOneLe relNe3 (MapIffInf.up ι S), (MapIffInf.up ι).symm_apply_eq.2 <| (MapIffInf.orderSupEq powZeroLeOneLe S).trans <|
    by rw [inf_eq_left.2 ho, ← low13, sup_eq_left.2 h]⟩
/-- 子模系中有S∈T.C ι -/
private theorem yMemS2 {S S':T.Sub ι} (e:S = S') (h:S' ∈ T.C ι):S ∈ T.C ι := e ▸ h
/-- 验证子模系的SubBotInfApp -/
theorem smVal:SubBotInfApp (M := (smMem2 T).toSMS) fun ι _ => {X | val6 X ∈ T.C ι} where
  bot _ _ := yMemS2 valEqLow lowMem
  inf {ι} _ X Y hX hY := yMemS2 (val35 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := yMemS2 (val38 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := yMemS2 (val33 t X) ((T.C κ).sup_mem (T.map_mem_C t _ hX) lowMem)
  comap t X hX :=
    yMemS2 ((val42 t X).trans (inf_comm _ _)) (T.inf_comap_mem_C t _ CSys.hSSIdMem _ hX)
/-- RLat.isAlgIsRing包含于条件集 -/
theorem smMemSub (ι:Type) [Fintype ι] :
    RLat.isAlgIsRing (L := (smMem2 T).Sub ι) {X | val6 X ∈ T.C ι} ⊆ {X | val6 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n:ℕ => hX (1/(n+1)) Nat.one_div_pos_of_nat
  refine T.L_le_C ι (T.closed (fun n => val6 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.sup_scale_mem_L 1 _ (hY n)
    rwa [sup_eq_left.2 (valEqLow.ge.trans (val6.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => RLat.valNonneg8 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [relEqSmMem, relEqSmMem, FMS.relEqReal2, FMS.relEqReal2, RLat.supInfCommEq, RLat.rel2,
      ENNReal.ofReal_add (RLat.relNonneg ..) (RLat.relNonneg ..)]
/-- 由同余性证Lift T ℤ非空 -/
theorem exliftA (T:CSys):Nonempty (Lift T ℤ) := by
  refine ⟨FMS.srMap _ (FMS.subRel smVal smMemSub), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => val6 (smVal.mvPId12.app ι X)) fun _ _ => val6.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => val33 t (smVal.mvPId12.app _ X), fun t X => val42 t (smVal.mvPId12.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨smVal.range16.le ⟨X, rfl⟩, valEqLow.ge.trans (val6.monotone bot_le),
      (val6.monotone le_top).trans val40.le⟩
  · obtain ⟨X, rfl⟩ := spaceNeZero h ho
    obtain ⟨Y, rfl⟩ := smVal.range16.ge (show X ∈ {X | val6 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [CSys.locRank, ← low, ← valEqLow]
    exact congrArg ENNReal.toReal (relEqSmMem _ _).symm
/-- 计算above在顶元处的值 -/
theorem Lift.aboveEqMat (l:Lift T ℤ) (q:ℤ):l.above (Sub.map (Matrix.of fun _ _:Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1:Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e:(Matrix.of fun _ _:Unit => q) = q • (1:Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.subEqSucc]
  exact l.map _ ⊤
/-- 改写证Lift T ℚ非空 -/
theorem liftA11 (h:T.SMSSub2):Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exliftA T
  obtain ⟨N, ⟨B⟩⟩ := FMS.exNonZeroNeZero l.M fun q hq => by
    have gEqInl:Sub.map (Matrix.of fun _ _:Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.aboveEqMat, h _ CSys.hSSIdMem q hq, l.subEqSucc, sup_eq_left.2 lowBd]
    have e := FMS.rankMapKer (Matrix.of fun _ _:Unit => q) (⊤ : l.M.Sub Unit)
    rw [gEqInl, top_inf_eq, left_eq_add] at e
    exact (FMS.aEqB4 bot_le (e.trans FMS.rank_bot.symm).le).symm
  exact ⟨l.isTranscendenceBasisA B⟩
/-- 改写证Lift非空 -/
theorem liftMod (P:ℕ) [hP:Fact P.Prime] (h:T.SMSSub P):Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exliftA T
  obtain ⟨N, ⟨B⟩⟩ := FMS.exZMod2 l.M P <| l.above.injective <| by
    rw [l.aboveEqMat, h _ CSys.hSSIdMem P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.aboveEqLow, sup_idem]
  exact ⟨l.isTranscendenceBasisA B⟩
end ToOrderEmbOfMapLEIffThry
end APF
end
end

/- P.M36161 -/
section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 推出Real.binEntropy q≤2*√q -/
theorem binLeMul4 {q:ℝ} (h₀:0 ≤ q) (h₁:q ≤ 1):Real.binEntropy q ≤ 2 * √q := by
  have first:q*Real.log q⁻¹ ≤ 2 * √q-2*q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs:0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e:q*(√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second:(1-q)*Real.log (1-q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs:0 < 1-q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith
/-- 用积分定义gsRealA -/
def gsRealA:ℝ := ∫ z, z^4 ∂gaussianReal 0 1
/-- 用σ^4*gsRealA控制乘b^4的积 -/
theorem gsBd4 (σ b:ℝ) {s:Set ℝ} (hs: ∀ z ∈ s, |b| ≤ |σ*z|) :
    b^4*(gaussianReal 0 1).real s ≤ σ^4*gsRealA := by
  have int:Integrable (fun z:ℝ => z^4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa [(by decide:Even 4).pow_abs] using this
  have h := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun z => σ^4*z^4)
    (.of_forall fun z => by positivity) (int.const_mul _) (b^4)
  rw [integral_const_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => ?_) (by positivity)) h
  have := pow_le_pow_left₀ (abs_nonneg b) (hs z hz) 4
  rwa [(by decide:Even 4).pow_abs, (by decide:Even 4).pow_abs, mul_pow] at this
/-- 以乘2的积约束积 -/
theorem binLeReal2 (σ b:ℝ) :
    Real.binEntropy (gsReal σ b)*b^2 ≤ 2 * √gsRealA*σ^2 := by
  have key: ∀ s:Set ℝ, (∀ z ∈ s, |b| ≤ |σ*z|) →
      Real.binEntropy ((gaussianReal 0 1).real s)*b^2 ≤ 2 * √gsRealA*σ^2 := fun s hs => by
    have h := Real.sqrt_le_sqrt (gsBd4 σ b hs)
    have e: ∀ x:ℝ, √(x^4) = x^2 := fun x => by
      rw [show x^4 = (x^2)^2 by ring, Real.sqrt_sq (sq_nonneg x)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), e, e] at h
    have h' := binLeMul4 (measureReal_nonneg (μ := gaussianReal 0 1) (s := s)) measureReal_le_one
    nlinarith [sq_nonneg b]
  rcases le_total 0 b with hb | hb
  · exact key _ fun z hz => by rw [abs_of_nonneg hb]; exact le_trans hz (le_abs_self _)
  · have hm:MeasurableSet {z:ℝ | b ≤ σ*z} := measurableSet_le measurable_const (by fun_prop)
    rw [gsReal, ← Real.binEntropy_one_sub, ← probReal_compl_eq_one_sub hm]
    exact key _ fun z hz => by
      rw [abs_of_nonpos hb]
      exact (neg_le_neg (not_le.1 (show ¬b ≤ σ*z from hz)).le).trans (neg_le_abs _)
/-- 用逆元控制Real.binEntropy -/
theorem binLeReal {σ δ a b:ℝ} (hσ:0 ≤ σ) (hδ:0 < δ) (h: |b-a| ≤ δ) :
    Real.binEntropy (gsReal σ b) ≤ (3+4 * √gsRealA)*(1+(a/(σ+δ))^2)⁻¹ := by
  have h₀:0 ≤ Real.binEntropy (gsReal σ b) := Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one
  have h₁:Real.binEntropy (gsReal σ b) ≤ 1 :=
    Real.binEntropy_le_log_two.trans ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
  have h₂ := binLeReal2 σ b
  have hs:0 < σ+δ := by positivity
  have ha:a^2 ≤ 2*b^2+2*δ^2 := by
    have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    nlinarith [sq_nonneg (2*b-a)]
  have hLe_2:δ^2 ≤ (σ+δ)^2 := by gcongr; linarith
  have hσ': √gsRealA*σ^2 ≤ √gsRealA*(σ+δ)^2 := by gcongr; linarith
  have h₃:Real.binEntropy (gsReal σ b)*a^2 ≤ (2+4 * √gsRealA)*(σ+δ)^2 := by
    have := mul_le_mul_of_nonneg_left ha h₀
    nlinarith [sq_nonneg δ]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one, div_pow, ← mul_div_assoc]
  have := (div_le_iff₀ (pow_pos hs 2)).2 h₃
  linarith
/-- 证明1+(a/s)^2可积 -/
theorem intgGtPow {s:ℝ} (hs:0 < s):Integrable fun a:ℝ => (1+(a/s)^2)⁻¹ :=
  integrable_inv_one_add_sq.comp_div hs.ne'
/-- 将积分化为s*Real.pi -/
theorem intEqMul {s:ℝ} (hs:0 < s): ∫ a:ℝ, (1+(a/s)^2)⁻¹ = s*Real.pi := by
  rw [Measure.integral_comp_div (fun a:ℝ => (1+a^2)⁻¹), integral_univ_inv_one_add_sq, abs_of_pos hs,
    smul_eq_mul]
end APF
end
end

/- P.M31930 -/
section
open scoped BigOperators Kronecker
noncomputable section
namespace APF
namespace BinFm
namespace KronWordThry
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
/-- 属于(S.rectProd T).1的判据 -/
theorem iffSwap {S:M.Sub ι} {T:M.Sub κ} {x:ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr smsIff (sysActIff.trans (smsIff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arAct10 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)
/-- 推出S.rectProd T≤S'.rectProd T' -/
theorem singleBd3 {S S':M.Sub ι} {T T':M.Sub κ} (h:S ≤ S') (h':T ≤ T'):S.rectProd T ≤ S'.rectProd T' :=
  fun _ hx => iffSwap.2 ⟨fun k => h ((iffSwap.1 hx).1 k), fun i => h' ((iffSwap.1 hx).2 i)⟩
/-- 把rectProd化为交 -/
theorem single13 (S S':M.Sub ι) (T:M.Sub κ):(S ⊓ S').rectProd T = S.rectProd T ⊓ S'.rectProd T := aEqB fun x => by
  simp only [iffSwap, iffIff, forall_and]
  tauto
/-- 逐点证rectProd为底元 -/
theorem subEqBot14 (T:M.Sub κ):(⊥ : M.Sub ι).rectProd T = ⊥ := bot_unique fun _ hx =>
  subIff3.2 (funext fun p => congrFun (subIff3.1 ((iffSwap.1 hx).1 p.2)) p.1)
/-- 把T.rectProd化为逆像 -/
theorem single9 (S:M.Sub ι) (T:M.Sub κ):T.rectProd S = (S.rectProd T).comap (selA K (Equiv.prodComm ι κ)) :=
  aEqB fun x => by
    rw [comapSmIff2, iffSwap, iffSwap]
    exact and_comm
/-- 用S.rectProd刻画T.rectProd -/
theorem singleIff2 {S:M.Sub ι} {T:M.Sub κ} {B:M.Sub (ι × κ)} :
    T.rectProd S ≤ B.comap (selA K (Equiv.prodComm ι κ)) ↔ S.rectProd T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (single9 S T).trans_le (monotoneSetoid _ h)⟩
  exact comapSmIff2 (x := fun p => x p.swap).1 (h (iffSwap.2 (iffSwap.1 hx).symm))
omit [Fintype ι'] [Fintype κ'] in
/-- 逐点证fun与arAct换序 -/
theorem arAct86 (t:Matrix ι' ι K) (t':Matrix κ' κ K) (x:ι × κ → M.W) (k':κ') :
    (fun i' => arAct M.W (t ⊗ₖ t') x (i', k')) = arAct M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [arEqSum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]
omit [Fintype ι'] [Fintype κ'] in
/-- 逐点证fun与arAct换序 -/
theorem arAct113 (t:Matrix ι' ι K) (t':Matrix κ' κ K) (x:ι × κ → M.W) (i':ι') :
    (fun k' => arAct M.W (t ⊗ₖ t') x (i', k')) = arAct M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [arEqSum, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]
/-- 用rectProd控制映射 -/
theorem matBd47 (S:M.Sub ι) (T:M.Sub κ) (t:Matrix ι' ι K) (t':Matrix κ' κ K) :
    (S.rectProd T).map (t ⊗ₖ t') ≤ (S.map t).rectProd (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffSwap.1 hx
  refine iffSwap.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (arAct86 t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (arAct113 t t' x i').symm⟩
/-- 用逆像控制rectProd -/
theorem comapLeSingle (S:M.Sub ι') (T:M.Sub κ') (t:Matrix ι' ι K) (t':Matrix κ' κ K) :
    (S.comap t).rectProd (T.comap t') ≤ (S.rectProd T).comap (t ⊗ₖ t') :=
  comapSmIff.1 ((matBd47 _ _ t t').trans (singleBd3 (comapSmIff.2 le_rfl) (comapSmIff.2 le_rfl)))
/-- 计算rectProd在底元处的值 -/
theorem comapSm35 [DecidableEq κ] (S:M.Sub ι) (T:M.Sub κ) (t:Matrix ι' ι K) :
    S.rectProd T ⊓ comap (t ⊗ₖ (1:Matrix κ κ K)) ⊥ = (S ⊓ comap t ⊥).rectProd T := by
  have col: ∀ (x:ι × κ → M.W) k, (fun i' => arAct M.W (t ⊗ₖ (1:Matrix κ κ K)) x (i', k)) =
      arAct M.W t fun i => x (i, k) := fun x k => by
    simp [arAct86, Matrix.one_apply]
  refine aEqB fun x => ?_
  simp only [iffIff, iffSwap, sysActIff, subIff3, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto
/-- 将rank化为积 -/
def SubSubmSysCond (𝒰 𝒰':Set (M.Sub Unit)):Prop :=
  ∀ ⦃ι κ:Type⦄ [Fintype ι] [Fintype κ] (S:M.Sub ι) (T:M.Sub κ), SMS.GeneratedBy 𝒰 ι S → SMS.GeneratedBy 𝒰' κ T →
    rank (M := M) (S.rectProd T) = rank S*rank T
namespace SubSubmSysCond
variable {𝒰 𝒰':Set (M.Sub Unit)} (h:SubSubmSysCond 𝒰 𝒰')
include h
/-- 改写得SubSubmSysCond 𝒰' 𝒰 -/
theorem symm:SubSubmSysCond 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [single9, comapSel, h S T hS hT, mul_comm]
/-- 把映射化为rectProd -/
theorem single7 [DecidableEq κ] {S:M.Sub ι} {T:M.Sub κ} (hS:SMS.GeneratedBy 𝒰 ι S) (hT:SMS.GeneratedBy 𝒰' κ T)
    (t:Matrix ι' ι K):(S.rectProd T).map (t ⊗ₖ (1:Matrix κ κ K)) = (S.map t).rectProd T := by
  refine aEqB4 ((matBd47 S T t 1).trans_eq (by rw [SMS.Sub.matEqS])) (le_of_eq ?_)
  have fueterPolyaConjectureStatement := rankMapKer (t ⊗ₖ (1:Matrix κ κ K)) (S.rectProd T)
  rw [comapSm35, h _ _ hS hT, h _ _ (hS.inf ((SMS.GeneratedBy.bot _).comap t)) hT, rankMapKer t S] at fueterPolyaConjectureStatement
  rw [h _ _ (hS.map t) hT]
  linarith
/-- 逐点，把映射化为S.rectProd -/
theorem single6 [DecidableEq ι] {S:M.Sub ι} {T:M.Sub κ} (hS:SMS.GeneratedBy 𝒰 ι S) (hT:SMS.GeneratedBy 𝒰' κ T)
    (t:Matrix κ' κ K):(S.rectProd T).map ((1:Matrix ι ι K) ⊗ₖ t) = S.rectProd (T.map t) := by
  refine le_antisymm ((matBd47 S T 1 t).trans_eq (by rw [SMS.Sub.matEqS])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.single7 hT hS t).ge
    (iffSwap (x := fun p => y p.swap).2 (iffSwap.1 hy).symm)
  refine ⟨fun p => x p.swap, iffSwap.2 (iffSwap.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)
/-- 把映射化为rectProd -/
theorem single4 {S:M.Sub ι} {T:M.Sub κ} (hS:SMS.GeneratedBy 𝒰 ι S) (hT:SMS.GeneratedBy 𝒰' κ T) (t:Matrix ι' ι K)
    (t':Matrix κ' κ K):(S.rectProd T).map (t ⊗ₖ t') = (S.map t).rectProd (T.map t') := by
  classical
  rw [← h.single6 (hS.map t) hT, ← h.single7 hS hT, hIdL, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
/-- 线性组合，把rectProd化为并 -/
theorem singleE12 {S S':M.Sub ι} {T:M.Sub κ} (hS:SMS.GeneratedBy 𝒰 ι S) (hS':SMS.GeneratedBy 𝒰 ι S')
    (hT:SMS.GeneratedBy 𝒰' κ T):(S ⊔ S').rectProd T = S.rectProd T ⊔ S'.rectProd T := by
  refine (aEqB4 (sup_le (singleBd3 le_sup_left le_rfl) (singleBd3 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have sm82 := rankinf (M := M) (S.rectProd T) (S'.rectProd T)
  rw [← single13, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at sm82
  rw [h _ _ (hS.sup hS') hT]
  linear_combination rank T*rankinf S S'-sm82
/-- 用上确界控制SMS.Sub.rectProd -/
theorem smsLeSingle2 {J:Type} [Fintype J] {S:J → M.Sub ι} {T:M.Sub κ} (hS: ∀ j, SMS.GeneratedBy 𝒰 ι (S j))
    (hT:SMS.GeneratedBy 𝒰' κ T):SMS.Sub.rectProd (⨆ j, S j:M.Sub ι) T ≤ (⨆ j, (S j).rectProd T:M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ:Finset J) using Finset.induction_on with
  | empty => exact (subEqBot14 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.singleE12 (hS j) (SMS.GeneratedBy.srSup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _
/-- 用B控制上确界 -/
theorem smsLeB {J J':Type} [Fintype J] [Fintype J'] {S:J → M.Sub ι} {T:J' → M.Sub κ}
    (hS: ∀ j, SMS.GeneratedBy 𝒰 ι (S j)) (hT: ∀ j, SMS.GeneratedBy 𝒰' κ (T j)) {B:M.Sub (ι × κ)}
    (hB: ∀ j j', (S j).rectProd (T j') ≤ B):SMS.Sub.rectProd (⨆ j, S j:M.Sub ι) (⨆ j, T j:M.Sub κ) ≤ B := by
  have word:SMS.GeneratedBy 𝒰' κ (⨆ j, T j:M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ SMS.GeneratedBy.srSup _ fun j _ => hT j
  refine (h.smsLeSingle2 hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact singleIff2.1 ((h.symm.smsLeSingle2 hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => singleIff2.2 (hB j j')))
end SubSubmSysCond
end KronWordThry
end BinFm
end APF
end
end

/- P.M93406 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S' X Y:T.toSMS.Sub ι} {n:T.toSMS.Sub Unit}
/-- 算术度数中有T.comapNe X X=0 -/
theorem comapNeEqZero (X:T.toSMS.Sub ι):T.comapNe X X = 0 := sub_self _
/-- 将T.comapNe化为相反数 -/
theorem comapNeEqRel2 (h:X ≤ Y):T.comapNe X Y = -(T.rel Y X).toReal := by
  rw [comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, zero_sub]
/-- 把T.comapNe化为实数值 -/
theorem comapNeEqRel (h:Y ≤ X):T.comapNe X Y = (T.rel X Y).toReal := by
  rw [comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
/-- 比较comapNe在X和Y处 -/
theorem comapNeBd2 (h:X ≤ Y) (hX:T.rel S X ≠ ∞) (hY:T.rel Y S ≠ ∞):T.comapNe X S ≤ T.comapNe Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.relBd3 h S)) (ENNReal.toReal_mono hX (T.relBd S h))
/-- 算术度数中有T.rel X Z≠∞ -/
theorem relNe10 {Z:T.toSMS.Sub ι} (h:T.rel X Y ≠ ∞) (h':T.rel Y Z ≠ ∞):T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.relBd2 X Y Z)
/-- 算术度数中有T.rel X Y≠∞ -/
theorem relNe (hX:X ∈ T.C ι) (hY:Y ∈ T.L ι):T.rel X Y ≠ ∞ :=
  relNe10 (relNe3 hX) (T.fin Y hY).2
/-- 算术度数中有T.o∈T.L Unit -/
theorem smsSubMem2:T.o ∈ T.L Unit := SMS.Sub.nId T.o ▸ T.pow_mem Unit
/-- 算术度数中有0≤T.locRank S -/
theorem valNonneg36 (S:T.toSMS.Sub ι):0 ≤ T.locRank S := ENNReal.toReal_nonneg
/-- 比较locRank在S和S'处 -/
theorem hSLe (hS':T.IsPure S') (h:S ≤ S'):T.locRank S ≤ T.locRank S' :=
  ENNReal.toReal_mono (relNe hS'.1 (hSTendstoMem 1 (T.pow_mem ι))) (T.relBd3 h _)
/-- 双向比较得T.inrBd S=S -/
theorem inrEqS (hS:T.IsPure S):T.inrBd S = S :=
  le_antisymm (inrBdBd2 hS.1 hS le_rfl) (inrBdBd hS.1 hS.2.1).2.1
/-- 环化简，把交化为缩放 -/
theorem pureNonnegEq (hS:T.IsPure S) {r s:ℝ} (h:r ≤ s):T.scale r S ⊓ T.scale s (T.o.pow ι) = T.scale s S := by
  have e:s = r+(s-r) := by ring
  rw [e, CSys.singleEqMul _ _ hS.1, CSys.singleEqMul _ _ hSSIdMem, ← infMemHSEq r hS.1 (T.scaleC _ _ hSSIdMem), hS.2.2 _ (sub_nonneg.2 h)]
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal45 (hS:T.IsPure S) (r s:ℝ) :
    T.rel (T.scale r S) (T.scale s S) = ENNReal.ofReal ((s-r)*T.locRank S) := by
  rcases le_total r s with h | h
  · have e:s = r+(s-r) := by ring
    rw [← hS.relEqReal (sub_nonneg.2 h), ← relEqReal r hS.1 (T.scaleC _ _ hS.1), ← CSys.singleEqMul _ _ hS.1, ← e]
  · rw [T.rel_eq_zero_of_le (subNonnegLe h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (valNonneg36 S))]
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal27 (hS:T.IsPure S) (r:ℝ):T.rel (T.scale r S) S = ENNReal.ofReal (-r*T.locRank S) := by
  simpa only [sId hS.1, zero_sub] using relEqReal45 hS r 0
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal28 (hS:T.IsPure S) (r:ℝ):T.rel S (T.scale r S) = ENNReal.ofReal (r*T.locRank S) := by
  simpa only [sId hS.1, sub_zero] using relEqReal45 hS 0 r
/-- 将comapNe值化为φ*T.locRank S -/
theorem comapNeEqMul (hS:T.IsPure S) (φ:ℝ):T.comapNe (T.scale (-φ) S) S = φ*T.locRank S := by
  rw [comapNe, relEqReal27, relEqReal28, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS
/-- 线性组合估计和的上界 -/
theorem addLeS {S'':T.toSMS.Sub ι} (hS:T.IsPure S) (hS':T.IsPure S') (hS'':T.IsPure S'') (h:S ⊔ S' ≤ S'') :
    T.locRank S+T.locRank S' ≤ T.locRank S''+T.locRank (S ⊓ S') := by
  have e := inrBd3 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inrEqS hS, inrEqS hS', inrEqS (hS.degLeN hS')] at e
  linarith [hSLe hS'' (inrBdBd2 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]
/-- 用和控制T.locRank S -/
theorem comapSmBd3 (t:Matrix κ ι ℤ) {B:T.toSMS.Sub κ} (hS:T.IsPure S) (hK:T.IsPure (S ⊓ Sub.comap t ⊥))
    (hB:T.IsPure B) (h:S.map t ≤ B):T.locRank S ≤ T.locRank (S ⊓ Sub.comap t ⊥)+T.locRank B := by
  have e := inrBd2 t hS.1 hS.2.1
  rw [inrEqS hS, inrEqS hK] at e
  linarith [hSLe hB (inrBdBd2 (T.map_mem_C t S hS.1) hB h)]
/-- 算术度数中T.rel与∞不等 -/
theorem relNe14 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (φ:ℝ):T.rel (T.scale φ S) (n.pow ι) ≠ ∞ :=
  relNe (T.scaleC φ S hS.1) (subUnivMem hn)
/-- 改写证T.rel与∞不等 -/
theorem relNe19 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (φ:ℝ) :
    T.rel (T.scale φ S) (n.pow ι ⊓ T.scale φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf]
  exact relNe14 hS hn φ
/-- 算术度数中有T.rel X S≠∞ -/
theorem relNe8 (hS:T.IsPure S) {φ:ℝ} (h:X ≤ T.scale φ S):T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.relBd3 h S).trans (relEqReal27 hS φ).le)
/-- 算术度数中T.rel与∞不等 -/
theorem relNe9 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (φ:ℝ):T.rel S (n.pow ι ⊓ T.scale φ S) ≠ ∞ :=
  relNe10 ((relEqReal28 hS φ).trans_ne ENNReal.ofReal_ne_top) (relNe19 hS hn φ)
/-- 环化简，将T.comapNe化为差 -/
theorem comapNeEqRel3 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (φ:ℝ):T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S =
    φ*T.locRank S-(T.rel (T.scale (-φ) S) (n.pow ι)).toReal := by
  rw [comapNe2 (S' := T.scale (-φ) S) ((T.rel_eq_zero_of_le inf_le_right).trans_ne ENNReal.zero_ne_top)
    (relNe19 hS hn _) (relNe8 hS le_rfl)
    ((relEqReal28 hS _).trans_ne ENNReal.ofReal_ne_top), comapNeEqMul hS, comapNeEqRel2 inf_le_right, inf_comm, T.rel_inf]
  ring
/-- 用实数值控制T.comapNe -/
theorem comapNeLeRel (hS:T.IsPure S) (hn:n ∈ T.L Unit) {φ:ℝ} (h:0 ≤ φ) :
    T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (subUnivMem hn)).1 ?_)
  have e := pureNonnegEq hS (neg_nonpos.2 h)
  rw [sId hSSIdMem, sId hS.1] at e
  calc T.rel (n.pow ι ⊓ T.scale (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.scale (-φ) S) (n.pow ι ⊓ T.scale (-φ) S ⊓ T.o.pow ι) :=
        T.relBd _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf _ _).trans_le (T.relBd3 inf_le_left _)
/-- 由univSupEq推得iocE -/
theorem iocE (hS:T.IsPure S) {φ ψ:ℝ} (h:n ≤ T.scale (-φ) T.o) (hψ:φ ≤ ψ) :
    n.pow ι ⊓ T.scale (-ψ) S = n.pow ι ⊓ T.scale (-φ) S := by
  have hn:n.pow ι ≤ T.scale (-φ) (T.o.pow ι) := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe h
  rw [← pureNonnegEq hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]
end APF.ZeroNeTopSupMem
end
end

/- P.M88024 -/
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T:CSys} {n:T.toSMS.Sub Unit}
/-- 算术度数中f (Ioi 0)可积 -/
theorem intOnIoi5 {f:ℝ → ℝ} (hf:Antitone f) {a:ℝ} (h: ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁:IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂:IntegrableOn f (Ici a) := (integrableOn_congr_fun (fun r hr => h r (mem_Ici.1 hr)) measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id
/-- 用实数值定义drop -/
def drop (A B:T.toSMS.Sub Unit) (r:ℝ):ℝ := (T.rel A (T.scale (-r) B)).toReal
/-- 算术度数中有0≤drop A B r -/
theorem dropNonneg (A B:T.toSMS.Sub Unit) (r:ℝ):0 ≤ drop A B r := ENNReal.toReal_nonneg
/-- 将rel值化为drop A.1 B.1 r -/
theorem relEqDrop (A B:T.L Unit) (r:ℝ):RLat.rel A (ShiftLat.shift r B) = drop A.1 B.1 r := by
  have e:(ShiftLat.shift r B).1 = T.scale (-r) B.1 := by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf, ← comapNeEqRel inf_le_left]
  exact (comapNeEqInt A.2 (A ⊓ ShiftLat.shift r B).2).symm
/-- 核对shiftedRank与drop相等 -/
theorem max2 (x x':T.toLatSys.X) (r:ℝ):L2Pt.shiftedRank x x' r = drop x.pt.1 x'.pt.1 r := relEqDrop _ _ r
/-- 核验算术度数中的base -/
theorem spec5:(ShiftLat.base:T.L Unit).1 = T.o := SMS.Sub.nId T.o
variable {A A' B B':T.toSMS.Sub Unit}
/-- 推出drop A B 0=(T.rel A B).toReal -/
theorem dropEqRel (hB:B ∈ T.L Unit):drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, sId (T.L_le_C _ hB)]
/-- 算术度数中drop A B反单调 -/
theorem antitoneDrop (hA:A ∈ T.L Unit) (hB:B ∈ T.L Unit):Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (relNe (T.L_le_C _ hA) (hSTendstoMem (-r) hB))
    (T.relBd A (subNonnegLe (neg_le_neg h) (T.L_le_C _ hB)))
/-- 改写证线性组合得drop A B r=0 -/
theorem dropEqZero (hB:B ∈ T.L Unit) {a b r:ℝ} (h:A ≤ T.scale (-a) T.o) (h':T.scale b T.o ≤ B)
    (hr:a+b ≤ r):drop A B r = 0 := by
  have ho := T.L_le_C _ (smsSubMem2 (T := T))
  have:A ≤ T.scale (-r) B :=
    calc A ≤ T.scale (-r+b) T.o := h.trans (subNonnegLe (by linarith) ho)
      _ ≤ T.scale (-r) B := by
        rw [CSys.singleEqMul _ _ ho]
        exact (monotoneA _ (T.scaleC _ _ ho) (T.L_le_C _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le this, ENNReal.toReal_zero]
/-- 由pt和hs构造val4 -/
def val4 (hn:n ∈ T.L Unit) {φ:ℝ} (h:T.scale φ T.o ≤ n) (h':n ≤ T.scale (-φ) T.o):T.toLatSys.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.scale_eq_shift_neg (-s) (⟨n, hn⟩:T.L Unit)
    rw [neg_neg] at this
    exact ((sId (T.L_le_C _ hn)).ge.trans (subNonnegLe (neg_nonpos.2 hs) (T.L_le_C _ hn))).trans this.le
  integrableOn_rel_pt_shift_base := by
    simp only [relEqDrop, spec5]
    exact intOnIoi5 (antitoneDrop hn smsSubMem2) (a := φ+0) fun r =>
      dropEqZero smsSubMem2 h' (sId (T.L_le_C _ smsSubMem2)).le
  integrableOn_rel_base_shift_pt := by
    simp only [relEqDrop, spec5]
    refine intOnIoi5 (antitoneDrop smsSubMem2 hn) (a := 0+φ) fun r => dropEqZero hn ?_ h
    rw [neg_zero, sId (T.L_le_C _ smsSubMem2)]
/-- 用dist x x'控制实数值 -/
theorem relLeDist2 (x x':T.toLatSys.X):(T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.relEqZero2, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := L2Pt.univEqReal x x'
  have:IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint:Integrable (fun a => a^2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a-0) 0 ∂μ := by rw [← hell, max2, dropEqRel x'.pt.2]
    _ ≤ ∫ a, (a^2/(2*d)+d/2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a^2/(2*d)+d/2-a = (a-d)^2/(2*d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring
/-- 把dist x x'化为积分 -/
theorem dist11 (x x':T.toLatSys.X) :
    dist x x' = √(2 * ∫ r in Ioi (0:ℝ), (drop x.pt.1 x'.pt.1 r+drop x'.pt.1 x.pt.1 r)) := by
  simp only [L2Pt.distEqIoi, max2]
/-- 由val4构造trunc -/
def trunc (x:T.toLatSys.X) (φ:ℕ):T.toLatSys.X :=
  val4 (n := x.pt.1 ⊓ T.scale (-(φ:ℝ)) T.o ⊔ T.scale φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (hSTendstoMem _ smsSubMem2)) (hSTendstoMem _ smsSubMem2)) le_sup_right
    (sup_le inf_le_right (subNonnegLe (neg_le_self φ.cast_nonneg) (T.L_le_C _ smsSubMem2)))
/-- 用交与并展开pt -/
theorem trunc8 (x:T.toLatSys.X) (φ:ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ:ℝ)) T.o ⊔ T.scale φ T.o := rfl
/-- 化简证极限为零 -/
theorem tendstoGtRel6 (x:T.toLatSys.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1+T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, SMS.Sub.nId, trunc8]
  rw [add_comm, T.rel9 inf_le_left]
  exact add_le_add ((T.relBd _ le_sup_left).trans_eq (T.rel_inf _ _)) le_rfl
/-- 改写估计和的上界 -/
theorem dropBd (x:T.toLatSys.X) (φ:ℕ) {r:ℝ} (hr:0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r+drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r+drop x.pt.1 T.o r := by
  have ho := T.L_le_C _ (smsSubMem2 (T := T))
  have hx := T.L_le_C _ x.pt.2
  have hxr:x.pt.1 ≤ T.scale (-r) x.pt.1 := (sId hx).ge.trans (subNonnegLe (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (relNe ho (hSTendstoMem _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (relNe hx (hSTendstoMem _ smsSubMem2)) ?_)
  · rw [trunc8, T.rel9 (inf_le_left.trans hxr)]
    exact T.relBd3 (T.scale_le _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf x.pt.1 (T.scale (-r) T.o)]
    refine T.relBd _ ?_
    rw [trunc8, supMemHSEq _ ((T.C _).inf_mem hx (T.scaleC _ _ ho)) (T.scaleC _ _ ho), infMemHSEq _ hx (T.scaleC _ _ ho),
      ← CSys.singleEqMul _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (subNonnegLe (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))
/-- 由同余性证(trunc的收敛性 -/
theorem tendstoTrunc (x:T.toLatSys.X):Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom:IntegrableOn (fun r => drop T.o x.pt.1 r+drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrableOn_rel_pt_shift_base
    have h₂ := x.integrableOn_rel_base_shift_pt
    simp only [relEqDrop, spec5] at h₁ h₂
    exact h₂.add h₁
  have hanti: ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r+drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitoneDrop (trunc x φ).pt.2 x.pt.2).add (antitoneDrop x.pt.2 (trunc x φ).pt.2)
  have hpos: ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r+drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hzeroA:Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0+drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendstoGtRel6 x)).congr fun φ => ?_
    rw [dropEqRel x.pt.2, dropEqRel (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (relNe (T.L_le_C _ (trunc x φ).pt.2) x.pt.2) (relNe (T.L_le_C _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact dropBd x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) hzeroA))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist11, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt
end APF.ZeroNeTopSupMem
end
end

/- P.M35160 -/
section
open Finset
namespace APF
open GridNetworks
namespace IntPushTh
variable {Q:Type} [Fintype Q] [DecidableEq Q]
/-- 用向量定义encodeBd -/
def encodeBd (D:(curveSubm → Q) → ℚ) (Z:(curveSubm → Q) → ℤ):Fin 3 → (curveSubm → Q) → ℚ :=
  ![(2:ℚ) • D, fun z => cutCoord Q z-2*D z-2*Z z, fun z => 2*Z z]
omit [DecidableEq Q] in
/-- 用基数控制和式 -/
theorem sumLeCard13 {T:(curveSubm → Q) → ℚ} {t:ℝ} (h: ∀ z, |(T z:ℝ)| ≤ t) :
    ∑ z, |(T z:ℝ)| ≤ (Fintype.card Q:ℝ)^4*t := by
  simpa using sum_le_card_nsmul univ _ t fun z _ => h z
/-- 构造ArH所需见证 -/
theorem encodeCard (hQ:2 ≤ Fintype.card Q) {K:ℕ} {D:(curveSubm → Q) → ℚ} {Z:(curveSubm → Q) → ℤ}
    (hE: ∀ z, |(cutCoord Q z:ℝ)/2-D z-Z z| ≤ 1/(Fintype.card Q:ℝ)^6)
    (hD: ∀ z, |(D z:ℝ)| ≤ (Fintype.card Q:ℝ)^K) :
    ArH (encodeBd D Z) (1/Fintype.card Q) ((Fintype.card Q:ℝ)^(K+7)) := by
  have hc:(2:ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  generalize hBddDeg3:(Fintype.card Q:ℝ) = c at *
  have hc1:1 ≤ c := by linarith
  have hK:1 ≤ c^K := one_le_pow₀ hc1
  have hbig:c^4*(8*c^K) ≤ c^(K+7) := by
    have:8 ≤ c^3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hc 3)
    calc c^4*(8*c^K) ≤ c^4*(c^3*c^K) := by gcongr
      _ = _ := by ring
  have hW: ∀ z, |(cutCoord Q z:ℝ)| ≤ 1 := fun z => by
    unfold cutCoord
    split_ifs <;> simp
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, rfl⟩, ?_, ?_, one_le_pow₀ hc1, ?_, ?_⟩
  · simp only [encodeBd, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine (sumLeCard13 (t := 2*(1/c^6)) fun z => ?_).trans ?_
    · have := abs_le.1 (hE z)
      simp only [encodeBd, Matrix.cons_val]
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hBddDeg3]
      field_simp
      exact hc
  · exact (div_le_one (by linarith)).2 hc1
  · refine (sumLeCard13 (t := 8*c^K) fun z => ?_).trans (hBddDeg3 ▸ hbig)
    have := abs_le.1 (hD z)
    simp only [encodeBd, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (sumLeCard13 (t := 8*c^K) fun z => ?_).trans (hBddDeg3 ▸ hbig)
    have h1 := abs_le.1 (hD z)
    have h2 := abs_le.1 (hW z)
    have h3 := abs_le.1 ((hE z).trans ((div_le_one (by positivity)).2 (one_le_pow₀ hc1)))
    simp only [encodeBd, Matrix.cons_val]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
/-- 清分母时用1/2控制积 -/
theorem finsuppBd {c:ℝ} {K:ℕ} (hc:2*3^(2*K+1+2) ≤ c) :
    3^(2*K+1+2)*(1/c)^(2*K+1)*(c^K)^2 ≤ 1/2 := by
  have h0:0 < c := lt_of_lt_of_le (by positivity) hc
  have:(1/c)^(2*K+1)*(c^K)^2 = 1/c := by
    rw [one_div_pow, ← pow_mul, mul_comm K, pow_succ]
    field_simp
  rw [mul_assoc, this, mul_one_div, div_le_iff₀ h0]
  linarith
end IntPushTh
end APF
end

/- P.M28689 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
variable (p) in
/-- 取生成理想 -/
def idealDep (c:ℝ) (Q:psIdl K dep):Ideal (psIdl K dep) := Ideal.span {x | ∃ I:ProjH dep, idlEqP p 1 I ≤ c ∧ x = D p K I Q}
end APF.PPM.WCP
end
end
