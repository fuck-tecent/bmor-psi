import Conjectures.Goldbach.AlreadRationalRadical.GeneratedModuleClosure

/-! 通过坐标映射、克罗内克积与支撑限制研究带标记张量的逼近。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType10 {T:Sort*} (_:T):= T

/- P.M15065 -/
section
open Filter Topology
noncomputable section
namespace APF
namespace RLat
variable {L L' L'':Type*} [Lattice L] [RLat L] [Lattice L'] [RLat L'] [Lattice L''] [RLat L'']
/-- 推出rkDist (f a) (f b)≤rkDist a b -/
theorem subLeLeSupLe {f:L → L'} (hf:Monotone f)
    (hvAux: ∀ a b,b ≤ a → val (f a)-val (f b) ≤ val a-val b) (a b:L):rkDist (f a) (f b) ≤ rkDist a b :=
  (sub_le_sub (strictMonotoneLe (hf.le_map_sup a b)) (strictMonotoneLe (hf.map_inf_le a b))).trans (hvAux _ _ inf_le_sup)
/-- 线性组合证双向比较得f a=g a -/
theorem leLePosLeAddEq {s:Set L} (dense: ∀ a,a ∈ isAlgIsRing s) {f g:L → L'} (hf: ∀ a b,rkDist (f a) (f b) ≤ rkDist a b)
    (hg: ∀ a b,rkDist (g a) (g b) ≤ rkDist a b) (h: ∀ a ∈ s,f a = g a) (a:L):f a = g a:= by
  refine aEqB5 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valNonneg8 _ _))
  obtain ⟨b,hb,hab⟩:= dense a (ε/2) (half_pos hε)
  have h₁:= relBd4 (f a) (f b) (g a)
  have h₂:= hg a b
  rw [← h b hb,supInfCommEq] at h₂
  linarith [hf a b]
section Extend
variable {P:L → L' → Prop} (val_eq: ∀ {a a'},P a a' → val a' = val a)
  (inf: ∀ {a a' b b'},P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense: ∀ a,a ∈ isAlgIsRing {b | ∃ b',P b b'})
include val_eq inf
/-- 改写得rkDist a' b'=rkDist a b -/
theorem valEqInfEq {a b:L} {a' b':L'} (ha:P a a') (hb:P b b'):rkDist a' b' = rkDist a b:= by
  rw [add27,add27,val_eq ha,val_eq hb,val_eq (inf ha hb)]
include dense
/-- 选取c控制rkDist c x' -/
theorem exDnsOnePosNat (a:L): ∃ c:L', ∀ x x',P x x' → rkDist c x' ≤ rkDist a x:= by
  choose b hb opTgt using fun n:ℕ => dense a (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):= tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c,hc⟩:= exLimSig b' fun ε hε => by
    obtain ⟨k,hk⟩:= eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k,fun m hm n hn => ?_⟩
    rw [valEqInfEq val_eq inf (hb' m) (hb' n)]
    linarith [relBd4 (b m) a (b n),supInfCommEq (b m) a,opTgt m,opTgt n,hk m hm,hk n hn]
  refine ⟨c,fun x x' hx => ?_⟩
  have lim':= (hc.add lim).add_const (rkDist a x)
  rw [add_zero,zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e:= valEqInfEq val_eq inf (hb' n) hx
  linarith [relBd4 c (b' n) x',supInfCommEq c (b' n),relBd4 (b n) a x,supInfCommEq (b n) a,opTgt n]
/-- 用外延性证使f a与a'相等 -/
theorem appEqRel: ∃ f:L → L',(∀ a a',P a a' → f a = a') ∧ (∀ a,val (f a) = val a) ∧
    ∀ a b,f (a ⊓ b) = f a ⊓ f b:= by
  choose f hf using exDnsOnePosNat val_eq inf dense
  have ext: ∀ a a',P a a' → f a = a':= fun a a' h =>
    aEqB5 (le_antisymm ((hf a a a' h).trans_eq (valEqZero30 a)) (valNonneg8 _ _))
  have evalBd: ∀ a b,rkDist (f a) (f b) ≤ rkDist a b:= fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x,⟨x',hx⟩,opTgt⟩:= dense b (ε/2) (half_pos hε)
    linarith [relBd4 (f a) x' (f b),supInfCommEq x' (f b),hf a x x' hx,hf b x x' hx,relBd4 a b x]
  refine ⟨f,ext,fun a => ?_,fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x,⟨x',hx⟩,opTgt⟩:= dense a (ε/2) (half_pos hε)
    have h₁:= abs_le.1 (subBd (f a) x')
    have h₂:= abs_le.1 (subBd a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx,val_eq hx]
  · refine leLePosLeAddEq dense (f:= fun a => f (a ⊓ b)) (g:= fun a => f a ⊓ f b)
      (fun _ _ => (evalBd _ _).trans (relLeAddLe ..)) (fun _ _ => (relLeAddLe ..).trans (evalBd _ _)) ?_ a
    rintro a ⟨a',ha⟩
    simp only [inf_comm a,inf_comm (f a)]
    refine leLePosLeAddEq dense (f:= fun b => f (b ⊓ a)) (g:= fun b => f b ⊓ f a)
      (fun _ _ => (evalBd _ _).trans (relLeAddLe ..)) (fun _ _ => (relLeAddLe ..).trans (evalBd _ _)) ?_ b
    rintro b ⟨b',hb⟩
    rw [ext _ _ (inf hb ha),ext _ _ ha,ext _ _ hb]
end Extend
end RLat
end APF
end
end

/- P.M33202 -/
section
open Filter Topology
noncomputable section
namespace APF
namespace RLat
variable {L L':Type*} [Lattice L] [RLat L] [Lattice L'] [RLat L']
/-- 线性组合得rel a b≤rkDist a b -/
theorem relBd77 (a b:L):rel a b ≤ rkDist a b:= by linarith [rel2 a b,relNonneg b a]
/-- 用和控制rel a b -/
theorem relBd60 (a b a' b':L):rel a b ≤ rel a' b'+rkDist a a'+rkDist b b':= by
  linarith [relBd2 a a' b,relBd2 a' b' b,relBd77 a a',relBd77 b' b,supInfCommEq b b']
section Extend
variable {P:L → L' → Prop} (short: ∀ {a a' b b'},P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense: ∀ a,a ∈ isAlgIsRing {b | ∃ b',P b b'})
include short
/-- 改写得rkDist a' b'≤rkDist a b -/
theorem addLeShortLe {a b:L} {a' b':L'} (ha:P a a') (hb:P b b'):rkDist a' b' ≤ rkDist a b:= by
  rw [rel2,rel2]
  exact add_le_add (short ha hb) (short hb ha)
include dense
/-- 选取c控制rkDist c x' -/
theorem exDnsOnePosNat2 (a:L): ∃ c:L', ∀ x x',P x x' → rkDist c x' ≤ rkDist a x:= by
  choose b hb opTgt using fun n:ℕ => dense a (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):= tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c,hc⟩:= exLimSig b' fun ε hε => by
    obtain ⟨k,hk⟩:= eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k,fun m hm n hn => ?_⟩
    linarith [addLeShortLe short (hb' m) (hb' n),relBd4 (b m) a (b n),supInfCommEq (b m) a,opTgt m,opTgt n,
      hk m hm,hk n hn]
  refine ⟨c,fun x x' hx => ?_⟩
  have lim':= (hc.add lim).add_const (rkDist a x)
  rw [add_zero,zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [addLeShortLe short (hb' n) hx,relBd4 c (b' n) x',supInfCommEq c (b' n),relBd4 (b n) a x,
    supInfCommEq (b n) a,opTgt n]
/-- 使val (f a)与val a相等 -/
theorem exShortDns (val_eq: ∀ {a a'},P a a' → val a' = val a) :
    ∃ f:L →o L',(∀ a a',P a a' → f a = a') ∧ ∀ a,val (f a) = val a:= by
  choose f hf using exDnsOnePosNat2 short dense
  refine ⟨⟨f,fun a b hab => aLeB (le_of_forall_pos_le_add fun ε hε => ?_)⟩,fun a a' h =>
    aEqB5 (le_antisymm ((hf a a a' h).trans_eq (valEqZero30 a)) (valNonneg8 _ _)),fun a => ?_⟩
  · obtain ⟨x,⟨x',hx⟩,opTgt⟩:= dense a (ε/4) (by positivity)
    obtain ⟨y,⟨y',hy⟩,valuationIff_2⟩:= dense b (ε/4) (by positivity)
    linarith [relBd60 (f a) (f b) x' y',short hx hy,relBd60 x y a b,relEqZero hab,hf a x x' hx,
      hf b y y' hy,supInfCommEq x a,supInfCommEq y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x,⟨x',hx⟩,opTgt⟩:= dense a (ε/2) (half_pos hε)
    have h₁:= abs_le.1 (subBd (f a) x')
    have h₂:= abs_le.1 (subBd a x)
    change |val (f a)-val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx,val_eq hx]
end Extend
/-- 线性组合得f a≤c -/
theorem cBd5 {s:Set L} (dense: ∀ a,a ∈ isAlgIsRing s) {f:L → ℝ} {c:ℝ}
    (hf: ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b,rkDist a b < δ → f a ≤ f b+ε) (h: ∀ a ∈ s,f a ≤ c) (a:L):f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ,hδ,opTgt⟩:= hf a ε hε
    obtain ⟨b,hb,hab⟩:= dense a δ hδ
    linarith [opTgt b hab,h b hb]
end RLat
namespace CRL
variable {L L':Type*} [CRL L] [CRL L']
/-- 改写证线性组合得f x=f a⊔f b -/
theorem supLeIndEq {f:L → L'} (hf:Monotone f) (hvAux: ∀ a,val (f a) = val a) {x a b:L} (ha:a ≤ x) (hb:b ≤ x)
    (sum:val x ≤ val a+val b) (ind:Disjoint (f a) (f b)):f x = f a ⊔ f b:= by
  refine (RLat.aEqB3 (sup_le (hf ha) (hf hb)) ?_).symm
  have:= RLat.val_sup_add_val_inf (f a) (f b)
  rw [ind.eq_bot,val_bot,hvAux,hvAux] at this
  rw [hvAux]
  linarith
end CRL
end APF
end
end

/- P.M54542 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
/-- 分情形证μ.real可积 -/
theorem intOnGtReal {μ:Measure ℝ} [IsFiniteMeasure μ] (int:Integrable (fun a:ℝ => a^2) μ) :
    IntegrableOn (fun t => t*μ.real {a | t ≤ |a|}) (Ioi 0):= by
  have anti:Antitone fun t => μ.real {a:ℝ | t ≤ |a|}:= fun s t h => measureReal_mono fun a ha => h.trans ha
  have matBd44:= lintegral_rpow_eq_lintegral_meas_le_mul μ (f:= fun a:ℝ => |a|) (ae_of_all _ fun a => abs_nonneg a)
    (by fun_prop) two_pos
  have fin:= int.lintegral_lt_top
  simp only [Real.rpow_two,sq_abs] at matBd44
  rw [matBd44,ENNReal.mul_lt_top_iff] at fin
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (le_of_lt ht) measureReal_nonneg)).2 ?_⟩
  have e: ∫⁻ t in Ioi 0,ENNReal.ofReal (t*μ.real {a | t ≤ |a|}) =
      ∫⁻ t in Ioi 0,μ {a | t ≤ |a|}*ENNReal.ofReal (t^((2:ℝ)-1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [ENNReal.ofReal_mul (le_of_lt ht),ofReal_measureReal,mul_comm]
      norm_num
  rw [e]
  rcases fin with h | h | h
  · exact h.2
  · simp at h
  · simp [h]
variable {L:Type*} [CRL L]
/-- 由单调性得IsL2Fil s -/
theorem antitoneAnti {s:ℝ → L} (anti:Antitone s) (left: ∀ a,s a = ⨅ b ∈ Iio a,s b) {μ:Measure ℝ}
    [IsFiniteMeasure μ] (h: ∀ a,μ.real (Ici a) = val (s a)) (hm:μ.real univ = totalRank L)
    (int:Integrable (fun a:ℝ => a^2) μ):IsL2Fil s:= by
  have hvAux:Antitone fun a => val (s a):= fun a b h => RLat.strictMonotoneLe (anti h)
  refine ⟨anti,left,CRL.aEqTop ?_,CRL.aEqBot ?_, ?_, ?_⟩
  · have lim:= (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Ici_atBot μ)
    exact hm ▸ le_of_tendsto' lim fun a => (h a).trans_le (RLat.strictMonotoneLe (le_iSup s a))
  · have lim:= tendsto_measure_iInter_atTop (μ:= μ) (s:= fun a:ℝ => Ici a)
      (fun a => measurableSet_Ici.nullMeasurableSet) (fun a b hab => Ici_subset_Ici.2 hab) ⟨0,measure_ne_top _ _⟩
    rw [show ⋂ a:ℝ,Ici a = ∅ from eq_empty_of_forall_notMem fun b hb =>
      (lt_add_one b).not_ge (mem_iInter.1 hb (b+1)),measure_empty] at lim
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim)
      fun a => (RLat.strictMonotoneLe (iInf_le s a)).trans (h a).ge
  · refine (intOnGtReal int).mono' (measurable_id.mul hvAux.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (CRL.padicNonneg _)), ← h]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => le_trans hb (le_abs_self b)) (le_of_lt ha)
  · have neg:IntegrableOn (fun t => -t*μ.real {a | -t ≤ |a|}) (Iio 0) :=
      IntegrableOn.comp_neg_Iio (f:= fun t => t*μ.real {a | t ≤ |a|})
        (by rw [neg_zero]; exact intOnGtReal int)
    refine neg.mono' (measurable_id.mul (measurable_const.sub hvAux.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (CRL.leTopNonnegLe _))),
      ← h, ← hm, ← measureReal_compl measurableSet_Ici, ← neg_mul]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact (neg_le_neg (not_le.1 hb).le).trans (neg_le_abs b)
/-- 由le_antisymm推得iioEqAdd -/
theorem iioEqAdd {α:Type*} [CompleteLattice α] {s:ℝ → α} (anti:Antitone s) (a:ℝ) :
    ⨅ b ∈ Iio a,s b = ⨅ n:ℕ,s (a-1/(n+1)):= by
  refine le_antisymm (le_iInf fun n => biInf_le s (mem_Iio.2 (sub_lt_self a Nat.one_div_pos_of_nat)))
    (le_iInf₂ fun b hb => ?_)
  obtain ⟨n,hn⟩:= exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
  exact (iInf_le _ n).trans (anti (by linarith))
/-- 由le_antisymm推得iio3 -/
theorem iio3 {α:Type*} [CompleteLattice α] (s:ℝ → α) (a:ℝ) :
    ⨅ b ∈ Iio a,s b = ⨅ b ∈ Iio a, ⨅ c ∈ Iio b,s c:= by
  refine le_antisymm (le_iInf₂ fun b hb => biInf_mono fun c hc => mem_Iio.2 ((mem_Iio.1 hc).trans (mem_Iio.1 hb))) (le_iInf₂ fun c hc => ?_)
  obtain ⟨b,h₁,h₂⟩:= exists_between (mem_Iio.1 hc)
  exact (iInf₂_le b h₂).trans (iInf₂_le c h₁)
end APF.AemeasurableFst
end
end

/- P.M88711 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace Sr2
/-- 用和控制Real.negMulLog -/
theorem negLeLog {w m N:ℝ} (hw:0 ≤ w) (hwmAux:w ≤ m) (hN:0 < N) :
    Real.negMulLog w ≤ w*(Real.log N-Real.log m)+(m/N-w):= by
  rcases hw.eq_or_lt with rfl | hw
  · simpa using div_nonneg hwmAux hN.le
  · have hm:0 < m:= hw.trans_le hwmAux
    have h:= Real.log_le_sub_one_of_pos (show 0 < m/(N*w) by positivity)
    rw [Real.log_div hm.ne' (by positivity),Real.log_mul hN.ne' hw.ne'] at h
    have h':= mul_le_mul_of_nonneg_left h hw.le
    have e:w*(m/(N*w)-1) = m/N-w:= by field_simp
    rw [e] at h'
    rw [Real.negMulLog]
    linarith
/-- 逐项比较两侧和式 -/
theorem negBd {J:Type} (s:Finset J) (w:J → ℝ) (hw: ∀ i,0 ≤ w i) :
    ∑ i ∈ s,Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s,w i)+(∑ i ∈ s,w i)*Real.log s.card:= by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN:(0:ℝ) < s.card:= by exact_mod_cast hs.card_pos
  refine (Finset.sum_le_sum fun i hi =>
    negLeLog (hw i) (Finset.single_le_sum (fun j _ => hw j) hi) hN).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Real.negMulLog]
  field_simp
  ring
/-- 用求和定义relBd6 -/
def relBd6 {ρ κ:Type} [Fintype κ] (v:Matrix ρ κ ℤ) (j:ρ):ℕ:= ∑ i,if v j i = 0 then 0 else 1
/-- 逐项，把relBd6 v j化为基数 -/
theorem relEqUniv {ρ κ:Type} [Fintype κ] (v:Matrix ρ κ ℤ) (j:ρ) :
    relBd6 v j = (Finset.univ.filter fun i => v j i ≠ 0).card:= by
  rw [relBd6,Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h:v j i = 0 <;> simp [h]
/-- 改写得0≤logEntropy v w -/
theorem valNonneg131 {ρ κ:Type} [Fintype ρ] [Fintype κ] {v:Matrix ρ κ ℤ} {sh:κ → ℝ} {w:Matrix ρ κ ℝ}
    (h:IsRowAllocation v sh w):0 ≤ logEntropy v w:= by
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · refine mul_nonneg (h.nonneg j i) ?_
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  · refine Real.negMulLog_nonneg (h.nonneg j i) ?_
    rw [← h.row j]
    exact Finset.single_le_sum (fun i _ => h.nonneg j i) (Finset.mem_univ i)
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v:Matrix ρ κ ℤ} {u:ρ → ℝ} {sh:κ → ℝ}
  {w:Matrix ρ (ρ ⊕ κ) ℝ}
section ShapeKind
variable (h:IsRowAllocation (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h
/-- 化简得w j (.inl j')=0 -/
theorem inlEqZero3 {j j':ρ} (hj:j ≠ j'):w j (.inl j') = 0 :=
  h.supp j _ (by simp [Matrix.one_apply_ne hj])
/-- 化简得w j (.inl j)=u j -/
theorem inl66 (j:ρ):w j (.inl j) = u j:= by
  have:= h.col (.inl j)
  rwa [Finset.sum_eq_single j (fun j' _ hj => inlEqZero3 h hj) (by simp)] at this
/-- 化简得∑i,w j (.inr i)=1-u j -/
theorem inrEqSub2 (j:ρ): ∑ i,w j (.inr i) = 1-u j:= by
  have:= h.row j
  rw [Fintype.sum_sum_type,Finset.sum_eq_single j (fun j' _ hj => inlEqZero3 h hj.symm) (by simp),
    inl66 h] at this
  linarith
/-- 逐项，将logEntropy展开为求和 -/
theorem matEqInr6:logEntropy (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i,w j (.inr i)*Real.log |(v j i:ℝ)| +
      ∑ j,(Real.negMulLog (u j) + ∑ i,Real.negMulLog (w j (.inr i))):= by
  rw [logEntropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type,Finset.sum_eq_single j (fun j' _ hj => by simp [inlEqZero3 h hj.symm]) (by simp),
    inl66 h,Finset.sum_add_distrib]
  simp only [Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,Matrix.one_apply_eq,Int.cast_one,abs_one,
    Real.log_one]
  ring
/-- 用对数控制和式 -/
theorem negLeEntropy (c:ℕ) (j:ρ):Real.negMulLog (u j) + ∑ i,Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j)+Real.log (c+relBd6 v j:ℕ):= by
  set s:= Finset.univ.filter fun i => v j i ≠ 0 with hs
  have hoff: ∀ i ∈ Finset.univ,i ∉ s → w j (.inr i) = 0:= fun i _ hi =>
    h.supp j _ (by simpa [hs] using hi)
  have hsum: ∑ i ∈ s,w j (.inr i) = 1-u j:= by
    rw [Finset.sum_subset s.subset_univ hoff,inrEqSub2 h]
  have hNormLeX:= negBd s (fun i => w j (.inr i)) fun i => h.nonneg j _
  rw [hsum,Finset.sum_subset s.subset_univ fun i hi hi' => by rw [hoff i hi hi',Real.negMulLog_zero]] at hNormLeX
  have hu:0 ≤ u j:= inl66 h j ▸ h.nonneg j _
  have diffExp:Real.log s.card ≤ Real.log (c+relBd6 v j:ℕ):= by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [h0,Nat.cast_zero,Real.log_zero]
      exact Real.log_natCast_nonneg _
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      rw [relEqUniv]
      exact_mod_cast Nat.le_add_left _ _
  have hpos:= mul_nonneg hu (Real.log_natCast_nonneg s.card)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith
/-- 由sum_comm推得inrLeLam -/
theorem inrLeLam {a:ρ → ℝ} {lam:κ → ℝ}
    (hl: ∀ j i,v j i ≠ 0 → Real.log |(v j i:ℝ)| ≤ lam i-a j) :
    ∑ j, ∑ i,w j (.inr i)*Real.log |(v j i:ℝ)| ≤ ∑ i,lam i*sh i - ∑ j,a j*(1-u j):= by
  have htermA: ∀ j i,w j (.inr i)*Real.log |(v j i:ℝ)| ≤ lam i*w j (.inr i)-a j*w j (.inr i):= by
    intro j i
    by_cases h0:v j i = 0
    · simp [h.supp j (.inr i) h0]
    · have:= mul_le_mul_of_nonneg_left (hl j i h0) (h.nonneg j (.inr i))
      linarith
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => htermA j i).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,inrEqSub2 h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.col,Sum.elim_inr]
/-- 用对数和控制对数熵 -/
theorem matLeLam {a:ρ → ℝ} {lam:κ → ℝ}
    (hl: ∀ j i,v j i ≠ 0 → Real.log |(v j i:ℝ)| ≤ lam i-a j) (c:ρ → ℕ) :
    logEntropy (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) w ≤ ∑ i,lam i*sh i - ∑ j,a j +
      ∑ j,(a j*u j+Real.binEntropy (u j)) + ∑ j,Real.log (c j+relBd6 v j:ℕ):= by
  have h1:= inrLeLam h hl
  have h2:= Finset.sum_le_sum fun j (_:j ∈ Finset.univ) => negLeEntropy h (c j) j
  rw [matEqInr6 h]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h1 h2 ⊢
  linarith
end ShapeKind
end Sr2
end APF
end
end

/- P.M25589 -/
section
open MeasureTheory Set
noncomputable section
namespace APF.RenamingLeBotIff
/-- 要求AntiPf含anti及左分量 -/
structure AntiPf (E:ℝ) (e:ℝ → ℝ):Prop where
  anti:Antitone e
  left: ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t-ε) t,e s = e t
  low: ∃ a, ∀ t ≤ a,e t = E
  high: ∃ b, ∀ t,b ≤ t → e t = 0
/-- 用上确界定义sSup3 -/
def sSup3 (e:ℝ → ℝ) (h:ℝ):ℝ:= sSup {t | h ≤ e t}
/-- 用外延性得sSup3 e h=a -/
theorem sSupEqA {e:ℝ → ℝ} {h a:ℝ} (ha: ∀ t,h ≤ e t ↔ t ≤ a):sSup3 e h = a:= by
  rw [sSup3,show {t | h ≤ e t} = Iic a from Set.ext ha,csSup_Iic]
namespace AntiPf
variable {E F G:ℝ} {e e' f f' g g':ℝ → ℝ}
/-- 高斯模型中有e t≤E -/
theorem le (p:AntiPf E e) (t:ℝ):e t ≤ E :=
  let ⟨a,ha⟩:= p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))
/-- 高斯模型中有0≤e t -/
theorem valNonneg3 (p:AntiPf E e) (t:ℝ):0 ≤ e t :=
  let ⟨b,hb⟩:= p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))
/-- 高斯模型中有0≤E -/
theorem eNonneg2 (p:AntiPf E e):0 ≤ E:= (p.valNonneg3 0).trans (p.le 0)
/-- 推出t≤sSup3 e h↔h≤e t -/
theorem sSupIff (p:AntiPf E e) {h:ℝ} (hh:h ∈ Ioc 0 E) (t:ℝ):t ≤ sSup3 e h ↔ h ≤ e t:= by
  obtain ⟨a,ha⟩:= p.low
  obtain ⟨b,hb⟩:= p.high
  have bdd:BddAbove {t | h ≤ e t}:= ⟨b,fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne:{t | h ≤ e t}.Nonempty:= ⟨a,hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_,fun ht => le_csSup bdd ht⟩
  obtain ⟨ε,hε,opTgt⟩:= p.left (sSup3 e h)
  obtain ⟨s,hs,lt⟩:= exists_lt_of_lt_csSup ne (sub_lt_self (sSup3 e h) hε)
  exact (le_of_le_of_eq hs (opTgt s ⟨lt,le_csSup bdd hs⟩)).trans (p.anti ht)
/-- 高斯模型中sSup3反单调 -/
theorem antitoneSup (p:AntiPf E e):AntitoneOn (sSup3 e) (Ioc 0 E):= fun _ h₁ _ h₂ le =>
  (p.sSupIff h₁ _).2 (le.trans ((p.sSupIff h₂ _).1 le_rfl))
/-- 验证高斯模型的AEMeasurable -/
theorem aESup (p:AntiPf E e):AEMeasurable (sSup3 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitoneSup
/-- 选取C控制绝对值 -/
theorem ptsLeEval (p:AntiPf E e): ∃ C, ∀ h ∈ Ioc 0 E, |sSup3 e h| ≤ C:= by
  obtain ⟨a,ha⟩:= p.low
  obtain ⟨b,hb⟩:= p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.sSupIff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.sSupIff hh b).1 le).trans_eq (hb b le_rfl))
/-- 由单调性证sSup3可积 -/
theorem intOnGtSup (p:AntiPf E e) (p':AntiPf E e') :
    IntegrableOn (fun h => sSup3 e h*sSup3 e' h) (Ioc 0 E):= by
  obtain ⟨C,hC⟩:= p.ptsLeEval
  obtain ⟨C',hC'⟩:= p'.ptsLeEval
  refine (integrable_const (C*C')).mono' (p.aESup.mul p'.aESup).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))
/-- 验证intervalGtSup -/
theorem intervalGtSup (p:AntiPf E e) (p':AntiPf E e') :
    IntervalIntegrable (fun h => sSup3 e h*sSup3 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.eNonneg2).2 (p.intOnGtSup p')
/-- 用映射定义castGtNeSec -/
def castGtNeSec (E:ℝ) (e e':ℝ → ℝ):Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (sSup3 e h,sSup3 e' h)
/-- 验证castGtNeSec测度有限 -/
instance:IsFiniteMeasure (castGtNeSec E e e'):= by unfold castGtNeSec; infer_instance
/-- 用外延性，把real化为最小值 -/
theorem realEqMin (p:AntiPf E e) (p':AntiPf E e') (s t:ℝ) :
    (castGtNeSec E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t):= by
  have distBd4:MeasurableSet (Ici s ×ˢ Ici t):= measurableSet_Ici.prod measurableSet_Ici
  have pre:(fun h => (sSup3 e h,sSup3 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)):= by
    ext h
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_Ici,mem_Ioc,le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hh⟩
      exact ⟨hh.1,(p.sSupIff hh s).1 h₁,(p'.sSupIff hh t).1 h₂⟩
    · rintro ⟨h₀,h₁,h₂⟩
      have hh:h ∈ Ioc 0 E:= ⟨h₀,h₁.trans (p.le s)⟩
      exact ⟨⟨(p.sSupIff hh s).2 h₁,(p'.sSupIff hh t).2 h₂⟩,hh⟩
  rw [measureReal_def,castGtNeSec,Measure.map_apply_of_aemeasurable (p.aESup.prodMk p'.aESup) distBd4,
    Measure.restrict_apply' measurableSet_Ioc,pre,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (le_min (p.valNonneg3 s) (p'.valNonneg3 t))]
/-- 高斯模型中z.1可积 -/
theorem intgIff (p:AntiPf E e) (p':AntiPf E e') :
    Integrable (fun z:ℝ × ℝ => z.1*z.2) (castGtNeSec E e e') :=
  (integrable_map_measure (by fun_prop) (p.aESup.prodMk p'.aESup)).2 (p.intOnGtSup p')
/-- 由castGtNeSec推得intEqSup -/
theorem intEqSup (p:AntiPf E e) (p':AntiPf E e') :
    ∫ z,z.1*z.2 ∂castGtNeSec E e e' = ∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e' h:= by
  rw [castGtNeSec,integral_map (p.aESup.prodMk p'.aESup) (by fun_prop),
    intervalIntegral.integral_of_le p.eNonneg2]
/-- 把积分化为和 -/
theorem sSup5 (valLtOne3:AntiPf E e) (pe':AntiPf E e') (pf:AntiPf F f) (pf':AntiPf F f')
    (sr22:AntiPf G g) (pfA:AntiPf G g') (h: ∀ s t,min (g s) (g' t) = min (e s) (e' t)+min (f s) (f' t)) :
    ∫ h in (0:ℝ)..G,sSup3 g h*sSup3 g' h =
      (∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e' h) + ∫ h in (0:ℝ)..F,sSup3 f h*sSup3 f' h:= by
  have sum:castGtNeSec G g g' = castGtNeSec E e e'+castGtNeSec F f f':= L2F.genSpaceEq fun s t => by
    rw [measureReal_add_apply,sr22.realEqMin pfA,valLtOne3.realEqMin pe',pf.realEqMin pf',h]
  rw [← sr22.intEqSup pfA, ← valLtOne3.intEqSup pe', ← pf.intEqSup pf',sum,
    integral_add_measure (valLtOne3.intgIff pe') (pf.intgIff pf')]
/-- 分情形，把积分化为和 -/
theorem sSupE6 (valLtOne3:AntiPf E e) (pf:AntiPf F f) (sr22:AntiPf G g) (h: ∀ t,g t = e t+f t) :
    ∫ h in (0:ℝ)..G,sSup3 g h*sSup3 g h =
      (∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e h) + ∫ h in (0:ℝ)..F,sSup3 f h*sSup3 f h:= by
  refine sSup5 valLtOne3 valLtOne3 pf pf sr22 sr22 fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (sr22.anti st),min_eq_right (valLtOne3.anti st),min_eq_right (pf.anti st),h]
  · rw [min_eq_left (sr22.anti st),min_eq_left (valLtOne3.anti st),min_eq_left (pf.anti st),h]
/-- 由volume_Ioc推得intervalLeLe -/
theorem intervalLeLe (p:AntiPf E e) (h: ∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e h = 0) :
    (∀ t,0 < t → e t = 0) ∧ ∀ t ≤ 0,e t = E:= by
  rw [intervalIntegral.integral_of_le p.eNonneg2,setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.intOnGtSup p)] at h
  have null: ∀ a b,0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b,sSup3 e r ≠ 0) → b ≤ a:= fun a b ha hb ne => by
    have:volume (Ioc a b) = 0:= by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1,hr.2.trans hb⟩))
    rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.valNonneg3 t),fun t ht => ?_⟩
  · exact (ht.trans_le ((p.sSupIff ⟨hr.1,hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε,hε,opTgt⟩:= p.left t
    rw [← opTgt (t-ε/2) ⟨by linarith,by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.valNonneg3 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.sSupIff ⟨(p.valNonneg3 _).trans_lt hr.1,hr.2⟩ _).1 (by rw [zero]; linarith)
/-- 环化简，把积分化为和 -/
theorem sSupE (p:AntiPf E e) (p':AntiPf E e') (c:ℝ) :
    ∫ h in (0:ℝ)..E,(c*sSup3 e h-sSup3 e' h)^2 = c^2*(∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e h) +
      (∫ h in (0:ℝ)..E,sSup3 e' h*sSup3 e' h)-2*c * ∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e' h:= by
  have i₁:= (p.intervalGtSup p).const_mul (c^2)
  have i₂:= p'.intervalGtSup p'
  have i₃:= (p.intervalGtSup p').const_mul (2*c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring
/-- 用积控制幂 -/
theorem sSupBd8 (p:AntiPf E e) (p':AntiPf E e') :
    (∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e' h)^2 ≤
      (∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e h) * ∫ h in (0:ℝ)..E,sSup3 e' h*sSup3 e' h:= by
  have:= discrim_le_zero (a:= ∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e h)
    (b:= -2 * ∫ h in (0:ℝ)..E,sSup3 e h*sSup3 e' h) (c:= ∫ h in (0:ℝ)..E,sSup3 e' h*sSup3 e' h)
    fun c => by
      have nonneg:0 ≤ ∫ h in (0:ℝ)..E,(c*sSup3 e h-sSup3 e' h)^2 :=
        intervalIntegral.integral_nonneg p.eNonneg2 fun _ _ => sq_nonneg _
      rw [p.sSupE p'] at nonneg
      linarith
  rw [discrim] at this
  linarith
end AntiPf
end APF.RenamingLeBotIff
end
end

/- P.M65373 -/
section
open Finset
namespace APF.FlatR.IsPretransitiveSegment
variable {G I:Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I] [MulAction.IsPretransitive G I]
/-- 将基数写作Fintype.card值 -/
theorem card121 [Fintype G] (i z:I) :
    #{g:G | g • i = z}*Fintype.card I = Fintype.card G:= by
  have statement_eq_proof_type: ∀ z':I, #{g:G | g • i = z'} = #{g:G | g • i = z}:= by
    intro z'
    obtain ⟨a,ha⟩:= MulAction.exists_smul_eq G z' z
    refine card_bij (fun g _ => a*g) ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter,mem_univ,true_and] at hg ⊢
      rw [mul_smul,hg,ha]
    · intro g _ g' _ h
      exact mul_left_cancel h
    · intro g hg
      simp only [mem_filter,mem_univ,true_and] at hg
      refine ⟨a⁻¹*g, ?_,by simp⟩
      simp only [mem_filter,mem_univ,true_and]
      rw [mul_smul,hg, ← ha,inv_smul_smul]
  have total:= card_eq_sum_card_fiberwise (s:= (univ:Finset G)) (t:= (univ:Finset I))
    (f:= fun g => g • i) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_univ] at total
  rw [total,sum_congr rfl fun z' _ => statement_eq_proof_type z',sum_const,card_univ,smul_eq_mul,mul_comm]
/-- 选取g控制基数 -/
theorem cardLeSum2 [Fintype G] (B:I → Finset I) :
    ∃ g:G,Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i):= by
  have count: ∀ i,Fintype.card I * #{g:G | g • i ∈ B i} = Fintype.card G * #(B i):= by
    intro i
    have:= card_eq_sum_card_fiberwise (s:= ({g:G | g • i ∈ B i}:Finset G)) (t:= B i)
      (f:= fun g => g • i) (fun g hg => by simpa using hg)
    rw [this,mul_sum,mul_comm (Fintype.card G), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    rw [mul_comm, ← card121 (G:= G) i z,filter_filter]
    congr 2
    ext g
    simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    rintro rfl
    exact hz
  have swap: ∑ g:G, #{i | g • i ∈ B i} = ∑ i, #{g:G | g • i ∈ B i}:= by
    simp only [card_filter]
    exact sum_comm
  have total: ∑ g:G,Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ _g:G, ∑ i, #(B i):= by
    rw [← mul_sum,swap,mul_sum,sum_congr rfl fun i _ => count i, ← mul_sum,sum_const,card_univ,smul_eq_mul]
  obtain ⟨g, -, hg⟩:= exists_le_of_sum_le univ_nonempty total
  exact ⟨g,hg⟩
/-- 选取g控制基数 -/
theorem cardLeSum (B:I → Finset I): ∃ g:G,Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i):= by
  classical
  let H:= (MulAction.toPermHom G I).range
  have:MulAction.IsPretransitive H I:= ⟨fun i z => by
    obtain ⟨g,hg⟩:= MulAction.exists_smul_eq G i z
    exact ⟨⟨_,g,rfl⟩,hg⟩⟩
  have:Fintype H:= Fintype.ofFinite H
  obtain ⟨⟨_,g,rfl⟩,hg⟩:= cardLeSum2 (G:= H) B
  exact ⟨g,hg⟩
variable (G I) in
/-- 选取函数w控制基数 -/
theorem exAbsurdNotLtZero [Nonempty I] (m:ℕ) :
    ∃ w:ℕ → G, ∀ j < m, #{i:I | ∃ j' < j,w j' • i = w j • i} ≤ j:= by
  induction m with
  | zero => exact ⟨fun _ => 1,fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨w,hw⟩:= ih
    obtain ⟨g,hg⟩:= cardLeSum (G:= G) fun i:I => (range m).image fun j' => w j' • i
    have hsum: ∑ i:I, #((range m).image fun j' => w j' • i) ≤ Fintype.card I*m:= by
      rw [← card_univ, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i _ => card_image_le.trans (card_range m).le
    have hg':= Nat.le_of_mul_le_mul_left (hg.trans hsum) Fintype.card_pos
    refine ⟨Function.update w m g,fun j hj => ?_⟩
    have toLexE: ∀ j' < j,Function.update w m g j' = w j':= fun j' h => Function.update_of_ne (by omega) ..
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
    · refine le_trans (le_of_eq ?_) (hw j h)
      congr 1
      refine filter_congr fun i _ => exists_congr fun j' => and_congr_right fun h' => ?_
      rw [toLexE j' h',Function.update_of_ne h.ne]
    · refine le_trans (le_of_eq ?_) hg'
      congr 1
      refine filter_congr fun i _ => ?_
      simp only [mem_image,mem_range,Function.update_self]
      exact exists_congr fun j' => and_congr_right fun h' => by rw [toLexE j' h']
variable (G I) in
/-- 选取m控制基数 -/
theorem jId4 [Nonempty I]: ∃ (m:ℕ) (w:Fin m → G) (A:Fin m → Finset I),
    Fintype.card I ≤ 2*m ∧ m ≤ Fintype.card I ∧ (∀ j,2 * #(A j)ᶜ ≤ Fintype.card I) ∧
      ∀ j j' i,i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j':= by
  classical
  have hpos:0 < Fintype.card I:= Fintype.card_pos
  obtain ⟨w,hw⟩:= exAbsurdNotLtZero G I ((Fintype.card I+1)/2)
  refine ⟨(Fintype.card I+1)/2,fun j => w j,
    fun j => (univ.filter fun i => ∃ j' < (j:ℕ),w j' • i = w j • i)ᶜ,
    by omega,by omega,fun j => ?_,fun j j' i hj hj' h => ?_⟩
  · have:= hw j j.2
    have:= j.2
    rw [compl_compl]
    omega
  · simp only [mem_compl,mem_filter,mem_univ,true_and,not_exists,not_and] at hj hj'
    rcases lt_trichotomy (j:ℕ) j' with hlt | heq | hlt
    · exact absurd h (hj' j hlt)
    · exact Fin.ext heq
    · exact absurd h.symm (hj j' hlt)
variable (G) in
/-- 选取函数g控制乘2^R的积 -/
theorem powLeCard9 [Nonempty I] {A:Finset I} (hA:2 * #Aᶜ ≤ Fintype.card I) (R:ℕ) :
    ∃ g:Fin R → G,2^R * #{i:I | ∀ k,g k • i ∉ A} ≤ Fintype.card I:= by
  induction R with
  | zero => exact ⟨fun _ => 1,by simp⟩
  | succ R ih =>
    obtain ⟨g,hg⟩:= ih
    set C:Finset I:= {i:I | ∀ k,g k • i ∉ A} with hC
    obtain ⟨a,ha⟩:= cardLeSum (G:= G) fun i:I => if i ∈ C then Aᶜ else ∅
    have hsum: ∑ i:I, #(if i ∈ C then Aᶜ else ∅ : Finset I) = #C * #Aᶜ:= by
      simp [apply_ite card,sum_ite_mem]
    have hnew:(univ.filter fun i:I => ∀ k,(Fin.cons a g:Fin (R+1) → G) k • i ∉ A) =
        univ.filter fun i => a • i ∈ (if i ∈ C then Aᶜ else ∅ : Finset I):= by
      refine filter_congr fun i _ => ?_
      by_cases hi: ∀ k,g k • i ∉ A <;> simp [hC,Fin.forall_fin_succ,hi]
    refine ⟨Fin.cons a g, ?_⟩
    rw [hnew]
    set n:= #{i | a • i ∈ (if i ∈ C then Aᶜ else ∅ : Finset I)}
    have mulReal:2*n ≤ #C:= by
      refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α:= I))
      rw [hsum] at ha
      nlinarith
    calc 2^(R+1)*n = 2^R*(2*n):= by ring
      _ ≤ 2^R * #C:= Nat.mul_le_mul_left _ mulReal
      _ ≤ _:= hg
variable (G) in
/-- 选取g使g (κ i)•i∈A -/
theorem spaceNeZero [Nonempty I] {A:Finset I} (hA:2 * #Aᶜ ≤ Fintype.card I) {R:ℕ}
    (hR:Fintype.card I < 2^R): ∃ (g:Fin R → G) (κ:I → Fin R), ∀ i,g (κ i) • i ∈ A:= by
  obtain ⟨g,hg⟩:= powLeCard9 G hA R
  have none: #{i:I | ∀ k,g k • i ∉ A} = 0:= by
    by_contra h
    have:= Nat.le_mul_of_pos_right (2^R) (Nat.pos_of_ne_zero h)
    omega
  have all: ∀ i, ∃ k,g k • i ∈ A:= by
    intro i
    by_contra h
    exact (card_eq_zero.1 none ▸ notMem_empty i) (mem_filter.2 ⟨mem_univ i,not_exists.1 h⟩)
  choose κ hκ using all
  exact ⟨g,κ,hκ⟩
end APF.FlatR.IsPretransitiveSegment
end

/- P.M14080 -/
section
open Finset Filter Topology
namespace APF.FlatR.IsPretransitiveSegment
/-- 改写证转换数域得a≤0 -/
theorem aNonpos3 {a C D:ℝ} (h: ∀ k:ℕ,1 ≤ k → k*a ≤ C+D*Real.log k):a ≤ 0:= by
  have diffExp:Tendsto (fun k:ℕ => Real.log k/k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lim:Tendsto (fun k:ℕ => C/k+D*(Real.log k/k)) atTop (𝓝 (0+D*0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).add (diffExp.const_mul D)
  rw [mul_zero,add_zero] at lim
  refine ge_of_tendsto lim (eventually_atTop.2 ⟨1,fun k hk => ?_⟩)
  have hk':(0:ℝ) < k:= by exact_mod_cast hk
  rw [← mul_div_assoc, ← add_div,le_div_iff₀ hk',mul_comm]
  exact h k hk
/-- 归纳时用差控制h (n*η)-h 0 -/
theorem telescope {𝔲 h:ℝ → ℝ} {η:ℝ} {n:ℕ}
    (step: ∀ k < n,h ((k+1)*η)-h (k*η) ≤ 𝔲 ((k+2)*η)-𝔲 ((k+1)*η)) :
    h (n*η)-h 0 ≤ 𝔲 ((n+1)*η)-𝔲 η:= by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁:= ih fun k hk => step k (by omega)
    have h₂:= step n (by omega)
    have e:((n+1:ℕ)+1:ℝ) = n+2:= by push_cast; ring
    rw [e,Nat.cast_succ]
    linarith
/-- 清分母得h 1-h 0≤𝔲 1-𝔲 0 -/
theorem subBd6 {𝔲 h:ℝ → ℝ} (cont101:Continuous 𝔲) (hh:Continuous h)
    (step: ∀ η r,0 < η → η ≤ r → r+η ≤ 1 → h r-h (r-η) ≤ 𝔲 (r+η)-𝔲 r) :
    h 1-h 0 ≤ 𝔲 1-𝔲 0:= by
  have cellA: ∀ n:ℕ,h (1-1/(n+1))-h 0 ≤ 𝔲 1-𝔲 (1/(n+1)):= by
    intro n
    have hn:(0:ℝ) < n+1:= by positivity
    have hη:(0:ℝ) < 1/(n+1):= by positivity
    have one:(n+1:ℝ)*(1/(n+1)) = 1:= by field_simp
    have:= telescope (𝔲:= 𝔲) (h:= h) (η:= 1/(n+1)) (n:= n) fun k hk => by
      have hk':(k+1:ℝ) ≤ n:= by exact_mod_cast hk
      have mvPA:(0:ℝ) ≤ k:= by positivity
      have:= step (1/(n+1)) ((k+1)*(1/(n+1))) hη (by nlinarith) (by nlinarith)
      convert this using 3 <;> ring
    rwa [one,show (n:ℝ)*(1/(n+1)) = 1-1/(n+1) by linarith] at this
  have zero:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):= tendsto_one_div_add_atTop_nhds_zero_nat
  have one:Tendsto (fun n:ℕ => 1-1/((n:ℝ)+1)) atTop (𝓝 1):= by
    simpa using zero.const_sub 1
  exact le_of_tendsto_of_tendsto' (((hh.tendsto 1).comp one).sub_const _)
    (((cont101.tendsto 0).comp zero).const_sub _) cellA
end APF.FlatR.IsPretransitiveSegment
end

/- P.M00392 -/
section
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
/-- 选取函数f满足Continuous -/
private theorem contLeReal2 (a b:ℝ) {ε:ℝ} (hε:0 < ε): ∃ f:ℝ × ℝ → ℝ,Continuous f ∧ (∀ z, |f z| ≤ 1) ∧
    ∀ (μ:Measure (ℝ × ℝ)) [IsFiniteMeasure μ],μ.real (Ici a ×ˢ Ici b) ≤ ∫ z,f z ∂μ ∧
      ∫ z,f z ∂μ ≤ μ.real (Ici (a-ε) ×ˢ Ici (b-ε)):= by
  obtain ⟨f,f₀,f₁,mem⟩:= exists_continuous_zero_one_of_isClosed (X:= ℝ × ℝ)
    (s:= (Ioi (a-ε) ×ˢ Ioi (b-ε))ᶜ) (t:= Ici a ×ˢ Ici b) (isOpen_Ioi.prod isOpen_Ioi).isClosed_compl
    (isClosed_Ici.prod isClosed_Ici) (disjoint_compl_left_iff_subset.2 (prod_mono
      (Ici_subset_Ioi.2 (by linarith)) (Ici_subset_Ioi.2 (by linarith))))
  have bound: ∀ z, |f z| ≤ 1:= fun z => abs_le.2 ⟨by linarith [(mem z).1],(mem z).2⟩
  refine ⟨f,f.continuous,bound,fun μ _ => ?_⟩
  have int:Integrable f μ:= (integrable_const 1).mono' f.continuous.aestronglyMeasurable (ae_of_all _ bound)
  have distBd4: ∀ a b:ℝ,MeasurableSet (Ici a ×ˢ Ici b):= fun _ _ => measurableSet_Ici.prod measurableSet_Ici
  constructor
  · rw [← integral_indicator_one (distBd4 _ _)]
    refine integral_mono ((integrable_const 1).indicator (distBd4 _ _)) int fun z => ?_
    by_cases hz:z ∈ Ici a ×ˢ Ici b
    · rw [indicator_of_mem hz,f₁ hz]
    · rw [indicator_of_notMem hz]; exact (mem z).1
  · rw [← integral_indicator_one (distBd4 _ _)]
    refine integral_mono int ((integrable_const 1).indicator (distBd4 _ _)) fun z => ?_
    by_cases hz:z ∈ Ici (a-ε) ×ˢ Ici (b-ε)
    · rw [indicator_of_mem hz]; exact (mem z).2
    · have out:z ∈ (Ioi (a-ε) ×ˢ Ioi (b-ε))ᶜ:= fun h => hz (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self h)
      rw [indicator_of_notMem hz,f₀ out,Pi.zero_apply]
/-- 推出t≤μ.real (Ici a×ˢ Ici b) -/
private theorem tLeReal2 (μ:Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {t a b:ℝ}
    (h: ∀ ε > 0,t ≤ μ.real (Ici (a-ε) ×ˢ Ici (b-ε))):t ≤ μ.real (Ici a ×ˢ Ici b):= by
  have hm:Measurable fun z:ℝ × ℝ => min (z.1-a) (z.2-b):= by fun_prop
  have read: ∀ c,(μ.map fun z:ℝ × ℝ => min (z.1-a) (z.2-b)).real (Ici c) =
      μ.real (Ici (a+c) ×ˢ Ici (b+c)):= fun c => by
    rw [map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext z
    simp only [mem_preimage,mem_Ici,le_min_iff,mem_prod,le_sub_iff_add_le']
  have:= tLeReal (μ.map fun z:ℝ × ℝ => min (z.1-a) (z.2-b)) (t:= t) (c:= 0)
    fun c hc => by simpa only [read,sub_neg_eq_add] using h (-c) (neg_pos.2 hc)
  simpa only [read,add_zero] using this
/-- 双向比较得ν=γ -/
theorem leContEq {I:Type*} {l:Filter I} [l.NeBot] (μ:I → Measure (ℝ × ℝ))
    [∀ i,IsFiniteMeasure (μ i)] {ν γ:Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hν: ∀ a b,Tendsto (fun i => (μ i).real (Ici a ×ˢ Ici b)) l (𝓝 (ν.real (Ici a ×ˢ Ici b))))
    (hγ: ∀ f:ℝ × ℝ → ℝ,Continuous f → (∀ z, |f z| ≤ 1) →
      Tendsto (fun i => ∫ z,f z ∂μ i) l (𝓝 (∫ z,f z ∂γ))):ν = γ:= by
  refine L2F.genSpaceEq fun a b => le_antisymm ?_ ?_
  · refine tLeReal2 γ fun ε hε => ?_
    obtain ⟨f,cont,bound,between⟩:= contLeReal2 a b hε
    exact (le_of_tendsto_of_tendsto' (hν a b) (hγ f cont bound) fun i => (between (μ i)).1).trans (between γ).2
  · refine tLeReal2 ν fun ε hε => ?_
    obtain ⟨f,cont,bound,between⟩:= contLeReal2 a b hε
    exact (between γ).1.trans (le_of_tendsto_of_tendsto' (hγ f cont bound) (hν _ _) fun i => (between (μ i)).2)
/-- 由mes5推得intEqReal -/
theorem intEqReal (p q r:ℝ) {f:ℝ × ℝ → ℝ} (hf:Continuous f): ∫ z,f z ∂mes5 p q r =
    ∫ z,f (p*z.1,q*z.1+r*z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1):= by
  rw [mes5,integral_map (by fun_prop) hf.aestronglyMeasurable]
/-- 把real化为bivariateTail -/
theorem real2 (p q r a b:ℝ):(mes5 p q r).real (Ici a ×ˢ Ici b) = bivariateTail p q r a b:= by
  rw [mes5,map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl
/-- 线性组合，把映射化为积 -/
theorem subEqGsReal {p q r d:ℝ} (h:d^2 = (p-q)^2+r^2) :
    (mes5 p q r).map (fun z => z.1-z.2) = (gaussianReal 0 1).map fun z => d*z:= by
  have form: ∀ (t:ℝ) (z:ℝ × ℝ),t*(z.1-z.2) = t*z.1 + -t*z.2:= fun t z => by ring
  refine allSetEq (by fun_prop) (by fun_prop)
    (fun t => by simpa only [form] using mesAux9 p q r t (-t)) (funext fun t => ?_)
  have pair:= exp24 p q r t (-t)
  simp only [mgf,form, ← mul_assoc]
  rw [exp39, ← exp35,pair]
  congr 2
  linear_combination (-t^2)*h
/-- 将积分化为gsPosPart d ϑ -/
theorem maxE6 {p q r d:ℝ} (h:d^2 = (p-q)^2+r^2) (ϑ:ℝ) :
    ∫ z,max (z.1-z.2-ϑ) 0 ∂mes5 p q r = gsPosPart d ϑ:= by
  have:= congrArg (fun m:Measure ℝ => ∫ t,max (t-ϑ) 0 ∂m) (subEqGsReal h)
  rwa [integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)] at this
/-- 将积分化为(p-q)^2+r^2 -/
theorem intEqPow (p q r:ℝ) :
    ∫ z,(z.1-z.2)^2 ∂mes5 p q r = (p-q)^2+r^2:= by
  have h: √((p-q)^2+r^2)^2 = (p-q)^2+r^2:= Real.sq_sqrt (by positivity)
  have:= congrArg (fun m:Measure ℝ => ∫ t,t^2 ∂m) (subEqGsReal h)
  rw [integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)] at this
  have second: ∫ t:ℝ,t^2 ∂gaussianReal 0 1 = 1:= by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ:= 0) (v:= 1)
  simp only [this,mul_pow,integral_const_mul,h,second,mul_one]
/-- 把映射化为和 -/
theorem mesEqProd {J:Type} [Fintype J] [DecidableEq J] (μ:Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (w:J → ℝ) {s:Finset J} {c:J} (hc:c ∉ s) :
    (Measure.pi fun _:J => μ).map (fun ω => ∑ k ∈ insert c s,w k • ω k) =
      ((μ.map fun z => w c • z).prod ((Measure.pi fun _:J => μ).map fun ω => ∑ k ∈ s,w k • ω k)).map
        fun p => p.1+p.2:= by
  have measGt: ∀ k,Measurable fun ω:J → ℝ × ℝ => w k • ω k:= fun k => by fun_prop
  have ind:iIndepFun (fun k (ω:J → ℝ × ℝ) => w k • ω k) (Measure.pi fun _:J => μ) :=
    iIndepFun_pi (X:= fun k z => w k • z) fun k => by fun_prop
  have one:(Measure.pi fun _:J => μ).map (fun ω => w c • ω c) = μ.map fun z => w c • z :=
    ((Measurable.measurePreserving (f:= fun z:ℝ × ℝ => w c • z) (by fun_prop) μ).comp
      (measurePreserving_eval (fun _:J => μ) c)).map_eq
  have sumSm2:= (ind.indepFun_finsetSum_of_notMem measGt hc).symm
  rw [Finset.sum_fn] at sumSm2
  have conv:= sumSm2.map_add_eq_map_conv_map (measGt c) (Finset.measurable_sum _ fun k _ => measGt k)
  rw [one] at conv
  simp only [Finset.sum_insert hc]
  exact conv
end APF
end
end

/- P.M64375 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y:V → Type}
/-- 用求和定义applyMaps -/
def applyMaps [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (A: ∀ v,X v → Y v → ℚ) (T:(∀ v,Y v) → ℚ)
    (x: ∀ v,X v):ℚ :=
  ∑ y: ∀ v,Y v,(∏ v,A v (x v) (y v))*T y
/-- 要求存在A满足所列等式 -/
def RatTens [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ A: ∀ v,X v → Y v → ℚ, ∀ x,S x = applyMaps A T x
/-- 要求存在A满足所列等式 -/
def MaxH [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ A: ∀ v,X v → Y v → ℤ, ∀ x,S x = applyMaps (fun v a b => (A v a b:ℚ)) T x
/-- 用积定义tensKron -/
def tensKron (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (z: ∀ v,X v × Y v):ℚ :=
  S (fun v => (z v).1)*T fun v => (z v).2
/-- 用连乘定义intA -/
def intA {ι:Type} [Fintype ι] {X:ι → V → Type} (T: ∀ i,(∀ v,X i v) → ℚ) (z: ∀ v, ∀ i,X i v):ℚ :=
  ∏ i,T i fun v => z v i
/-- 用连乘定义tensPow -/
def tensPow (n:ℕ) (T:(∀ v,X v) → ℚ) (z: ∀ v,Fin n → X v):ℚ:= ∏ i,T fun v => z v i
/-- 将z (h v) v代入T -/
def push (h:V → V') (T:(∀ v,X v) → ℚ) (z:V' → ∀ v,X v):ℚ:= T fun v => z (h v) v
/-- 按条件分段定义eqTens -/
def eqTens {A:Type} [DecidableEq A] (S:Finset V) (z:V → A):ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S,z u = z v then 1 else 0
/-- 通过G构造comap2 -/
def comap2 {A:Type} (u:V) (G:A → (∀ v,X v) → ℚ) (z: ∀ v,X v × A):ℚ:= G (z u).2 fun v => (z v).1
/-- 要求存在n使T x=n -/
def Integral (T:(∀ v,X v) → ℚ):Prop:= ∀ x, ∃ n:ℤ,T x = n
/-- 由applyMaps构造card7 -/
def card7 [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (A: ∀ v,X v → Y v → SignType)
    (T:(∀ v,Y v) → ℚ):(∀ v,X v) → ℚ :=
  applyMaps (fun v a b => (A v a b:ℚ)) T
/-- 要求存在A控制绝对值 -/
def SignCard [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (θ acc:ℝ) (J:ℕ)
    (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ (A:Fin J → ∀ v,X v → Y v → SignType) (h:Fin J → ℕ) (Z:(∀ v,X v) → ℤ), ∀ x,
    |θ*S x - ∑ j,(card7 (A j) T x:ℝ)/2^h j-Z x| ≤ acc
/-- MemMaxMax含mem及const -/
structure MemMaxMax where
  mem:Set (ℝ → ℝ)
  const: ∀ n₀:ℝ,(fun _ => n₀) ∈ mem
  max: ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1,f C ≤ h C ∧ g C ≤ h C
  lin: ∀ f ∈ mem, ∀ K ≥ (1:ℝ), ∃ h ∈ mem, ∀ C ≥ 1,K*f (K*C)+K*C ≤ h C
/-- 由mem构造memUniv -/
def MemMaxMax.memUniv:MemMaxMax where
  mem:= Set.univ
  const _:= trivial
  max f _ g _:= ⟨fun C => Max.max (f C) (g C),trivial,fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _:= ⟨fun C => K*f (K*C)+K*C,trivial,fun _ _ => le_rfl⟩
/-- 由mem和n₀构造memConst2 -/
def MemMaxMax.memConst2 (A:ℕ) (hA:1 ≤ A):MemMaxMax where
  mem:= {f | ∃ n₀:ℝ, ∀ C ≥ 1,f C ≤ n₀*C^A}
  const n₀:= ⟨|n₀|, fun C hC => (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max:= by
    rintro f ⟨a,ha⟩ g ⟨b,hb⟩
    refine ⟨fun C => Max.max a b*C^A,⟨_,fun _ _ => le_rfl⟩,fun C hC => ?_⟩
    have hp:0 ≤ C^A:= by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin:= by
    rintro f ⟨a,ha⟩ K hK
    refine ⟨fun C => (K*(a*K^A)+K)*C^A,⟨_,fun _ _ => le_rfl⟩,fun C hC => ?_⟩
    have h1:= mul_le_mul_of_nonneg_left (ha (K*C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2:= mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by omega:A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K*(a*K^A)+K)*C^A
    linarith
/-- 要求存在n₀满足有界条件 -/
def MemExp (O:MemMaxMax) [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) :
    Prop :=
  ∀ η:ℝ,0 < η → ∃ n₀ ∈ O.mem, ∀ C:ℝ,1 ≤ C → ∀ n:ℕ,n₀ C ≤ n → ∀ θ:ℝ, ∃ J:ℕ,
    (J:ℝ) ≤ Real.exp (η*n) ∧ SignCard θ (Real.exp (-C*n)) J (tensPow n S) (tensPow n T)
/-- 要求核对系数与分段式相等 -/
def PolyCoeff [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] (A: ∀ v,X v → Y v → Polynomial ℚ) (e:ℕ)
    (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∀ x, ∀ i ≤ e,(∑ z: ∀ v,Y v,(∏ v,A v (x v) (z v))*Polynomial.C (T z)).coeff i = if i = e then S x else 0
/-- LabTens含V及X -/
structure LabTens (P:Type):Type 1 where
  V:Type
  X:V → Type
  [fintypeV:Fintype V]
  [decEqV:DecidableEq V]
  [fintypeX: ∀ v,Fintype (X v)]
  T:(∀ v,X v) → ℚ
  y:V → P
/-- 实现projectionType10实例 -/
instance gi1902x96x0:projectionType10 @LabTens.fintypeV:= @LabTens.fintypeV
/-- 实现projectionType10实例 -/
instance gi1902x96x1:projectionType10 @LabTens.decEqV:= @LabTens.decEqV
/-- 实现projectionType10实例 -/
instance gi1902x96x2:projectionType10 @LabTens.fintypeX:= @LabTens.fintypeX
/-- 以V为首项构造labT -/
abbrev labT {P:Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] (T:(∀ v,X v) → ℚ) (y:V → P) :
    LabTens P :=
  ⟨V,X,T,y⟩
/-- 以对数和定义logCard3 -/
noncomputable def LabTens.logCard3 {P:Type} (x:LabTens P):ℝ:= ∑ v,Real.log (Fintype.card (x.X v))
/-- 要求存在A满足有界条件 -/
def LabTens.SuppLE {P:Type} (x:LabTens P) (N:ℝ):Prop :=
  ∃ A: ∀ v,Finset (x.X v),(∀ z,x.T z ≠ 0 → ∀ v,z v ∈ A v) ∧ ∑ v,Real.log (A v).card ≤ N
/-- TensVal含val及zero -/
structure TensVal (P:Type) where
  val:LabTens P → ℝ
  zero: ∀ {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] (y:V → P),
    val (labT (0:(∀ v,X v) → ℚ) y) = 0
  mono: ∀ {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
    (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (y:V → P),RatTens S T → S ≠ 0 → val (labT S y) ≤ val (labT T y)
  mul: ∀ {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
    (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (y:V → P),S ≠ 0 → T ≠ 0 →
    val (labT (tensKron S T) y) = val (labT S y)+val (labT T y)
  push: ∀ {V V':Type} {X:V → Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [∀ v,Fintype (X v)] (h:V → V') (T:(∀ v,X v) → ℚ) (y:V' → P),T ≠ 0 →
    val (labT (push h T) y) = val (labT T (y ∘ h))
  add: ∀ {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] (S T:(∀ v,X v) → ℚ)
    (y:V → P),S ≠ 0 → T ≠ 0 → S+T ≠ 0 → val (labT (S+T) y) ≤ max (val (labT S y)) (val (labT T y)) +
      val (labT (eqTens (A:= Bool) (univ:Finset V)) y)
  const: ∀ {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] (T:(∀ v,X v) → ℚ)
    (y:V → P),(∀ u v,y u = y v) → val (labT T y) = 0
namespace TensVal
variable {P:Type} (F:TensVal P)
/-- 用商定义g -/
noncomputable def g [Fintype V] [DecidableEq V] (y:V → P):ℝ :=
  F.val (labT (eqTens (A:= Bool) (univ:Finset V)) y)/Real.log 2
/-- 由F.g构造d -/
noncomputable def d (p q:P):ℝ:= F.g ![p,q]
/-- 用F.val (labT T y)控制F.val -/
def distLeAdd (O:MemMaxMax):Prop :=
  ∀ {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
    (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (y:V → P),Integral S → Integral T → S ≠ 0 → T ≠ 0 → MemExp O S T →
    F.val (labT S y) ≤ F.val (labT T y)
/-- 要求F.distLeAdd MemMaxMax.memUniv -/
abbrev MemUniv:Prop:= F.distLeAdd MemMaxMax.memUniv
/-- 要求F.val x≤G.val x -/
def PtwiseLE (F G:TensVal P):Prop:= ∀ x,F.val x ≤ G.val x
end TensVal
/-- IccMaxD含midMem及hIccEqMul -/
structure IccMaxD (P:Type) extends TensVal P where
  midMem:P → P → ℝ → P
  hIccEqMul: ∀ p q, ∀ r ∈ Set.Icc (0:ℝ) 1,toTensVal.d p (midMem p q r) = r*toTensVal.d p q ∧
    toTensVal.d (midMem p q r) q = (1-r)*toTensVal.d p q
/-- 要求存在F满足各项条件 -/
def Max2 (O:MemMaxMax):Prop :=
  ∃ F:TensVal (Fin 4),F.distLeAdd O ∧ max (F.d 0 1+F.d 2 3) (F.d 0 3+F.d 1 2) < F.d 0 2+F.d 1 3
end APF
end

/- P.M69513 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
omit [(v:V) → Fintype (X v)] in
/-- 证明applyMaps与数乘相容 -/
theorem smulEqMulEq (A: ∀ v,X v → Y v → ℚ) (c:ℚ) (T:(∀ v,Y v) → ℚ):applyMaps A (c • T) = c • applyMaps A T:= by
  funext x
  simp only [applyMaps,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _
omit [(v:V) → Fintype (X v)] in
/-- 逐点证applyMaps为零 -/
theorem valEqZero171 (A: ∀ v,X v → Y v → ℚ):applyMaps A (0:(∀ v,Y v) → ℚ) = 0:= by
  funext x
  simp only [applyMaps,Pi.zero_apply,mul_zero,sum_const_zero]
omit [(v:V) → Fintype (X v)] in
/-- 逐点证交换两重求和次序 -/
theorem sum29 {ι:Type} (s:Finset ι) (A: ∀ v,X v → Y v → ℚ) (T:ι → (∀ v,Y v) → ℚ) :
    applyMaps A (∑ i ∈ s,T i) = ∑ i ∈ s,applyMaps A (T i):= by
  funext x
  simp only [applyMaps,Finset.sum_apply,mul_sum]
  exact sum_comm
omit [(v:V) → Fintype (X v)] in
/-- 逐点，把applyMaps化为和式 -/
theorem sum153 (A: ∀ v,X v → Y v → ℚ) (B: ∀ v,Y v → Z v → ℚ) (T:(∀ v,Z v) → ℚ) :
    applyMaps A (applyMaps B T) = applyMaps (fun v x z => ∑ y,A v x y*B v y z) T:= by
  funext x
  simp only [applyMaps,Fintype.prod_sum,prod_mul_distrib,mul_sum,sum_mul,mul_assoc]
  exact sum_comm
omit [(v:V) → Fintype (X v)] in
/-- 逐点证交换两重求和次序 -/
theorem sum104 {ι:V → Type} [∀ v,Fintype (ι v)] (A: ∀ v,ι v → X v → Y v → ℚ) (T:(∀ v,Y v) → ℚ) :
    applyMaps (fun v x y => ∑ i,A v i x y) T = ∑ i: ∀ v,ι v,applyMaps (fun v => A v (i v)) T:= by
  funext x
  simp only [applyMaps,Finset.sum_apply,Fintype.prod_sum,sum_mul]
  exact sum_comm
omit [(v:V) → Fintype (X v)] in
/-- 逐项证tensKron与applyMaps换序 -/
theorem mul188 {X' Y':V → Type} [∀ v,Fintype (Y' v)] (A: ∀ v,X v → Y v → ℚ) (B: ∀ v,X' v → Y' v → ℚ)
    (S:(∀ v,Y v) → ℚ) (T:(∀ v,Y' v) → ℚ) :
    tensKron (applyMaps A S) (applyMaps B T) = applyMaps (fun v x y => A v x.1 y.1*B v x.2 y.2) (tensKron S T):= by
  funext x
  rw [applyMaps, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp,Fintype.sum_prod_type]
  simp only [tensKron,applyMaps,sum_mul_sum,prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow,Equiv.coe_fn_symm_mk]
  ring
/-- 逐点证intA与applyMaps换序 -/
theorem int8 {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v,Fintype (Y i v)]
    (A: ∀ i v,X i v → Y i v → ℚ) (T: ∀ i,(∀ v,Y i v) → ℚ) :
    intA (fun i => applyMaps (A i) (T i)) = applyMaps (fun v x y => ∏ i,A i v (x i) (y i)) (intA T):= by
  funext x
  simp only [intA,applyMaps,Fintype.prod_sum,prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl
/-- 将applyMaps A T x展开为求和 -/
theorem sum57 {ι:Type} [Fintype ι] {X:V → Type} (A: ∀ v,X v → Y v → ℚ)
    (T:(∀ v,Y v) → ℚ) (x: ∀ v,X v) (φ:ι → ∀ v,Y v) (hφ:Function.Injective φ)
    (h: ∀ y,(∀ v,A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    applyMaps A T x = ∑ i,(∏ v,A v (x v) (φ i v))*T (φ i):= by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra hNeA
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeA) v (mem_univ v)) (right_ne_zero_of_mul hNeA))
/-- 按定义，将applyMaps化为积 -/
theorem prod28 {X:V → Type} (A: ∀ v,X v → Y v → ℚ) (T:(∀ v,Y v) → ℚ) (x: ∀ v,X v) (y₀: ∀ v,Y v)
    (h: ∀ y,(∀ v,A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    applyMaps A T x = (∏ v,A v (x v) (y₀ v))*T y₀:= by
  rw [sum57 A T x (fun _:Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(),(h y hA hT).symm⟩,
    Fintype.sum_unique]
/-- 逐点核对applyMaps的等式 -/
theorem sumIdGt {X:V → Type} (A: ∀ v,X v → Z v → ℚ) {U:(∀ v,Z v) → ℚ} (e: ∀ v,Y v → Z v)
    (he: ∀ v,Function.Injective (e v)) (h0: ∀ z,U z ≠ 0 → ∀ v,z v ∈ Set.range (e v)) :
    applyMaps A U = applyMaps (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v):= by
  funext x
  refine sum57 A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y,funext hy⟩
omit [(v:V) → Fintype (X v)] in
/-- 反证，将applyMaps化为积 -/
theorem prod8 [∀ v,DecidableEq (Y v)] (a: ∀ v,X v → ℚ) (g: ∀ v,X v → Y v) (T:(∀ v,Y v) → ℚ) (x) :
    applyMaps (fun v x y => if y = g v x then a v x else 0) T x = (∏ v,a v (x v))*T fun v => g v (x v):= by
  rw [prod28 _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra hNeA
    exact hy v (ite_eq_right hNeA)
omit [(v:V) → Fintype (X v)] in
/-- 用基数控制绝对值 -/
theorem cardHterm {A: ∀ v,X v → Y v → ℚ} {T:(∀ v,Y v) → ℚ} {a:V → ℝ} {t:ℝ}
    (hA: ∀ v x y, |(A v x y:ℝ)| ≤ a v) (hT: ∀ y, |(T y:ℝ)| ≤ t) (x) :
    |(applyMaps A T x:ℝ)| ≤ (∏ v,a v*Fintype.card (Y v))*t:= by
  have htermA: ∀ y: ∀ v,Y v, |(∏ v,(A v (x v) (y v):ℝ))*T y| ≤ (∏ v,a v)*t:= fun y => by
    have hprodA: ∏ v, |(A v (x v) (y v):ℝ)| ≤ ∏ v,a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul,abs_prod]
    exact mul_le_mul hprodA (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans hprodA)
  calc |(applyMaps A T x:ℝ)| = |∑ y: ∀ v,Y v,(∏ v,(A v (x v) (y v):ℝ))*T y| := by
        simp only [applyMaps,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod]
    _ ≤ ∑ _y: ∀ v,Y v,(∏ v,a v)*t:= (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => htermA y)
    _ = (∏ v,a v*Fintype.card (Y v))*t:= by
        rw [sum_const,card_univ,Fintype.card_pi,nsmul_eq_mul,Nat.cast_prod,prod_mul_distrib]
        ring
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 按定义，把tensPow n T化为intA -/
theorem intId4 (n:ℕ) (T:(∀ v,X v) → ℚ):tensPow n T = intA (X:= fun _:Fin n => X) fun _ => T:= rfl
end APF
end

/- P.M22871 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
/-- 用求和定义sumSm -/
def sumSm {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} (T: ∀ i,(∀ v,X i v) → ℚ)
    (z: ∀ v,Σ i,X i v):ℚ :=
  ∑ i,if h: ∀ v,(z v).1 = i then T i fun v => h v ▸ (z v).2 else 0
variable {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type}
/-- 按条件分段定义sigma3 -/
def sigma3 (T: ∀ i,(∀ v,W i v) → ℚ) (i:ι) (z: ∀ v,Σ i,W i v):ℚ :=
  if h: ∀ v,(z v).1 = i then T i fun v => h v ▸ (z v).2 else 0
omit [DecidableEq V] in
/-- 逐点得sumSm T=∑i,sigma3 T i -/
theorem sum60 (T: ∀ i,(∀ v,W i v) → ℚ):sumSm T = ∑ i,sigma3 T i:= by
  funext z
  simp only [sumSm,sigma3,Finset.sum_apply]
omit [DecidableEq V] [Fintype ι] in
/-- 按定义，将sigma3值化为T i x -/
theorem diteEqLeftGt (T: ∀ i,(∀ v,W i v) → ℚ) (i:ι) (x: ∀ v,W i v) :
    sigma3 T i (fun v => ⟨i,x v⟩) = T i x :=
  dite_eq_left fun _ => rfl
omit [DecidableEq V] [Fintype ι] in
/-- 反证得(z v).1=i -/
theorem iId8 {T: ∀ i,(∀ v,W i v) → ℚ} {i:ι} {z: ∀ v,Σ i,W i v} (h:sigma3 T i z ≠ 0) (v:V) :
    (z v).1 = i:= by
  by_contra hvAux
  exact h (dite_eq_right fun hallAux => hvAux (hallAux v))
omit [DecidableEq V] [Fintype ι] in
/-- 按定义证z v属于值域 -/
theorem rangeMem3 {T: ∀ i,(∀ v,W i v) → ℚ} {i:ι} {z: ∀ v,Σ i,W i v} (h:sigma3 T i z ≠ 0)
    (v:V):z v ∈ Set.range (Sigma.mk (β:= fun i => W i v) i):= by
  obtain rfl:= iId8 h v
  exact ⟨(z v).2,rfl⟩
omit [DecidableEq V] in
/-- 反证，将sumSm值化为T i x -/
theorem sumApplyGt [Nonempty V] (T: ∀ i,(∀ v,W i v) → ℚ) (i:ι) (x: ∀ v,W i v) :
    sumSm T (fun v => ⟨i,x v⟩) = T i x:= by
  rw [sum60,Finset.sum_apply,Fintype.sum_eq_single i,diteEqLeftGt]
  intro j hj
  by_contra hNeA
  exact hj (iId8 hNeA (Classical.arbitrary V)).symm
omit [DecidableEq V] in
/-- 选取i实现z等式 -/
theorem exSumApply {T: ∀ i,(∀ v,W i v) → ℚ} {z: ∀ v,Σ i,W i v} (h:sumSm T z ≠ 0) :
    ∃ (i:ι) (x: ∀ v,W i v),z = fun v => ⟨i,x v⟩:= by
  rw [sum60,Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩:= exists_ne_zero_of_sum_ne_zero h
  choose x hx using rangeMem3 hi
  exact ⟨i,x,funext fun v => (hx v).symm⟩
omit [(v:V) → Fintype (X v)] in
/-- 逐项，将applyMaps展开为求和 -/
theorem sum127 [∀ i v,Fintype (W i v)] (A: ∀ v,X v → (Σ i,W i v) → ℚ) (T: ∀ i,(∀ v,W i v) → ℚ) :
    applyMaps A (sumSm T) = ∑ i,applyMaps (fun v x y => A v x ⟨i,y⟩) (T i):= by
  classical
  rw [sum60,sum29]
  refine sum_congr rfl fun i _ => ?_
  rw [sumIdGt A (fun v => Sigma.mk (β:= fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => rangeMem3]
  simp only [diteEqLeftGt]
end APF
end

/- P.M03059 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (Y v)] [∀ v,Fintype (Z v)]
  {R:Subring ℚ}
/-- 要求存在A满足各项条件 -/
def Protected3 (R:Subring ℚ) (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ A: ∀ v,X v → Y v → ℚ,(∀ v x y,A v x y ∈ R) ∧ S = applyMaps A T
/-- 推出RatTens S T↔Protected3⊤S T -/
theorem topIff4 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}:RatTens S T ↔ Protected3 ⊤ S T :=
  ⟨fun ⟨A,hA⟩ => ⟨A,fun _ _ _ => Subring.mem_top _,funext hA⟩,fun ⟨A,_,hA⟩ => ⟨A,congrFun hA⟩⟩
/-- 逐点得MaxH S T↔Protected3⊥S T -/
theorem botIff2 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}:MaxH S T ↔ Protected3 ⊥ S T:= by
  refine ⟨fun ⟨A,hA⟩ => ⟨_,fun _ _ _ => intCast_mem _ _,funext hA⟩,fun ⟨A,hZImpl,hA⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (hZImpl v x y)
  exact ⟨B,fun x => by simp only [hB,hA]⟩
omit [Fintype V] [DecidableEq V] in
/-- 用量化式刻画Integral T -/
theorem intIffSr {T:(∀ v,X v) → ℚ}:Integral T ↔ ∀ x,T x ∈ (⊥ : Subring ℚ):= by
  simp only [Integral,Subring.mem_bot,eq_comm]
/-- 分段式属于R -/
theorem rMem3 {p:Prop} [Decidable p] {a b:ℚ} (ha:a ∈ R) (hb:b ∈ R):(if p then a else b) ∈ R:= by
  split_ifs <;> assumption
namespace Protected3
variable [∀ v,Fintype (X v)]
omit [(v:V) → Fintype (X v)] in
/-- 按定义得Protected3 R S U -/
protected theorem trans {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} (h:Protected3 R S T)
    (h':Protected3 R T U):Protected3 R S U:= by
  obtain ⟨A,hA,rfl⟩:= h
  obtain ⟨B,hB,rfl⟩:= h'
  exact ⟨_,fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z),sum153 A B U⟩
omit [(v:V) → Fintype (X v)] in
/-- 逐点得Protected3 R S T -/
protected theorem midFldGt {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (a: ∀ v,X v → ℚ) (ha: ∀ v x,a v x ∈ R)
    (g: ∀ v,X v → Y v) (h: ∀ x,S x = (∏ v,a v (x v))*T fun v => g v (x v)):Protected3 R S T:= by
  classical
  exact ⟨_,fun v x y => rMem3 (ha v x) (zero_mem R),funext fun x => (h x).trans (prod8 a g T x).symm⟩
omit [(v:V) → Fintype (X v)] in
/-- 改写得Protected3 R S T -/
theorem sub' {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (g: ∀ v,X v → Y v)
    (h: ∀ x,S x = T fun v => g v (x v)):Protected3 R S T :=
  Protected3.midFldGt (fun _ _ => 1) (fun _ _ => one_mem R) g fun x => by rw [h,prod_const_one,one_mul]
/-- 逐点得Protected3 R S T -/
theorem castEqLast {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (e: ∀ v,Y v → X v)
    (he: ∀ v,Function.Injective (e v)) (h: ∀ y,S (fun v => e v (y v)) = T y)
    (h0: ∀ x,S x ≠ 0 → ∀ v,x v ∈ Set.range (e v)):Protected3 R S T:= by
  obtain ⟨A,hA,hS⟩:Protected3 R S S:= sub' (fun _ x => x) fun _ => rfl
  refine ⟨fun v x y => A v x (e v y),fun v x y => hA v x _, ?_⟩
  rw [← funext h, ← sumIdGt A e he h0, ← hS]
omit [(v:V) → Fintype (X v)] in
/-- 按定义传递Protected3条件 -/
protected theorem kronMapEqTr {X' Y':V → Type} [∀ v,Fintype (Y' v)] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ} (h:Protected3 R S T) (h':Protected3 R S' T') :
    Protected3 R (tensKron S S') (tensKron T T'):= by
  obtain ⟨A,hA,rfl⟩:= h
  obtain ⟨B,hB,rfl⟩:= h'
  exact ⟨_,fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2),mul188 A B T T'⟩
/-- 推出Protected3 R (intA S) (intA T) -/
protected theorem intA {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v,Fintype (Y i v)]
    {S: ∀ i,(∀ v,X i v) → ℚ} {T: ∀ i,(∀ v,Y i v) → ℚ} (h: ∀ i,Protected3 R (S i) (T i)) :
    Protected3 R (intA S) (intA T):= by
  choose A hA hS using h
  refine ⟨fun v x y => ∏ i,A i v (x i) (y i),fun v x y => prod_mem fun i _ => hA i v (x i) (y i), ?_⟩
  rw [← int8, ← funext hS]
omit [(v:V) → Fintype (X v)] in
/-- 逐项传递Protected3条件 -/
protected theorem push [Fintype V'] [DecidableEq V'] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:Protected3 R S T)
    (f:V → V'):Protected3 R (push f S) (push f T):= by
  classical
  obtain ⟨A,hA,rfl⟩:= h
  by_cases hT:T = 0
  · subst hT
    refine ⟨fun _ _ _ => 0,fun _ _ _ => zero_mem R, ?_⟩
    rw [valEqZero171]
    exact (valEqZero171 (X:= fun _:V' => ∀ v,X v) (Y:= fun _:V' => ∀ v,Y v) _).symm
  obtain ⟨y₀, -⟩:= Function.ne_iff.1 hT
  refine ⟨fun v' x y => ∏ v,if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => rMem3 (hA _ _ _) (rMem3 (one_mem R) (zero_mem R)),
    funext fun x => ?_⟩
  rw [sum57 _ _ x (fun (y: ∀ v,Y v) v' v => if f v = v' then y v else y₀ v)]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    congr 1
    · refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [hv'.symm]]
      simp
    · simp [push]
  · intro y y' hy
    funext v
    simpa using congrFun (congrFun hy (f v)) v
  · intro z hz _
    refine ⟨fun v => z (f v) v,funext fun v' => funext fun v => ?_⟩
    have hvAux:= prod_ne_zero_iff.1 (hz v') v (mem_univ v)
    by_cases hf:f v = v'
    · simp [hf]
    · simp only [hf,ite_false,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hvAux ⊢
      exact hvAux.symm
omit [(v:V) → Fintype (X v)] in
/-- 按定义得S x∈R -/
theorem zModIff {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:Protected3 R S T) (hT: ∀ y,T y ∈ R) (x):S x ∈ R:= by
  obtain ⟨A,hA,rfl⟩:= h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA v _ _) (hT y)
omit [(v:V) → Fintype (X v)] in
/-- 逐项证求和保持Protected3 -/
theorem orderDualA {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type} [∀ i v,Fintype (W i v)]
    {S:ι → (∀ v,X v) → ℚ} {T: ∀ i,(∀ v,W i v) → ℚ} (h: ∀ i,Protected3 R (S i) (T i)) :
    Protected3 R (∑ i,S i) (sumSm T):= by
  choose A hA hS using h
  refine ⟨fun v x z => A z.1 v x z.2,fun v x z => hA _ _ _ _, ?_⟩
  rw [sum127]
  exact sum_congr rfl fun i _ => hS i
/-- 用hz推出Protected3 -/
theorem univSub [Nonempty V] {ι:Type} [Fintype ι] [DecidableEq ι] (T:(∀ v,Y v) → ℚ) :
    Protected3 R (sumSm (X:= fun _:ι => Y) fun _ => T) (APF.tensKron (eqTens (A:= ι) univ) T):= by
  refine sub' (fun _ z => (z.1,z.2)) fun z => ?_
  by_cases hz: ∀ u v,(z u).1 = (z v).1
  · obtain ⟨o⟩:= ‹Nonempty V›
    have:z = fun v => ⟨(z o).1,(z v).2⟩:= funext fun v => by rw [hz o v]
    rw [this,sumApplyGt]
    simp [tensKron,eqTens]
  · have h0:sumSm (X:= fun _:ι => Y) (fun _ => T) z = 0:= by
      by_contra hNeA
      obtain ⟨i,x,rfl⟩:= exSumApply hNeA
      exact hz fun _ _ => rfl
    simp [h0,tensKron,eqTens,hz]
omit [(v:V) → Fintype (X v)] in
/-- 求和保持Protected3 -/
protected theorem mprA [Nonempty V] {ι:Type} [Fintype ι] [DecidableEq ι] {S:ι → (∀ v,X v) → ℚ}
    {T:(∀ v,Y v) → ℚ} (h: ∀ i,Protected3 R (S i) T):Protected3 R (∑ i,S i) (APF.tensKron (eqTens (A:= ι) univ) T) :=
  (orderDualA (W:= fun _:ι => Y) h).trans (univSub T)
/-- 构造Protected3所需见证 -/
theorem sumGt2 {A:Type} [Fintype A] (u:V) (a:X u → A → ℚ) (ha: ∀ x t,a x t ∈ R) (G:A → (∀ v,X v) → ℚ) :
    Protected3 R (fun z => ∑ t,a (z u) t*G t z) (comap2 u G):= by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have:IsEmpty (∀ v,X v × A):= ⟨fun z => hA.elim (z u).2⟩
    exact ⟨fun _ _ _ => 0,fun _ _ _ => zero_mem R,funext fun x => by simp [applyMaps]⟩
  refine ⟨fun v x y => if y.1 = x then (if h:v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0) else 0,
    fun v x y => rMem3 ?_ (zero_mem R),funext fun x => ?_⟩
  · split_ifs
    exacts [ha _ _,one_mem R,zero_mem R]
  rw [sum57 _ _ x (fun (t:A) v => (x v,if v = u then t else t₀))]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v hvAux => by simp [hvAux]]
    simp [comap2]
  · intro t t' h
    simpa using congrFun h u
  · intro y hy _
    refine ⟨(y u).2,funext fun v => ?_⟩
    have hvAux:= hy v
    by_cases hu:v = u
    · subst hu
      ext <;> simp_all
    · ext <;> simp_all
end Protected3
end APF
end

/- P.M38461 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
/-- 使comap2 q G与applyMaps相等 -/
theorem comap12 [∀ v,DecidableEq (X v)] {A:Type} [Fintype A] [DecidableEq A] (u q:V) (h:u ≠ q)
    (a₀:A): ∃ B: ∀ v,X v × A → (X v × A) × A → Bool,
      (∀ v,v ≠ u → v ≠ q → ∀ a b,B v a b = decide (b = ((a.1,a₀),a₀))) ∧
      ∀ G:A → (∀ v,X v) → ℚ,
        comap2 q G = applyMaps (fun v a b => if B v a b then 1 else 0) (tensKron (comap2 u G) (eqTens (A:= A) {u,q})):= by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀),fun v hu hq a b => ?_,fun G => funext fun z => ?_⟩
  · simp [hu,hq,Prod.ext_iff,and_assoc]
  rw [prod28 _ _ z fun v =>
    (((z v).1,if v = u then (z q).2 else a₀),if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one,one_mul]
    · simp [tensKron,comap2,eqTens]
    · intro v _
      by_cases hu:v = u
      · simp [hu]
      · by_cases hq:v = q
        · subst hq
          simp [hu]
        · simp [hu,hq]
  · intro w hw hNeA
    have hShift2:(w u).2 = (w q).2:= by
      by_contra hc
      exact hNeA (by simp [tensKron,eqTens,hc])
    have hq:(w q).2 = (z q).2:= by
      have:= hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have hvAux:= hw v
    by_cases hu:v = u
    · subst hu
      simp at hvAux
      simp [Prod.ext_iff,hvAux.1,hvAux.2,hShift2,hq]
    · by_cases hq':v = q
      · subst hq'
        simp [hu] at hvAux
        simp [Prod.ext_iff,hu,hvAux]
      · simp [hu,hq'] at hvAux
        simp [Prod.ext_iff,hu,hq',hvAux]
end APF
end

/- P.M22201 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有RatTens S T -/
theorem MaxH.rkBd {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:MaxH S T):RatTens S T :=
  let ⟨_,hA⟩:= h; ⟨_,hA⟩
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有MaxH S U -/
protected theorem MaxH.trans {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} (h:MaxH S T)
    (h':MaxH T U):MaxH S U :=
  botIff2.2 ((botIff2.1 h).trans (botIff2.1 h'))
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有MaxH S T -/
protected theorem MaxH.midFldGt {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (a: ∀ v,X v → ℤ) (g: ∀ v,X v → Y v)
    (h: ∀ x,S x = (∏ v,(a v (x v):ℚ))*T fun v => g v (x v)):MaxH S T :=
  botIff2.2 (Protected3.midFldGt _ (fun _ _ => intCast_mem _ _) g h)
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有MaxH S T -/
theorem MaxH.sub' {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (g: ∀ v,X v → Y v)
    (h: ∀ x,S x = T fun v => g v (x v)):MaxH S T :=
  botIff2.2 (Protected3.sub' g h)
/-- 张量赋值中有MaxH S T -/
theorem MaxH.castEqLast {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (e: ∀ v,Y v → X v)
    (he: ∀ v,Function.Injective (e v)) (h: ∀ y,S (fun v => e v (y v)) = T y)
    (h0: ∀ x,S x ≠ 0 → ∀ v,x v ∈ Set.range (e v)):MaxH S T :=
  botIff2.2 (Protected3.castEqLast e he h h0)
/-- 按定义得MaxH S S -/
protected theorem MaxH.reflA (S:(∀ v,X v) → ℚ):MaxH S S:= MaxH.sub' (fun _ x => x) fun _ => rfl
omit [(v:V) → Fintype (X v)] in
/-- 验证tensKron满足MaxH -/
protected theorem MaxH.kronMapEqTr {X' Y':V → Type} [∀ v,Fintype (Y' v)] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ} (h:MaxH S T) (h':MaxH S' T') :
    MaxH (tensKron S S') (tensKron T T') :=
  botIff2.2 ((botIff2.1 h).kronMapEqTr (botIff2.1 h'))
/-- 推出MaxH (intA S) (intA T) -/
protected theorem MaxH.intA {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v,Fintype (Y i v)]
    {S: ∀ i,(∀ v,X i v) → ℚ} {T: ∀ i,(∀ v,Y i v) → ℚ} (h: ∀ i,MaxH (S i) (T i)) :
    MaxH (intA S) (intA T) :=
  botIff2.2 (Protected3.intA fun i => botIff2.1 (h i))
omit [(v:V) → Fintype (X v)] in
/-- 验证tensPow满足MaxH -/
protected theorem MaxH.rkEqSm {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:MaxH S T) (n:ℕ):MaxH (tensPow n S) (tensPow n T) :=
  MaxH.intA (X:= fun _:Fin n => X) (Y:= fun _:Fin n => Y) fun _ => h
omit [(v:V) → Fintype (X v)] in
/-- 推出MaxH (push f S) (push f T) -/
protected theorem MaxH.push [Fintype V'] [DecidableEq V'] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:MaxH S T)
    (f:V → V'):MaxH (push f S) (push f T) :=
  botIff2.2 ((botIff2.1 h).push f)
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有Integral S -/
theorem MaxH.valLeMul {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:MaxH S T) (hT:Integral T) :
    Integral S :=
  intIffSr.2 ((botIff2.1 h).zModIff (intIffSr.1 hT))
omit [(v:V) → Fintype (X v)] in
/-- 求和保持MaxH -/
protected theorem MaxH.mprA [Nonempty V] {ι:Type} [Fintype ι] [DecidableEq ι] {S:ι → (∀ v,X v) → ℚ}
    {T:(∀ v,Y v) → ℚ} (h: ∀ i,MaxH (S i) T) :
    MaxH (∑ i,S i) (APF.tensKron (eqTens (A:= ι) univ) T) :=
  botIff2.2 (Protected3.mprA fun i => botIff2.1 (h i))
/-- 验证张量赋值的MaxH -/
theorem MaxH.sumGt2 {A:Type} [Fintype A] (u:V) (a:X u → A → ℤ) (G:A → (∀ v,X v) → ℚ) :
    MaxH (fun z => ∑ t,(a (z u) t:ℚ)*G t z) (comap2 u G) :=
  botIff2.2 (Protected3.sumGt2 u (fun x t => (a x t:ℚ)) (fun _ _ => intCast_mem _ _) G)
/-- 选取q控制0 -/
private theorem oneLeLog10 {ι:Type} [Fintype ι] (f:ι → ℚ) :
    ∃ q:ℕ,0 < q ∧ ∀ i,(q:ℚ)*f i ∈ (⊥ : Subring ℚ):= by
  refine ⟨∏ i,(f i).den,prod_pos fun i _ => (f i).den_pos,fun i => ?_⟩
  obtain ⟨k,hk⟩:= dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有RatTens S U -/
protected theorem RatTens.trans {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} (h:RatTens S T)
    (h':RatTens T U):RatTens S U :=
  topIff4.2 ((topIff4.1 h).trans (topIff4.1 h'))
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有RatTens S T -/
protected theorem RatTens.midFldGt {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (a: ∀ v,X v → ℚ) (g: ∀ v,X v → Y v)
    (h: ∀ x,S x = (∏ v,a v (x v))*T fun v => g v (x v)):RatTens S T :=
  topIff4.2 (Protected3.midFldGt a (fun _ _ => Subring.mem_top _) g h)
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有RatTens S T -/
theorem RatTens.sub' {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (g: ∀ v,X v → Y v)
    (h: ∀ x,S x = T fun v => g v (x v)):RatTens S T:= (MaxH.sub' g h).rkBd
/-- 张量赋值中有RatTens S S -/
protected theorem RatTens.reflA (S:(∀ v,X v) → ℚ):RatTens S S:= (MaxH.reflA S).rkBd
omit [(v:V) → Fintype (X v)] in
/-- 验证tensKron满足RatTens -/
protected theorem RatTens.kronMapEqTr {X' Y':V → Type} [∀ v,Fintype (Y' v)] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ} (h:RatTens S T) (h':RatTens S' T'):RatTens (tensKron S S') (tensKron T T') :=
  topIff4.2 ((topIff4.1 h).kronMapEqTr (topIff4.1 h'))
/-- 推出RatTens (intA S) (intA T) -/
protected theorem RatTens.intA {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v,Fintype (Y i v)]
    {S: ∀ i,(∀ v,X i v) → ℚ} {T: ∀ i,(∀ v,Y i v) → ℚ} (h: ∀ i,RatTens (S i) (T i)) :
    RatTens (intA S) (intA T) :=
  topIff4.2 (Protected3.intA fun i => topIff4.1 (h i))
omit [(v:V) → Fintype (X v)] in
/-- 验证tensPow满足RatTens -/
protected theorem RatTens.rkEqSm {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:RatTens S T) (n:ℕ):RatTens (tensPow n S) (tensPow n T) :=
  RatTens.intA (X:= fun _:Fin n => X) (Y:= fun _:Fin n => Y) fun _ => h
omit [(v:V) → Fintype (X v)] in
/-- 推出RatTens (push f S) (push f T) -/
protected theorem RatTens.push [Fintype V'] [DecidableEq V'] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:RatTens S T)
    (f:V → V'):RatTens (push f S) (push f T) :=
  topIff4.2 ((topIff4.1 h).push f)
omit [(v:V) → Fintype (X v)] in
/-- 求和保持RatTens -/
protected theorem RatTens.mprA [Nonempty V] {ι:Type} [Fintype ι] [DecidableEq ι] {S:ι → (∀ v,X v) → ℚ}
    {T:(∀ v,Y v) → ℚ} (h: ∀ i,RatTens (S i) T) :
    RatTens (∑ i,S i) (APF.tensKron (eqTens (A:= ι) univ) T) :=
  topIff4.2 (Protected3.mprA fun i => topIff4.1 (h i))
/-- 验证张量赋值的RatTens -/
theorem RatTens.sumGt2 {A:Type} [Fintype A] (u:V) (a:X u → A → ℚ) (G:A → (∀ v,X v) → ℚ) :
    RatTens (fun z => ∑ t,a (z u) t*G t z) (comap2 u G) :=
  topIff4.2 (Protected3.sumGt2 u a (fun _ _ => Subring.mem_top _) G)
/-- 化简得RatTens (c•T) T -/
protected theorem RatTens.smul [Nonempty V] (c:ℚ) (T:(∀ v,X v) → ℚ):RatTens (c • T) T:= by
  obtain ⟨o⟩:= ‹Nonempty V›
  exact RatTens.midFldGt (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp
omit [(v:V) → Fintype (X v)] in
/-- 逐点证T非零 -/
theorem RatTens.lamNeZero {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:RatTens S T) (hS:S ≠ 0):T ≠ 0:= by
  rintro rfl
  obtain ⟨A,hA⟩:= h
  exact hS ((funext hA).trans (valEqZero171 A))
omit [(v:V) → Fintype (X v)] in
/-- 用trans推出RatTens -/
theorem RatTens.prodGt7 [Nonempty V] (a: ∀ v,X v → ℚ) {T:(∀ v,Y v) → ℚ} (hT:T ≠ 0) :
    RatTens (fun x: ∀ v,X v => ∏ v,a v (x v)) T:= by
  obtain ⟨y₀,hy₀⟩:= Function.ne_iff.1 hT
  have h:RatTens (fun x: ∀ v,X v => ∏ v,a v (x v)) ((T y₀)⁻¹ • T) :=
    RatTens.midFldGt a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hy₀,mul_one]
  exact h.trans (RatTens.smul _ T)
/-- 构造RatTens所需见证 -/
protected theorem RatTens.mvPE [Nonempty V] {A:Type} [Fintype A] [DecidableEq A] (T:(∀ v,X v) → ℚ) (e:A → ∀ v,X v)
    (h: ∀ x,T x ≠ 0 → x ∈ Set.range e):RatTens T (eqTens (A:= A) (univ:Finset V)):= by
  classical
  let one:(V → Unit) → ℚ:= fun _ => 1
  let c:A → ℚ:= fun a => T (e a) / #{b | e b = e a}
  let S:A → (∀ v,X v) → ℚ:= fun a => c a • fun x => ∏ v,if x v = e a v then 1 else 0
  have hS: ∀ a,RatTens (S a) one:= fun a =>
    (RatTens.smul _ _).trans (RatTens.prodGt7 (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT:T = ∑ a,S a:= funext fun x => by
    have htermA: ∀ a,S a x = if e a = x then T x / #{b | e b = x} else 0:= fun a => by
      by_cases ha:e a = x
      · simp [S,c,ha]
      · obtain ⟨v,hvAux⟩:= Function.ne_iff.1 ha
        simp only [S,Pi.smul_apply,smul_eq_mul,ha,ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right hvAux.symm),mul_zero]
    rw [Finset.sum_apply,sum_congr rfl fun a _ => htermA a, ← sum_filter,sum_const,nsmul_eq_mul]
    by_cases hx:T x = 0
    · simp [hx]
    obtain ⟨a,ha⟩:= h x hx
    have hcard:(#{b | e b = x}:ℚ) ≠ 0:= Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a,by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (RatTens.mprA hS).trans (RatTens.sub' (fun _ z => z.1) fun z => mul_one _)
/-- 选取q控制0 -/
theorem RatTens.cardPos6 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (h:RatTens S T) :
    ∃ q:ℕ,0 < q ∧ MaxH ((q:ℚ)^Fintype.card V • S) T:= by
  obtain ⟨A,hA⟩:= h
  obtain ⟨q,hq,hZImpl⟩:= oneLeLog10 fun i:Σ v,X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q,hq,botIff2.2 ⟨fun v x y => q*A v x y,fun v x y => hZImpl ⟨v,x,y⟩,funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul,hA,applyMaps,prod_mul_distrib,prod_const,card_univ,mul_sum,mul_assoc]
omit [Fintype V] [DecidableEq V] in
/-- 张量赋值中有eqTens S z=1 -/
private theorem one279 {A:Type} [DecidableEq A] {S:Finset V} {z:V → A}
    (h: ∀ u ∈ S, ∀ v ∈ S,z u = z v):eqTens S z = 1 :=
  ite_eq_left h
omit [Fintype V] [DecidableEq V] in
/-- 张量赋值中有eqTens S z=0 -/
private theorem valEqZero1107 {A:Type} [DecidableEq A] {S:Finset V} {z:V → A}
    (h: ¬∀ u ∈ S, ∀ v ∈ S,z u = z v):eqTens S z = 0 :=
  ite_eq_right h
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] [(v:V) → Fintype (Y v)] in
/-- 张量赋值中tensKron S T非零 -/
theorem valNeZero9 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (hS:S ≠ 0) (hT:T ≠ 0):tensKron S T ≠ 0:= by
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hS
  obtain ⟨y,hy⟩:= Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v,y v),mul_ne_zero hx hy⟩
omit [Fintype V] [DecidableEq V] in
/-- 张量赋值中intA T非零 -/
theorem intNeZero {ι:Type} [Fintype ι] {X:ι → V → Type} {T: ∀ i,(∀ v,X i v) → ℚ} (h: ∀ i,T i ≠ 0) :
    intA T ≠ 0:= by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v,prod_ne_zero_iff.2 fun i _ => hx i⟩
omit [(v:V) → Fintype (X v)] in
omit [Fintype V] [DecidableEq V] in
/-- 张量赋值中tensPow n T非零 -/
theorem valNeZero8 {T:(∀ v,X v) → ℚ} (hT:T ≠ 0) (n:ℕ):tensPow n T ≠ 0 :=
  intNeZero (X:= fun _:Fin n => X) fun _ => hT
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 张量赋值中push f T非零 -/
theorem pushNeZero {T:(∀ v,X v) → ℚ} (hT:T ≠ 0) (f:V → V'):push f T ≠ 0:= by
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x,hx⟩
omit [Fintype V] [DecidableEq V] in
/-- 化简证eqTens非零 -/
theorem neIffArbitrary {A:Type} [DecidableEq A] [Nonempty A] (S:Finset V):eqTens (A:= A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A,by simp [eqTens]⟩
omit [(v:V) → Fintype (X v)] [(v:V) → Fintype (Y v)] in
omit [Fintype V] [DecidableEq V] in
/-- 推出Integral (tensKron S T) -/
protected theorem Integral.kronMapEqTr {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (hS:Integral S) (hT:Integral T) :
    Integral (tensKron S T) :=
  intIffSr.2 fun _ => mul_mem (intIffSr.1 hS _) (intIffSr.1 hT _)
omit [Fintype V] [DecidableEq V] in
/-- 推出Integral (intA T) -/
protected theorem Integral.intA {ι:Type} [Fintype ι] {X:ι → V → Type} {T: ∀ i,(∀ v,X i v) → ℚ}
    (h: ∀ i,Integral (T i)):Integral (intA T) :=
  intIffSr.2 fun _ => prod_mem fun i _ => intIffSr.1 (h i) _
omit [(v:V) → Fintype (X v)] in
omit [Fintype V] [DecidableEq V] in
/-- 推出Integral (tensPow n T) -/
protected theorem Integral.rkEqSm {T:(∀ v,X v) → ℚ} (hT:Integral T) (n:ℕ):Integral (tensPow n T) :=
  Integral.intA (X:= fun _:Fin n => X) fun _ => hT
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 推出Integral (push f T) -/
protected theorem Integral.push {T:(∀ v,X v) → ℚ} (hT:Integral T) (f:V → V'):Integral (push f T) :=
  fun _ => hT _
/-- 分类验证Integral -/
theorem intAux2 {A:Type} [DecidableEq A] (S:Finset V):Integral (eqTens (A:= A) S):= by
  refine intIffSr.2 fun z => ?_
  unfold eqTens
  split_ifs
  exacts [one_mem _,zero_mem _]
/-- 选取q控制0 -/
theorem cNeAbs (T:(∀ v,X v) → ℚ): ∃ q:ℕ,0 < q ∧ Integral ((q:ℚ) • T) :=
  let ⟨q,hq,hZImpl⟩:= oneLeLog10 T
  ⟨q,hq,intIffSr.2 hZImpl⟩
/-- 要求MaxH S T∧MaxH T S -/
def ProtectedH (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop:= MaxH S T ∧ MaxH T S
/-- 化简得ProtectedH S T -/
theorem ProtectedH.ofisomorphic {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (e: ∀ v,X v ≃ Y v)
    (h: ∀ x,S x = T fun v => e v (x v)):ProtectedH S T :=
  ⟨MaxH.sub' (fun v => e v) h,MaxH.sub' (fun v => (e v).symm) fun y => by simp only [h,Equiv.apply_symm_apply]⟩
/-- 验证张量赋值的ProtectedH -/
theorem ofIsomorphicEquiv5 (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):ProtectedH (tensKron S T) (tensKron T S) :=
  ProtectedH.ofisomorphic (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _
/-- 验证张量赋值的ProtectedH -/
theorem ofIsomorphicEquiv4 (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (U:(∀ v,Z v) → ℚ) :
    ProtectedH (tensKron (tensKron S T) U) (tensKron S (tensKron T U)) :=
  ProtectedH.ofisomorphic (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _
/-- 验证张量赋值的ProtectedH -/
theorem singleEqMul (T:(∀ v,X v) → ℚ) (m n:ℕ):ProtectedH (tensPow (m+n) T) (tensKron (tensPow m T) (tensPow n T)) :=
  ProtectedH.ofisomorphic (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _
/-- 改写证换指标验证ProtectedH -/
theorem ofIsomorphicEquiv (T:(∀ v,X v) → ℚ) (m n:ℕ):ProtectedH (tensPow (m*n) T) (tensPow m (tensPow n T)):= by
  refine ProtectedH.ofisomorphic
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [tensPow, ← finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
  rfl
/-- 推出ProtectedH (tensPow 1 T) T -/
theorem single10 (T:(∀ v,X v) → ℚ):ProtectedH (tensPow 1 T) T :=
  ProtectedH.ofisomorphic (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _
/-- 验证张量赋值的ProtectedH -/
theorem ofIsomorphicEquiv2 (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ) (n:ℕ) :
    ProtectedH (tensPow n (tensKron S T)) (tensKron (tensPow n S) (tensPow n T)) :=
  ProtectedH.ofisomorphic (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib
/-- 构造MaxH所需见证 -/
theorem embCardLe {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S:Finset V)
    (h:Fintype.card A ≤ Fintype.card B):MaxH (eqTens (A:= A) S) (eqTens (A:= B) S):= by
  obtain ⟨e⟩:= Function.Embedding.nonempty_of_card_le h
  refine MaxH.sub' (fun _ => e) fun z => ?_
  by_cases hz: ∀ u ∈ S, ∀ v ∈ S,z u = z v
  · rw [one279 hz,one279 fun u hu v hvAux => congrArg e (hz u hu v hvAux)]
  · rw [valEqZero1107 hz,valEqZero1107 fun h => hz fun u hu v hvAux => e.injective (h u hu v hvAux)]
/-- 化简验证ProtectedH -/
theorem ofIsomorphicEquiv6 {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S:Finset V) :
    ProtectedH (tensKron (eqTens (A:= A) S) (eqTens (A:= B) S)) (eqTens (A:= A × B) S) :=
  ProtectedH.ofisomorphic (fun _ => Equiv.refl _) fun z => by
    simp only [tensKron,eqTens,Equiv.refl_apply,Prod.ext_iff,forall_and,ite_zero_mul_ite_zero,mul_one]
/-- 用prod_eq_one推出ProtectedH -/
theorem ofIsomorphicEquiv3 {A:Type} [Fintype A] [DecidableEq A] (S:Finset V) (n:ℕ) :
    ProtectedH (tensPow n (eqTens (A:= A) S)) (eqTens (A:= Fin n → A) S):= by
  refine ProtectedH.ofisomorphic (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i,eqTens S (fun v => z v i) = eqTens S z
  by_cases hz: ∀ u ∈ S, ∀ v ∈ S,z u = z v
  · rw [one279 hz]
    exact prod_eq_one fun i _ => one279 fun u hu v hvAux => congrFun (hz u hu v hvAux) i
  · rw [valEqZero1107 hz]
    by_contra hNeA
    refine hz fun u hu v hvAux => funext fun i => ?_
    by_contra hi
    exact hNeA (prod_eq_zero (mem_univ i) (valEqZero1107 fun h => hi (h u hu v hvAux)))
section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type} [∀ i v,Fintype (W i v)]
/-- 推出MaxH (T i) (sumSm T) -/
theorem MaxH.sub44 [Nonempty V] (T: ∀ i,(∀ v,W i v) → ℚ) (i:ι):MaxH (T i) (sumSm T) :=
  MaxH.sub' (fun _ x => ⟨i,x⟩) fun x => (sumApplyGt T i x).symm
omit [(v:V) → Fintype (X v)] in
/-- 求和保持MaxH -/
theorem MaxH.orderDualA {S:ι → (∀ v,X v) → ℚ} {T: ∀ i,(∀ v,W i v) → ℚ} (h: ∀ i,MaxH (S i) (T i)) :
    MaxH (∑ i,S i) (APF.sumSm T) :=
  botIff2.2 (Protected3.orderDualA fun i => botIff2.1 (h i))
omit [(v:V) → Fintype (X v)] in
/-- 求和保持RatTens -/
theorem RatTens.orderDualA {S:ι → (∀ v,X v) → ℚ} {T: ∀ i,(∀ v,W i v) → ℚ} (h: ∀ i,RatTens (S i) (T i)) :
    RatTens (∑ i,S i) (APF.sumSm T) :=
  topIff4.2 (Protected3.orderDualA fun i => topIff4.1 (h i))
omit [(i:ι) → (v:V) → Fintype (W i v)] in
omit [DecidableEq V] in
/-- 分类得Integral (sumSm T) -/
protected theorem Integral.sumSm {T: ∀ i,(∀ v,W i v) → ℚ} (h: ∀ i,Integral (T i)):Integral (sumSm T):= by
  refine intIffSr.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [intIffSr.1 (h i) _,zero_mem _]
/-- 选取函数S满足MaxH -/
theorem sum58 (T: ∀ i,(∀ v,W i v) → ℚ) :
    ∃ S:ι → (∀ v,Σ i,W i v) → ℚ,sumSm T = ∑ i,S i ∧ ∀ i,MaxH (S i) (T i) :=
  ⟨sigma3 T,sum60 T,fun i => MaxH.castEqLast (fun v => Sigma.mk (β:= fun i => W i v) i)
    (fun _ => sigma_mk_injective) (diteEqLeftGt T i) fun _ => rangeMem3⟩
end
/-- 按条件分段定义logE -/
def logE {E:Type} [Fintype E] [DecidableEq E] (en:E → Bool → V) (A:E → Type) [∀ e,DecidableEq (A e)]
    (z:V → ∀ e,A e):ℚ :=
  if ∀ e,z (en e false) e = z (en e true) e then 1 else 0
/-- 用sub推出MaxH -/
theorem MaxH.comap43 {A:Type} [Fintype A] [DecidableEq A] (u q:V) (G:A → (∀ v,X v) → ℚ) :
    MaxH (comap2 q G) (APF.tensKron (comap2 u G) (eqTens (A:= A) {u,q})):= by
  classical
  by_cases h:u = q
  · subst h
    exact MaxH.sub' (fun _ x => (x,x.2)) fun z => by simp [tensKron,eqTens]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0,fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩:= comap12 (X:= X) u q h a₀
  exact botIff2.2 ⟨_,fun _ _ _ => rMem3 (one_mem _) (zero_mem _),hB G⟩
/-- 用hm推出MaxH -/
theorem MaxH.pushUpdate [Fintype V'] [DecidableEq V'] (T:(∀ v,X v) → ℚ) (f:V → V') (v:V) (q:V')
    (B:Finset (X v)) (hB: ∀ x,T x ≠ 0 → x v ∈ B) :
    MaxH (APF.push (Function.update f v q) T)
      (APF.tensKron (APF.push f T) (eqTens (A:= Fin B.card) {f v,q})):= by
  classical
  let e:Fin B.card → X v:= fun t => B.equivFin.symm t
  let G:Fin B.card → (V' → ∀ w,X w) → ℚ:= fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have flagA:MaxH (APF.push (Function.update f v q) T) (comap2 q G):= by
    have hsum:APF.push (Function.update f v q) T =
        fun z => ∑ t,((if e t = z q v then 1 else 0:ℤ):ℚ)*G t z:= funext fun z => by
      have hz:APF.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)):= by
        refine congrArg T (funext fun w => ?_)
        by_cases hw:w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm:z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_,hm⟩)]
        · simp [G,e]
        · intro t ht
          have:e t ≠ z q v:= fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have hNeA: ∀ t,e t ≠ z q v:= fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [hNeA,ite_false,Int.cast_zero,zero_mul,sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact MaxH.sumGt2 (X:= fun _:V' => ∀ w,X w) q (fun x t => if e t = x v then 1 else 0) G
  have hComapEq:MaxH (comap2 (f v) G) (APF.push f T):= by
    refine MaxH.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw:w = v
    · subst hw
      simp
    · simp [hw]
  exact flagA.trans ((MaxH.comap43 (f v) q G).trans (hComapEq.kronMapEqTr (MaxH.reflA _)))
section
variable {P:Type}
/-- 推出x.SuppLE x.logCard3 -/
theorem LabTens.univUniv (x:LabTens P):x.SuppLE x.logCard3 :=
  ⟨fun _ => univ,fun _ _ _ => mem_univ _,le_rfl⟩
/-- 张量赋值中有0≤N -/
theorem LabTens.SuppLE.valNonneg3 {x:LabTens P} {N:ℝ} (h:x.SuppLE N):0 ≤ N :=
  let ⟨_,_,hA⟩:= h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA
/-- 张量赋值中有x.SuppLE N' -/
theorem LabTens.SuppLE.mono {x:LabTens P} {N N':ℝ} (h:x.SuppLE N) (hN:N ≤ N'):x.SuppLE N' :=
  let ⟨A,hs,hA⟩:= h
  ⟨A,hs,hA.trans hN⟩
/-- 按定义证选A使和式不超N -/
theorem LabTens.SuppLE.algClosLePow {T:(∀ v,X v) → ℚ} {y:V → P} {N:ℝ} (h:(labT T y).SuppLE N) :
    ∃ A: ∀ v,Finset (X v), ∑ v,Real.log (A v).card ≤ N ∧ (∀ z,T z ≠ 0 → ∀ v,z v ∈ A v) ∧
      ProtectedH T fun z: ∀ v,A v => T fun v => z v:= by
  obtain ⟨A,hA,hN⟩:= h
  refine ⟨A,hN,hA,MaxH.castEqLast (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    MaxH.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v,hA x hx v⟩,rfl⟩
end
end APF
end

/- P.M76933 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
/-- 要求存在q满足有界条件 -/
def MaxCondL (H:ℝ) (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ q:ℕ,0 < q ∧ (q:ℝ) ≤ H ∧ MaxH ((q:ℚ) • S) T
variable {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} {H H':ℝ}
omit [(v:V) → Fintype (X v)] in
/-- 改写得MaxH (c•S) (c•T) -/
theorem MaxH.smulApply (h:MaxH S T) (c:ℚ):MaxH (c • S) (c • T):= by
  obtain ⟨A,hA⟩:= h
  exact ⟨A,fun x => by rw [smulEqMulEq,Pi.smul_apply,Pi.smul_apply,hA]⟩
/-- 构造MaxH所需见证 -/
theorem MaxH.applyCast [Nonempty V] (c:ℤ) (S:(∀ v,X v) → ℚ):MaxH ((c:ℚ) • S) S:= by
  obtain ⟨u⟩:= ‹Nonempty V›
  refine MaxH.midFldGt (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast:ℤ → ℚ),Finset.prod_ite_eq']
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有1≤H -/
theorem MaxCondL.logBd2 (h:MaxCondL H S T):1 ≤ H:= by
  obtain ⟨q,hq,hH, -⟩:= h
  exact (Nat.one_le_cast.2 hq).trans hH
omit [(v:V) → Fintype (X v)] in
/-- 化简得MaxCondL H S T -/
theorem MaxH.onePos (h:MaxH S T) (hH:1 ≤ H):MaxCondL H S T :=
  ⟨1,one_pos,by simpa using hH,by simpa using h⟩
/-- 化简得∃H,MaxCondL H S T -/
theorem RatTens.exCardPosCard [Nonempty V] (h:RatTens S T): ∃ H,MaxCondL H S T:= by
  obtain ⟨q,hq,h⟩:= h.cardPos6
  exact ⟨_,q^Fintype.card V,pow_pos hq _,le_rfl,by simpa using h⟩
omit [(v:V) → Fintype (X v)] in
/-- 张量赋值中有MaxCondL H' S T -/
theorem MaxCondL.mono (h:MaxCondL H S T) (hH:H ≤ H'):MaxCondL H' S T :=
  let ⟨q,hq,hMvPDvd,h⟩:= h
  ⟨q,hq,hMvPDvd.trans hH,h⟩
omit [(v:V) → Fintype (X v)] in
/-- 转换数域得MaxCondL (H*H') S U -/
protected theorem MaxCondL.trans (h:MaxCondL H S T) (h':MaxCondL H' T U):MaxCondL (H*H') S U:= by
  obtain ⟨q,hq,hMvPDvd,h⟩:= h
  obtain ⟨q',hq',hHq_9,h'⟩:= h'
  refine ⟨q*q',by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hMvPDvd hHq_9 (by positivity) ((Nat.cast_nonneg q).trans hMvPDvd)
  · have:= (h.smulApply q').trans h'
    rwa [smul_smul,mul_comm, ← Nat.cast_mul] at this
omit [(v:V) → Fintype (X v)] in
/-- 化简得MaxCondL H S U -/
theorem MaxCondL.leRfl5 (h:MaxCondL H S T) (h':MaxH T U):MaxCondL H S U:= by
  simpa using h.trans (h'.onePos le_rfl)
omit [(v:V) → Fintype (X v)] in
/-- 化简得MaxCondL H S U -/
theorem MaxH.leOneLeRightZeroLeOne (h:MaxH S T) (h':MaxCondL H T U):MaxCondL H S U:= by
  simpa using (h.onePos le_rfl).trans h'
omit [(v:V) → Fintype (X v)] in
/-- 用mul_le_mul推出MaxCondL -/
protected theorem MaxCondL.kronMapEqTr {X' Y':V → Type} [∀ v,Fintype (Y' v)] {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ}
    (h:MaxCondL H S T) (h':MaxCondL H' S' T'):MaxCondL (H*H') (tensKron S S') (tensKron T T'):= by
  obtain ⟨q,hq,hMvPDvd,h⟩:= h
  obtain ⟨q',hq',hHq_9,h'⟩:= h'
  refine ⟨q*q',by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hMvPDvd hHq_9 (by positivity) ((Nat.cast_nonneg q).trans hMvPDvd)
  · convert h.kronMapEqTr h' using 1
    funext z
    simp only [tensKron,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
/-- 逐点证连乘保持MaxCondL -/
protected theorem MaxCondL.intA {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v,Fintype (Y i v)]
    {S: ∀ i,(∀ v,X i v) → ℚ} {T: ∀ i,(∀ v,Y i v) → ℚ} {H:ι → ℝ} (h: ∀ i,MaxCondL (H i) (S i) (T i)) :
    MaxCondL (∏ i,H i) (intA S) (intA T):= by
  choose q hq hMvPDvd h using h
  refine ⟨∏ i,q i,prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => hMvPDvd i
  · convert MaxH.intA h using 1
    funext z
    simp [intA,prod_mul_distrib]
omit [(v:V) → Fintype (X v)] in
/-- 化简传递MaxCondL条件 -/
protected theorem MaxCondL.rkEqSm (h:MaxCondL H S T) (n:ℕ):MaxCondL (H^n) (tensPow n S) (tensPow n T):= by
  simpa [intId4] using MaxCondL.intA (ι:= Fin n) (X:= fun _ => X) (Y:= fun _ => Y) (H:= fun _ => H) fun _ => h
/-- 用hy推出MaxCondL -/
theorem MaxCondL.exEqLeNeIff [Nonempty V] (hT:Integral T) (h0:T ≠ 0) (hH: ∀ y, |(T y:ℝ)| ≤ H) {m n:ℕ}
    (h:m ≤ n):MaxCondL (H^(n-m)) (tensPow m T) (tensPow n T):= by
  obtain ⟨k,rfl⟩:= Nat.exists_eq_add_of_le h
  obtain ⟨y,hy⟩:= Function.ne_iff.1 h0
  obtain ⟨t,ht⟩:= hT y
  have ht0Aux:t ≠ 0:= by
    rintro rfl
    exact hy (by simpa using ht)
  have hBB:(t.natAbs:ℝ) ≤ H:= by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs^k,pow_pos (Int.natAbs_pos.2 ht0Aux) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) hBB k
  · have h1:MaxH ((t:ℚ)^k • tensPow m T) (tensKron (tensPow m T) (tensPow k T)) :=
      MaxH.sub' (fun v x => (x,fun _ => y v)) fun x => by simp [tensKron,tensPow,ht,mul_comm]
    have h2:= ((MaxH.applyCast (t.sign^k) _).trans h1).trans (singleEqMul T m k).2
    have h3:((t.sign^k:ℤ):ℚ)*(t:ℚ)^k = ((t.natAbs^k:ℕ):ℚ):= by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul,Int.sign_mul_self_eq_natAbs,Int.cast_natCast,Nat.cast_pow]
    rwa [smul_smul,h3] at h2
omit [(v:V) → Fintype (X v)] in
/-- 逐点，将applyMaps展开为求和 -/
theorem univType [Nonempty V] {A:Type} [Fintype A] [DecidableEq A] (B: ∀ v,X v → A × Y v → ℚ)
    (T:(∀ v,Y v) → ℚ) (x: ∀ v,X v) :
    applyMaps B (tensKron (eqTens (A:= A) univ) T) x = ∑ a,applyMaps (fun v x y => B v x (a,y)) T x:= by
  obtain ⟨u⟩:= ‹Nonempty V›
  simp only [applyMaps]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p:A × ∀ v,Y v => fun v => (p.1,p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a,y⟩ ⟨a',y'⟩ h
    have h': ∀ v,a = a' ∧ y v = y' v:= fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have: ¬∀ v w,(z v).1 = (z w).1:= fun h =>
      hz ⟨((z u).1,fun v => (z v).2),funext fun v => Prod.ext (h u v) rfl⟩
    simp [tensKron,eqTens,this]
  · intro p
    simp [tensKron,eqTens]
omit [(v:V) → Fintype (X v)] in
/-- 选取函数R满足MaxH -/
theorem MaxH.exSpanUniv [Nonempty V] {A:Type} [Fintype A] [DecidableEq A]
    (h:MaxH S (tensKron (eqTens (A:= A) univ) T)) :
    ∃ R:A → (∀ v,X v) → ℚ,S = ∑ a,R a ∧ ∀ a,MaxH (R a) T:= by
  obtain ⟨B,hB⟩:= h
  refine ⟨fun a => applyMaps (fun v x y => (B v x (a,y):ℚ)) T,funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a,y),fun _ => rfl⟩⟩
  rw [hB,univType,Finset.sum_apply]
end APF
end

/- P.M33831 -/
section
open Finset
namespace APF.PtA
variable {V V':Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
/-- 取ackMem为1 -/
def ackMem (V:Type):(V → Unit) → ℚ:= fun _ => 1
omit [Fintype V] [DecidableEq V] in
/-- 化简证ackMem V非零 -/
theorem one_ne_zero':ackMem V ≠ 0:= fun h => by simpa [ackMem] using congrFun h fun _ => ()
omit [(v:V) → Fintype (X v)] in
/-- 用sub推出RatTens -/
theorem univProdGt [Nonempty V] {A:Type} [Fintype A] [DecidableEq A] {S:(∀ v,X v) → ℚ}
    (α:A → ∀ v,X v → ℚ) (h: ∀ z,S z = ∑ a, ∏ v,α a v (z v)) :
    RatTens S (eqTens (A:= A) (univ:Finset V)):= by
  have hS:S = ∑ a,fun z: ∀ v,X v => ∏ v,α a v (z v):= funext fun z => by simp [h]
  rw [hS]
  refine (RatTens.mprA fun a => RatTens.prodGt7 (α a) (one_ne_zero' (V:= V))).trans ?_
  exact RatTens.sub' (fun _ x => x.1) fun x => by simp [tensKron,ackMem]
omit [DecidableEq V] in
/-- 用if_congr推出RatTens -/
theorem push7 [Nonempty V] [Fintype V'] [DecidableEq V'] (h:V → V') :
    RatTens (push h (eqTens (A:= Bool) (univ:Finset V))) (eqTens (A:= Bool) (univ:Finset V')):= by
  obtain ⟨v₀⟩:= ‹Nonempty V›
  have:Nonempty V':= ⟨h v₀⟩
  refine univProdGt (fun b v' x => if ∀ v,h v = v' → x v = b then 1 else 0) fun z => ?_
  have key: ∀ b:Bool,(∀ v' v,h v = v' → z v' v = b) ↔ ∀ v,z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl,fun H v' v hvAux => hvAux ▸ H v⟩
  simp only [Fintype.prod_boole,key,push,eqTens,mem_univ,forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀,fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm
/-- 化简验证RatTens -/
theorem prodGt32 (S T:(∀ v,X v) → ℚ) {n k:ℕ} (s:Finset (Fin n)) (hs:s.card = k) :
    RatTens (fun z: ∀ v,Fin n → X v => (∏ i ∈ s,S fun v => z v i) * ∏ i ∈ sᶜ,T fun v => z v i)
      (tensKron (tensPow k S) (tensPow (n-k) T)):= by
  have hc:sᶜ.card = n-k:= by rw [card_compl,Fintype.card_fin,hs]
  refine RatTens.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [tensKron,tensPow]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]
/-- 选取函数W满足RatTens -/
theorem addEqRange3 [Nonempty V] (S T:(∀ v,X v) → ℚ) (n:ℕ) :
    ∃ W:ℕ → (∀ v,Fin n → X v) → ℚ,tensPow n (S+T) = ∑ k ∈ range (n+1),W k ∧ ∀ k,
      RatTens (W k) (tensKron (eqTens (A:= powersetCard k (univ:Finset (Fin n))) univ) (tensKron (tensPow k S) (tensPow (n-k) T))):= by
  refine ⟨fun k => ∑ s:powersetCard k (univ:Finset (Fin n)),
    fun z => (∏ i ∈ s.1,S fun v => z v i) * ∏ i ∈ s.1ᶜ,T fun v => z v i,funext fun z => ?_,
    fun k => RatTens.mprA fun s => prodGt32 S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [tensPow,Pi.add_apply,Finset.sum_apply]
  rw [prod_add,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]
omit [Fintype V] in
/-- 按定义求eqTens的值 -/
theorem ifInsertEq {A:Type} [DecidableEq A] (u v:V) (z:V → A) :
    eqTens {u,v} z = if z u = z v then 1 else 0:= by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,true_and,and_true]
  exact ⟨fun H => H.1,fun H => ⟨H,H.symm⟩⟩
omit [Fintype V] in
/-- 逐点，把logE en A化为intA -/
theorem logEqInt {E:Type} [Fintype E] [DecidableEq E] (en:E → Bool → V) (A:E → Type)
    [∀ e,DecidableEq (A e)] :
    logE en A = intA (X:= fun e _ => A e) fun e => eqTens (A:= A e) {en e false,en e true}:= by
  funext z
  simp only [logE,intA,ifInsertEq,Fintype.prod_boole]
/-- 反证得a≤0 -/
theorem aNonpos2 {a c:ℝ} (h: ∀ n:ℕ,n*a ≤ c):a ≤ 0:= by
  by_contra ha
  obtain ⟨n,hn⟩:= exists_nat_gt (c/a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))
end APF.PtA
end

/- P.M97308 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
/-- 要求存在ι满足有界条件 -/
def CardAcc (θ acc J H:ℝ) (S:(∀ v,X v) → ℚ) (T:(∀ v,Y v) → ℚ):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (R:ι → (∀ v,X v) → ℚ) (c:ι → ℝ) (Z:(∀ v,X v) → ℤ),
    (Fintype.card ι:ℝ) ≤ J ∧ (∀ i,MaxCondL H (R i) T ∧ ∀ x, |(R i x:ℝ)| ≤ H) ∧
    ∀ x, |θ*S x - ∑ i,c i*R i x-Z x| ≤ acc
variable {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} {H H' θ acc acc' J J':ℝ}
omit [(v:V) → Fintype (X v)] in
/-- 推出CardAcc θ acc' J' H' S T -/
theorem CardAcc.mono (h:CardAcc θ acc J H S T) (ha:acc ≤ acc') (hJA:J ≤ J') (hH:H ≤ H') :
    CardAcc θ acc' J' H' S T:= by
  obtain ⟨ι,_,R,c,Z,hc,hR,h⟩:= h
  exact ⟨ι,_,R,c,Z,hc.trans hJA,fun i => ⟨(hR i).1.mono hH,fun x => ((hR i).2 x).trans hH⟩,
    fun x => (h x).trans ha⟩
omit [(v:V) → Fintype (X v)] in
/-- 推出CardAcc θ acc J (H*H') S U -/
theorem CardAcc.right (h:CardAcc θ acc J H S T) (h':MaxCondL H' T U):CardAcc θ acc J (H*H') S U:= by
  obtain ⟨ι,_,R,c,Z,hc,hR,h⟩:= h
  refine ⟨ι,_,R,c,Z,hc,fun i => ⟨(hR i).1.trans h',fun x => ((hR i).2 x).trans ?_⟩,h⟩
  exact le_mul_of_one_le_right (zero_le_one.trans (hR i).1.logBd2) h'.logBd2
omit [(v:V) → Fintype (X v)] in
/-- 化简得CardAcc θ 0 1 H S T -/
theorem MaxCondL.acc2 (h:MaxCondL H S T) (hS: ∀ x, |(S x:ℝ)| ≤ H) (θ:ℝ):CardAcc θ 0 1 H S T :=
  ⟨Unit,inferInstance,fun _ => S,fun _ => θ,0,by simp,fun _ => ⟨h,hS⟩,fun x => by simp⟩
omit [(v:V) → Fintype (X v)] in
/-- 环化简传递CardAcc条件 -/
theorem CardAcc.accCard {κ:Type} [Fintype κ] {S':κ → (∀ v,X v) → ℚ} {c:κ → ℝ} {W:(∀ v,X v) → ℤ}
    (h: ∀ x, |θ*S x - ∑ k,c k*S' k x-W x| ≤ acc) (h': ∀ k,CardAcc (c k) acc' J H (S' k) T) :
    CardAcc θ (acc+Fintype.card κ*acc') (Fintype.card κ*J) H S T:= by
  choose ι inst R d Z hc hR h' using h'
  refine ⟨Σ k,ι k,inferInstance,fun p => R p.1 p.2,fun p => d p.1 p.2,fun x => W x + ∑ k,Z k x, ?_,
    fun p => hR p.1 p.2,fun x => ?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum]
    simpa using sum_le_card_nsmul univ _ J fun k _ => hc k
  · have e:θ*S x - ∑ p:Σ k,ι k,d p.1 p.2*R p.1 p.2 x-((W x + ∑ k,Z k x:ℤ):ℝ) =
        (θ*S x - ∑ k,c k*S' k x-W x) + ∑ k,(c k*S' k x - ∑ i,d k i*R k i x-Z k x):= by
      rw [Fintype.sum_sigma,sum_sub_distrib,sum_sub_distrib]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans ?_))
    simpa using sum_le_card_nsmul univ _ acc' fun k _ => h' k x
/-- 分情形，把(s:ℚ):ℝ化为s -/
@[simp] theorem sE49 (s:SignType):((s:ℚ):ℝ) = s:= by cases s <;> simp
omit [DecidableEq V] in
/-- 分情形证绝对值不超过一 -/
theorem prodLeOne5 (s:V → SignType): |∏ v,(s v:ℝ)| ≤ 1:= by
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
  cases s v <;> simp
omit [(v:V) → Fintype (X v)] in
/-- 将card7 A T x:ℝ展开为求和 -/
theorem cardEqSum8 (A: ∀ v,X v → Y v → SignType) (T:(∀ v,Y v) → ℚ) (x) :
    (card7 A T x:ℝ) = ∑ y: ∀ v,Y v,(∏ v,(A v (x v) (y v):ℝ))*T y:= by
  simp [card7,applyMaps]
omit [(v:V) → Fintype (X v)] in
/-- 化简得MaxH (card7 A T) T -/
theorem card40 (A: ∀ v,X v → Y v → SignType) (T:(∀ v,Y v) → ℚ):MaxH (card7 A T) T :=
  ⟨fun v x y => A v x y,fun x => by simp [card7]⟩
omit [(v:V) → Fintype (X v)] in
/-- 由abs_mul推得absLeAbsLeSum2 -/
theorem absLeAbsLeSum2 (A: ∀ v,X v → Y v → SignType) (f:(∀ v,Y v) → ℝ) (x: ∀ v,X v) :
    |∑ y: ∀ v,Y v,(∏ v,(A v (x v) (y v):ℝ))*f y| ≤ ∑ y, |f y| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (prodLeOne5 _)
omit [(v:V) → Fintype (X v)] in
/-- 用和式控制绝对值 -/
theorem card52 (A: ∀ v,X v → Y v → SignType) (T:(∀ v,Y v) → ℚ) (x: ∀ v,X v) :
    |(card7 A T x:ℝ)| ≤ ∑ y, |(T y:ℝ)| := by
  rw [cardEqSum8]
  exact absLeAbsLeSum2 A (fun y => T y) x
omit [(v:V) → Fintype (X v)] in
/-- 化简得CardAcc θ acc J H S T -/
theorem SignCard.acc2 {J:ℕ} (h:SignCard θ acc J S T) (hH:1 ≤ H) (hT: ∑ y, |(T y:ℝ)| ≤ H) :
    CardAcc θ acc J H S T:= by
  obtain ⟨A,e,Z,h⟩:= h
  refine ⟨Fin J,inferInstance,fun j => card7 (A j) T,fun j => (2^e j)⁻¹,Z,by simp,
    fun j => ⟨(card40 _ _).onePos hH,fun x => ?_⟩,fun x => ?_⟩
  · exact (card52 _ T x).trans hT
  · simpa only [div_eq_inv_mul] using h x
omit [(v:V) → Fintype (X v)] in
/-- 用key推出CardAcc -/
theorem CardAcc.card7 {N:ℝ} (h:CardAcc θ acc J H T U) (A: ∀ v,X v → Y v → SignType) (hN:1 ≤ N)
    (hc:(Fintype.card (∀ v,Y v):ℝ) ≤ N) (ha:0 ≤ acc) :
    CardAcc θ (N*acc) J (N*H) (card7 A T) U:= by
  obtain ⟨ι,_,R,c,W,hJA,hR,h⟩:= h
  have key: ∀ (f:(∀ v,Y v) → ℝ) (b:ℝ) (x: ∀ v,X v),0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ y: ∀ v,Y v,(∏ v,(A v (x v) (y v):ℝ))*f y| ≤ N*b:= fun f b x hb hf =>
    (absLeAbsLeSum2 A f x).trans <| (sum_le_card_nsmul univ _ b fun y _ => hf y).trans <| by
      simpa using mul_le_mul_of_nonneg_right hc hb
  refine ⟨ι,_,fun i => APF.card7 A (R i),c,fun x => ∑ y: ∀ v,Y v,(∏ v,(A v (x v) (y v):ℤ))*W y,hJA,
    fun i => ⟨?_,fun x => ?_⟩,fun x => ?_⟩
  · exact ((card40 A _).leOneLeRightZeroLeOne (hR i).1).mono
      (le_mul_of_one_le_left (zero_le_one.trans (hR i).1.logBd2) hN)
  · rw [cardEqSum8]
    exact key _ _ x (zero_le_one.trans (hR i).1.logBd2) (hR i).2
  · convert key _ _ x ha h using 2
    simp only [cardEqSum8,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm]
    push_cast
    simp only [mul_left_comm]
omit [(v:V) → Fintype (X v)] in
/-- 转换数域得CardAcc θ acc J H S T -/
theorem CardAcc.midFldGt {X':V → Type} [∀ v,Fintype (X' v)] {S':(∀ v,X' v) → ℚ} (h:CardAcc θ acc J H S' T)
    (a: ∀ v,X v → SignType) (g: ∀ v,X v → X' v)
    (hS: ∀ x,S x = (∏ v,(a v (x v):ℚ))*S' fun v => g v (x v)):CardAcc θ acc J H S T:= by
  obtain ⟨ι,_,R,c,W,hJA,hR,h⟩:= h
  have key: ∀ (t b:ℝ) (x: ∀ v,X v), |t| ≤ b → |(∏ v,(a v (x v):ℝ))*t| ≤ b:= fun t b x ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prodLeOne5 _)).trans ht
  refine ⟨ι,_,fun i x => (∏ v,(a v (x v):ℚ))*R i fun v => g v (x v),c,
    fun x => (∏ v,(a v (x v):ℤ))*W fun v => g v (x v),hJA,fun i => ⟨?_,fun x => ?_⟩,fun x => ?_⟩
  · exact (MaxH.midFldGt (fun v x => a v x) g fun x => by simp).leOneLeRightZeroLeOne (hR i).1
  · simpa using key _ _ x ((hR i).2 _)
  · convert key _ _ x (h fun v => g v (x v)) using 2
    simp only [hS,mul_sub,mul_sum]
    push_cast
    simp [mul_left_comm]
end APF
end

/- P.M72448 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
variable {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {H θ acc J:ℝ}
/-- 按条件分段定义signType -/
private def signType (z:ℤ) (k:ℕ):SignType:= if z/2^k % 2 = 1 then 1 else 0
/-- 将signType值化为z/2^k % 2 -/
private theorem signEqPow (z:ℤ) (k:ℕ):(signType z k:ℤ) = z/2^k % 2:= by
  unfold signType
  split_ifs with h
  · simp [h]
  · simp only [SignType.coe_zero]
    omega
/-- 对a归纳，将有限和化为z -/
private theorem rangeEqF (z:ℤ) (a:ℕ): ∑ k:Fin a,2^(k:ℕ)*(signType z k:ℤ)+2^a*(z/2^a) = z:= by
  induction a with
  | zero => simp
  | succ a ih =>
    have h:= Int.emod_add_mul_ediv (z/2^a) 2
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ] at h
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [signEqPow z a]
    linear_combination ih+2^a*h
omit [(v:V) → Fintype (X v)] in
/-- 选取w满足所列等式 -/
private theorem cardGtType (hT:Integral T) (A: ∀ v,X v → Y v → ℤ) (a:ℕ) (x: ∀ v,X v) :
    ∃ w:ℤ,applyMaps (fun v x y => (A v x y:ℚ)) T x =
      ∑ k:V → Fin a,2^(∑ v,(k v:ℕ))*card7 (fun v x y => signType (A v x y) (k v)) T x+2^a*w:= by
  choose t ht using hT
  set A': ∀ v,X v → Y v → ℤ:= fun v x y => ∑ k:Fin a,2^(k:ℕ)*(signType (A v x y) k:ℤ) with hA'
  have h1: ∀ v x y,A' v x y ≡ A v x y [ZMOD 2^a]:= fun v x y =>
    (Int.modEq_iff_dvd.2 ⟨_,sub_eq_iff_eq_add'.2 (rangeEqF _ a).symm⟩)
  have h2: ∑ y: ∀ v,Y v,(∏ v,A' v (x v) (y v))*t y ≡ ∑ y: ∀ v,Y v,(∏ v,A v (x v) (y v))*t y
      [ZMOD 2^a]:= Int.ModEq.sum fun y _ => (Int.ModEq.prod fun v _ => h1 v _ _).mul_right _
  obtain ⟨w,hw⟩:= h2.dvd
  refine ⟨w, ?_⟩
  have h3:applyMaps (fun v x y => (A v x y:ℚ)) T x = applyMaps (fun v x y => (A' v x y:ℚ)) T x+2^a*w:= by
    simp only [applyMaps,ht]
    exact_mod_cast sub_eq_iff_eq_add'.1 hw
  have h4:= congrFun (sum104 (ι:= fun _ => Fin a)
    (fun v k x y => (2:ℚ)^(k:ℕ)*(signType (A v x y) k:ℚ)) T) x
  rw [h3]
  congr 1
  simp only [hA']
  push_cast
  rw [h4,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [card7,applyMaps,prod_mul_distrib,prod_pow_eq_pow_sum,mul_sum,mul_assoc]
/-- 将(z:ℝ)/2^a展开为有限和 -/
private theorem powEqType (z:ℤ) (a:ℕ) :
    (z:ℝ)/2^a = ∑ j:Fin a with signType z j.val = 1,(1:ℝ)/2^(a-j.val)+(z/2^a:ℤ):= by
  have h:(z:ℝ) = ∑ k:Fin a,2^(k:ℕ)*(signType z k:ℝ)+2^a*(z/2^a:ℤ):= by
    have:= congrArg (Int.cast:ℤ → ℝ) (rangeEqF z a).symm
    simpa only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,SignType.intCast_cast]
      using this
  rw [div_eq_iff (by positivity),add_mul,sum_mul,sum_filter,mul_comm _ ((2:ℝ)^a)]
  refine h.trans (congrArg (· + _) (sum_congr rfl fun j _ => ?_))
  have:(2:ℝ)^a = 2^(a-j)*2^(j:ℕ):= by rw [← pow_add,Nat.sub_add_cancel j.2.le]
  unfold signType
  split_ifs <;> simp_all
omit [(v:V) → Fintype (X v)] in
/-- 选取w实现积等式 -/
private theorem signEqCard (hT:Integral T) (A: ∀ v,X v → Y v → ℤ) (z:ℤ) (a:ℕ) (x: ∀ v,X v) :
    ∃ w:ℤ,(z:ℝ)/2^a*applyMaps (fun v x y => (A v x y:ℚ)) T x =
      ∑ p:(V → Fin a) × Fin a with signType (z*2 ^ ∑ v,(p.1 v:ℕ)) p.2 = 1,
        (card7 (fun v x y => signType (A v x y) (p.1 v)) T x:ℝ)/2^(a-p.2)+w:= by
  obtain ⟨w,hw⟩:= cardGtType hT A a x
  choose s hs using fun k:V → Fin a => (card40 (fun v x y => signType (A v x y) (k v)) T).valLeMul hT x
  refine ⟨∑ k:V → Fin a,(z*2 ^ ∑ v,(k v:ℕ))/2^a*s k+z*w, ?_⟩
  rw [hw,sum_filter,Fintype.sum_prod_type,Int.cast_add,Int.cast_sum, ← add_assoc, ← sum_add_distrib]
  simp only [hs,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast]
  rw [mul_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    have h:= powEqType (z*2 ^ ∑ v,(k v:ℕ)) a
    rw [← sum_filter,Int.cast_mul (_/_), ← mul_assoc,div_mul_eq_mul_div]
    push_cast at h
    rw [h,add_mul,sum_mul]
    simp only [div_eq_inv_mul,mul_one]
  · push_cast
    field_simp
omit [(v:V) → Fintype (X v)] in
/-- 构造SignCard所需见证 -/
private theorem acc5 {κ:Type} (s:Finset κ) (A:κ → ∀ v,X v → Y v → SignType) (e:κ → ℕ)
    (W:(∀ v,X v) → ℤ) (h: ∀ x, |θ*S x - ∑ j ∈ s,(card7 (A j) T x:ℝ)/2^e j-W x| ≤ acc) :
    SignCard θ acc #s S T:= by
  refine ⟨fun j => A (s.equivFin.symm j),fun j => e (s.equivFin.symm j),W,fun x => ?_⟩
  have:= h x
  rwa [← sum_coe_sort, ← s.equivFin.symm.sum_comp] at this
omit [(v:V) → Fintype (X v)] in
/-- 选取J₁控制J₁ -/
theorem CardAcc.cardBd74 (hT:Integral T) (h:CardAcc θ acc J H S T) (a:ℕ) :
    ∃ J₁:ℕ,(J₁:ℝ) ≤ J*a^(Fintype.card V+1) ∧ SignCard θ (acc+J*H^2/2^a) J₁ S T:= by
  classical
  obtain ⟨ι,_,R,c,W,hJA,hR,h⟩:= h
  choose q hq hMvPDvd A hA using fun i => (hR i).1
  set z:ι → ℤ:= fun i => ⌊c i/q i*2^a⌋ with hz
  choose w hw using fun i x => signEqCard hT (A i) (z i) a x
  have hErrBd: ∀ i x, |c i*R i x-z i/2^a*applyMaps (fun v x y => (A i v x y:ℚ)) T x| ≤ H^2/2^a:= by
    intro i x
    have hq':(0:ℝ) < q i:= Nat.cast_pos.2 (hq i)
    have e:c i*R i x-z i/2^a*applyMaps (fun v x y => (A i v x y:ℚ)) T x =
        Int.fract (c i/q i*2^a)*(q i*R i x)/2^a:= by
      rw [← hA,Int.fract]
      simp only [hz,Pi.smul_apply,smul_eq_mul]
      push_cast
      field_simp
    rw [e,abs_div,abs_mul,abs_mul,abs_of_pos hq',abs_of_nonneg (Int.fract_nonneg _),
      abs_of_pos (by positivity:(0:ℝ) < 2^a),sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le).trans
      (mul_le_mul (hMvPDvd i) ((hR i).2 x) (abs_nonneg _) (hq'.le.trans (hMvPDvd i)))
  refine ⟨_, ?_,acc5
    ({p | signType (z p.1*2 ^ ∑ v,(p.2.1 v:ℕ)) p.2.2 = 1}:Finset (ι × (V → Fin a) × Fin a))
    (fun p v x y => signType (A p.1 v x y) (p.2.1 v)) (fun p => a-p.2.2) (fun x => W x + ∑ i,w i x) fun x => ?_⟩
  · refine (Nat.cast_le.2 (card_le_univ _)).trans ?_
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow, ← pow_succ]
    exact mul_le_mul_of_nonneg_right hJA (by positivity)
  · have e: ∑ p:ι × (V → Fin a) × Fin a with signType (z p.1*2 ^ ∑ v,(p.2.1 v:ℕ)) p.2.2 = 1,
        (APF.card7 (fun v x y => signType (A p.1 v x y) (p.2.1 v)) T x:ℝ)/2^(a-p.2.2) =
        ∑ i,((z i:ℝ)/2^a*applyMaps (fun v x y => (A i v x y:ℚ)) T x-w i x):= by
      rw [sum_filter,Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [hw,add_sub_cancel_right,sum_filter]
    rw [e]
    have e':θ*S x - ∑ i,((z i:ℝ)/2^a*applyMaps (fun v x y => (A i v x y:ℚ)) T x-w i x) -
        ((W x + ∑ i,w i x:ℤ):ℝ) = (θ*S x - ∑ i,c i*R i x-W x) +
        ∑ i,(c i*R i x-z i/2^a*applyMaps (fun v x y => (A i v x y:ℚ)) T x):= by
      rw [sum_sub_distrib,sum_sub_distrib]
      push_cast
      ring
    rw [e']
    refine (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans ?_))
    refine (sum_le_card_nsmul univ _ _ fun i _ => hErrBd i x).trans ?_
    rw [nsmul_eq_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hJA (by positivity)
end APF
end

/- P.M62638 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
variable {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {θ acc:ℝ} {J:ℕ}
omit [(v:V) → Fintype (X v)] in
/-- 化简得SignCard θ (acc*M) J S' T' -/
theorem SignCard.transfer [Fintype V'] [DecidableEq V'] {X' Y':V' → Type} [∀ v,Fintype (Y' v)]
    {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ} (h:SignCard θ acc J S T) (φ:(∀ v,X' v) → ∀ v,X v)
    (m:(∀ v,X' v) → ℤ) {M:ℝ} (hm: ∀ x, |(m x:ℝ)| ≤ M) (hS: ∀ x,S' x = S (φ x)*m x)
    (hA: ∀ A: ∀ v,X v → Y v → SignType, ∃ A': ∀ v,X' v → Y' v → SignType, ∀ x,
      card7 A' T' x = card7 A T (φ x)*m x):SignCard θ (acc*M) J S' T':= by
  obtain ⟨A,e,W,h⟩:= h
  choose A' hA' using hA
  refine ⟨fun j => A' (A j),e,fun x => W (φ x)*m x,fun x => ?_⟩
  have:θ*S' x - ∑ j,(card7 (A' (A j)) T' x:ℝ)/2^e j-(W (φ x)*m x:ℤ) =
      (θ*S (φ x) - ∑ j,(card7 (A j) T (φ x):ℝ)/2^e j-W (φ x))*m x:= by
    simp only [hS,hA',sub_mul,sum_mul,div_mul_eq_mul_div,mul_assoc]
    push_cast
    rfl
  rw [this,abs_mul]
  exact mul_le_mul (h _) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (h (φ x)))
omit [(v:V) → Fintype (X v)] in
/-- 化简得SignCard θ acc J S' T' -/
theorem SignCard.rename {X' Y':V → Type} [∀ v,Fintype (Y' v)] {S':(∀ v,X' v) → ℚ} {T':(∀ v,Y' v) → ℚ}
    (h:SignCard θ acc J S T) (g: ∀ v,X' v → X v) (e: ∀ v,Y' v ≃ Y v)
    (hS: ∀ x,S' x = S fun v => g v (x v)) (hT: ∀ y,T' y = T fun v => e v (y v)) :
    SignCard θ acc J S' T':= by
  have:= h.transfer (S':= S') (T':= T') (fun x v => g v (x v)) 1 (M:= 1) (by simp) (by simpa using hS)
    fun A => ⟨fun v x y => A v (g v x) (e v y),fun x => ?_⟩
  · rwa [mul_one] at this
  · simp only [card7,applyMaps,hT,Pi.one_apply,Int.cast_one,mul_one]
    exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun _ => rfl
omit [(v:V) → Fintype (X v)] in
/-- 化简传递SignCard条件 -/
protected theorem SignCard.kronMapEqTr (h:SignCard θ acc J S T) {U:(∀ v,Z v) → ℚ} (hU:Integral U) {M:ℝ}
    (hM: ∀ z, |(U z:ℝ)| ≤ M):SignCard θ (acc*M) J (tensKron S U) (tensKron T U):= by
  classical
  choose u hu using hU
  refine h.transfer (fun x v => (x v).1) (fun x => u fun v => (x v).2) (fun x => by simpa [hu] using hM _)
    (fun x => by rw [tensKron,hu]) fun A => ⟨fun v x y => A v x.1 y.1*if y.2 = x.2 then 1 else 0,fun x => ?_⟩
  have h1:= congrFun (mul188 (fun v a b => (A v a b:ℚ)) (fun v x y => if y = id x then 1 else 0) T U) x
  rw [tensKron,prod8 (fun _ _ => 1) (fun _ => id)] at h1
  simp only [card7,SignType.coe_mul,apply_ite (SignType.cast:SignType → ℚ)]
  simpa [hu] using h1.symm
omit [(v:V) → Fintype (X v)] in
/-- 选取A实现card7等式 -/
theorem exSignType [Nonempty V] [Fintype V'] [DecidableEq V'] (f:V → V') (A: ∀ v,X v → Y v → SignType)
    (T:(∀ v,Y v) → ℚ): ∃ A':V' → (∀ v,X v) → (∀ v,Y v) → SignType, ∀ x,
      card7 (X:= fun _ => ∀ v,X v) (Y:= fun _ => ∀ v,Y v) A' (push f T) x =
        card7 A T fun v => x (f v) v:= by
  classical
  rcases isEmpty_or_nonempty (∀ v,Y v) with hY | ⟨⟨y₀⟩⟩
  · have:Nonempty V':= ‹Nonempty V›.map f
    exact ⟨fun _ _ _ => 0,fun x => by simp [card7,applyMaps]⟩
  refine ⟨fun v' x y => ∏ v,if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,fun x => ?_⟩
  have hc: ∀ s:V → SignType,((∏ v,s v:SignType):ℚ) = ∏ v,(s v:ℚ):= fun s =>
    map_prod (SignType.castHom (α:= ℚ)) s univ
  simp only [card7,applyMaps,hc]
  symm
  refine Fintype.sum_of_injective (fun (y: ∀ v,Y v) (v':V') (v:V) => if f v = v' then y v else y₀ v)
    ?_ _ _ ?_ ?_
  · intro y y' h
    funext v
    simpa using congrFun (congrFun h (f v)) v
  · intro w hw
    have: ∃ v' v,f v ≠ v' ∧ w v' v ≠ y₀ v:= by
      by_contra! hcon
      refine hw ⟨fun v => w (f v) v,funext fun v' => funext fun v => ?_⟩
      by_cases hvAux:f v = v'
      · simp [← hvAux]
      · simp [hvAux,hcon v' v hvAux]
    obtain ⟨v',v,hvAux,hw⟩:= this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v') (prod_eq_zero (mem_univ v) (by simp [hvAux,hw]))) _
  · intro y
    rw [prod_comm (s:= (univ:Finset V')) (t:= (univ:Finset V))]
    simp only [push,ite_true]
    refine congrArg (· * _) (prod_congr rfl fun v _ => ?_)
    rw [prod_eq_single (f v)]
    · simp
    · intro v' _ hvAux
      simp [hvAux.symm]
    · simp
omit [(v:V) → Fintype (X v)] in
/-- 化简传递SignCard条件 -/
protected theorem SignCard.push [Nonempty V] [Fintype V'] [DecidableEq V'] (h:SignCard θ acc J S T)
    (f:V → V'):SignCard θ acc J (push f S) (push f T):= by
  have:= h.transfer (S':= push f S) (T':= push f T) (fun x v => x (f v) v) 1 (M:= 1) (by simp)
    (by simp [push]) fun A => by simpa using exSignType f A T
  rwa [mul_one] at this
omit [(v:V) → Fintype (X v)] in
/-- 用h推出CardAcc -/
theorem SignCard.univAcc [Nonempty V] {A:Type} [Fintype A] [DecidableEq A] {H:ℝ}
    (h:SignCard θ acc J S (tensKron (eqTens (A:= A) univ) T)) (hH:1 ≤ H) (hT: ∑ y, |(T y:ℝ)| ≤ H) :
    CardAcc θ acc (J*Fintype.card A) H S T:= by
  obtain ⟨B,e,W,h⟩:= h
  refine ⟨Fin J × A,inferInstance,fun p => card7 (fun v x y => B p.1 v x (p.2,y)) T,
    fun p => (2^e p.1)⁻¹,W,by simp,fun p => ⟨(card40 _ _).onePos hH,fun x => ?_⟩,fun x => ?_⟩
  · exact (card52 _ T x).trans hT
  · have key: ∑ p:Fin J × A,(2^e p.1:ℝ)⁻¹*card7 (fun v x y => B p.1 v x (p.2,y)) T x =
        ∑ j,(card7 (B j) (tensKron (eqTens (A:= A) univ) T) x:ℝ)/2^e j:= by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have h1:card7 (B j) (tensKron (eqTens (A:= A) univ) T) x =
          ∑ a,card7 (fun v x y => B j v x (a,y)) T x:= univType (fun v a b => (B j v a b:ℚ)) T x
      rw [h1,div_eq_inv_mul,Rat.cast_sum,mul_sum]
    rw [key]
    exact h x
end APF
end

/- P.M44361 -/
section
open Finset Filter Topology Polynomial
namespace APF.ProdEqProdLe
/-- 取exMvIdeal为ρ:ℕ -/
def exMvIdeal {N:ℕ} (ρ:Fin N):ℚ:= (ρ:ℕ)
/-- 用外延性证exMvIdeal为单射 -/
theorem injGtOnePt {N:ℕ}:Function.Injective (exMvIdeal (N:= N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)
/-- 通过basis构造zeroNeEval -/
noncomputable def zeroNeEval {N:ℕ} (j:Fin N):ℚ[X]:= Lagrange.basis univ exMvIdeal j
/-- 核对求值与分段式相等 -/
theorem eval121 {N:ℕ} (j k:Fin N):(zeroNeEval j).eval (exMvIdeal k) = if j = k then 1 else 0:= by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self injGtOnePt.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)
/-- 化简得(zeroNeEval j).natDegree≤N -/
theorem univLeCard4 {N:ℕ} (j:Fin N):(zeroNeEval j).natDegree ≤ N:= by
  rw [zeroNeEval,Lagrange.natDegree_basis injGtOnePt.injOn (mem_univ _)]
  simp
/-- 将p.coeff k展开为系数和 -/
theorem coeff36 {N:ℕ} (p:ℚ[X]) (hp:p.natDegree < N) (k:ℕ) :
    p.coeff k = ∑ ρ:Fin N,(zeroNeEval ρ).coeff k*p.eval (exMvIdeal ρ):= by
  have hd:p.degree < (univ:Finset (Fin N)).card:= by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate injGtOnePt.injOn hd]
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,zeroNeEval]
  exact sum_congr rfl fun _ _ => mul_comm _ _
/-- 核对系数和与分段式相等 -/
theorem coeff64 {N m:ℕ} (hm:m < N) (k:ℕ) :
    ∑ ρ:Fin N,(zeroNeEval ρ).coeff k*exMvIdeal ρ^m = if k = m then 1 else 0:= by
  have:= coeff36 (X^m:ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm
/-- 反证得a≤b -/
theorem aLeB2 {a b c:ℝ} (h: ∀ n:ℕ,n*a ≤ n*b+c):a ≤ b:= by
  by_contra hab
  obtain ⟨n,hn⟩:= exists_nat_gt (c/(a-b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have:= h n
  nlinarith
/-- 线性组合得a≤b -/
theorem aLeB9 {a b G:ℝ} (D:ℕ) (hG:0 ≤ G)
    (h: ∀ n:ℕ,n*a ≤ n*b+G*Real.log (D*n+1)):a ≤ b:= by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ:= η/(G*D+1) with hδ
  have hValueNonneg:0 < δ:= by positivity
  have hGδ:G*D*δ ≤ η:= by
    rw [hδ, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine aLeB2 (c:= G*(δ-Real.log δ)) fun n => (h n).trans ?_
  have h1:= Real.log_le_sub_one_of_pos (x:= δ*(D*n+1)) (by positivity)
  rw [Real.log_mul hValueNonneg.ne' (by positivity)] at h1
  have h2:G*Real.log (D*n+1) ≤ G*(δ*(D*n+1)-Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3:= mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α:= ℝ) n)
  nlinarith
end APF.ProdEqProdLe
end

/- P.M88553 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2Pt
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 线性组合得CAT0 (L2Pt L) -/
theorem iccI:CAT0 (L2Pt L) where
  toCompleteSpace:= LatLeft.instCompleteSpaceSub
  exists_mid_dist_sq_le F G:= by
    obtain ⟨M, -, cn⟩:= LatLeft.isLUBLeDist F G (τ:= 1/2) ⟨by norm_num,by norm_num⟩
    exact ⟨M,fun H => by linarith [cn H]⟩
/-- 为L2Pt L给出CAT0 -/
instance:CAT0 (L2Pt L):= iccI
/-- 线性组合证Set.range为上确界 -/
theorem isLUBGtShift (F G:L2Pt L) {τ:ℝ} (h:τ ∈ Set.Icc (0:ℝ) 1):IsLUB
    (Set.range fun s => ShiftLat.shift (τ*s) F.pt ⊓ ShiftLat.shift (-(1-τ)*s) G.pt)
    (CAT0.geodesicPt F G τ).pt:= by
  obtain ⟨M,lub,cn⟩:= LatLeft.isLUBLeDist F G h
  have h₁:= cn F
  have h₂:= cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M,dist_comm G F] at h₂
  rwa [← CAT0.pId h (p:= M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
end L2Pt
end APF
end
end
