import Conjectures.Tfc.Tf057Part05.Profiles

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {V : ℕ → P} {S : ℕ → Y}

theorem seq_bound {f g : ℕ → ℝ} {c : ℝ} (ht : Tendsto g atTop (𝓝 c))
    (hf : ∀ᶠ i in atTop, f i ≤ g i) : ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C := by
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  obtain ⟨k,hk⟩ := eventually_atTop.1 hf
  obtain ⟨B,hB⟩ := ((finite_Iio k).image f).bddAbove
  refine ⟨max 1 (max B M),zero_lt_one.trans_le (le_max_left _ _),fun i => ?_⟩
  apply le_trans _ (le_max_right _ _)
  rcases lt_or_ge i k with h|h
  · exact (hB ⟨i,h,rfl⟩).trans (le_max_left _ _)
  · exact ((hk i h).trans (hM ⟨i,rfl⟩)).trans (le_max_right _ _)

def ω (N : ℕ) := (coreMeasure N 1).real univ

theorem ω_pos (N : ℕ) : 0 < ω N := by
  apply ENNReal.toReal_pos _ (IsFiniteMeasure.measure_univ_lt_top (μ:=coreMeasure N 1)).ne
  rw [coreMeasure,Measure.restrict_apply_univ]
  exact (isOpen_ball.measure_pos volume ⟨0,mem_ball_self zero_lt_one⟩).ne'

theorem actual.mass_bound (hs : actual N α v s) (h : Range N α) :
    (rad α v s)^(N:ℝ) * (ω N * (amp v 1)^2) ≤ massL2 (phys N α v s) := by
  have hv := h.valid hs.1
  have hi : Integrable (fun x => |phys N α v s x|^2) volume :=
    (hs.ground h).isSolution.1.massL2_integrable
  have hr := hs.rad_pos h
  calc
    _ = ∫ _x, (amp v 1)^2 ∂coreMeasure N (rad α v s) := by
      have e := set_scale (N:=N) hr (fun _ => (amp v 1)^2)
      rw [e,integral_const,smul_eq_mul]
      rfl
    _ ≤ ∫ x, |phys N α v s x|^2 ∂coreMeasure N (rad α v s) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        hi.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [abs_of_pos (phys_pos hv hs.shape hx),phys_inside hv hs.shape hx]
      exact pow_le_pow_left₀ (hv.amp_pos zero_lt_one).le
        (hv.amp_mono (mem_Ici.mpr zero_le_one) (hs.shape.positive _).le (hs.shape.floor _)) 2
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)

theorem actual.mass_cost (hs : actual N α v s) (h : Range N α) :
    massL2 (phys N α v s) ≤ 2 * localEnergy (par N α v) (phys N α v s) := by
  have hq := div_nonneg (localLq_nonneg (q v) (phys N α v s)) (h.valid hs.1).q_pos.le
  change _ ≤ 2 * (massL2 (phys N α v s) / 2 + localLq (q v) (phys N α v s) / q v)
  linarith

theorem actual.q_cost (hs : actual N α v s) (h : Range N α) :
    localLq (q v) (phys N α v s) ≤ q v * localEnergy (par N α v) (phys N α v s) := by
  have hq := (h.valid hs.1).q_pos
  rw [← div_le_iff₀' hq]
  exact le_add_of_nonneg_left (div_nonneg (massL2_nonneg _) two_pos.le)

theorem radius_le_single (h : Range N α) (hs : actual N α v s) {C : ℝ} (hC : 0 < C)
    (hc : localEnergy (par N α v) (phys N α v s) ≤ C) :
    rad α v s ≤ (2*C/(ω N * (amp v 1)^2))^((N:ℝ)⁻¹) := by
  have hi := h.valid hs.1
  have hp : 0 < ω N * (amp v 1)^2 :=
    mul_pos (ω_pos N) (pow_pos (hi.amp_pos (t:=1) zero_lt_one) 2)
  apply (Real.le_rpow_inv_iff_of_pos (hs.rad_pos h).le (div_pos (mul_pos two_pos hC) hp).le
    h.npos).mpr
  rw [le_div_iff₀ hp]
  exact ((hs.mass_bound h).trans (hs.mass_cost h)).trans
    (mul_le_mul_of_nonneg_left hc two_pos.le)

theorem radius_upper (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i))
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ i, localEnergy (par N α (V i)) (phys N α (V i) (S i)) ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, rad α (V i) (S i) ≤ R := by
  have hv := h.valid hd
  have ht : Tendsto (fun i => amp (V i) 1) atTop (𝓝 (amp v 1)) := by
    have hp : Tendsto (fun i => p (V i)) atTop (𝓝 (p v)) := hv.p_cont.tendsto.comp hV
    have hr : Tendsto (fun i => ρ (V i)) atTop (𝓝 (ρ v)) := hv.ρ_cont.tendsto.comp hV
    simp only [amp,mul_one,one_div]
    exact hr.rpow (hp.inv₀ hv.p_pos.ne') (Or.inl hv.ρ_pos.ne')
  have hh : Tendsto (fun _ : ℕ => 2*C) atTop (𝓝 (2*C)) := tendsto_const_nhds
  have hc' : Tendsto (fun i => (2*C)/(ω N * (amp (V i) 1)^2)) atTop
      (𝓝 (2*C/(ω N * (amp v 1)^2))) :=
    hh.div ((ht.pow 2).const_mul (ω N))
      (mul_pos (ω_pos N) (pow_pos (hv.amp_pos (t:=1) zero_lt_one) 2)).ne'
  exact seq_bound (f:=fun i => rad α (V i) (S i)) (hc'.rpow_const (p:=(N:ℝ)⁻¹) (Or.inr (inv_pos.mpr h.npos).le))
    (Eventually.of_forall fun i => radius_le_single h (hS i) hC (hc i))

theorem lambda_upper (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i))
    {R : ℝ} (hr : ∀ i, rad α (V i) (S i) ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, (S i).2 ≤ L := by
  have hv := h.valid hd
  have hc := ((hv.ρ_cont.tendsto.comp hV).const_mul (R^α)).div (hv.b_cont.tendsto.comp hV)
    hv.b_pos.ne'
  apply seq_bound hc
  filter_upwards with i
  have hi := h.valid (hS i).1
  change (S i).2 ≤ R^α*ρ (V i)/b (V i)
  rw [le_div_iff₀ hi.b_pos,← div_le_iff₀ hi.ρ_pos,← hi.rad_power h.pos (hS i).shape.pos]
  exact Real.rpow_le_rpow ((hS i).rad_pos h).le (hr i) h.pos.le

theorem Shape.norm_eq (hs : Shape s) : ‖s.1‖ = s.1 (atI 0) := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (hs.positive _).le]
    intro r
    rw [Real.norm_eq_abs,abs_of_pos (hs.positive _)]
    exact hs.max r
  · exact (le_abs_self _).trans (s.1.norm_coe_le_norm _)

theorem curve_upper (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i))
    {B : ℝ} (hB : 0 < B) (hb : ∀ i, amp (V i) ((S i).1 (atI 0)) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖(S i).1‖ ≤ C := by
  have hv := h.valid hd
  have hc := (tendsto_const_nhds.rpow (hv.p_cont.tendsto.comp hV) (Or.inl hB.ne')).div
    (hv.ρ_cont.tendsto.comp hV) hv.ρ_pos.ne'
  apply seq_bound hc
  filter_upwards with i
  have hi := h.valid (hS i).1
  have hs := (hS i).shape
  change ‖(S i).1‖ ≤ B^(p (V i))/ρ (V i)
  rw [hs.norm_eq,le_div_iff₀' hi.ρ_pos,← hi.amp_p (hs.positive _).le]
  exact Real.rpow_le_rpow (hi.amp_pos (hs.positive _)).le (hb i) hi.p_pos.le

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {R : ℝ}

def K0 (N : ℕ) (α : ℝ) (x : Space N) : ℝ := rieszKernel N α (0-x)

theorem Range.K0_nonneg (h : Range N α) (x : Space N) : 0 ≤ K0 N α x :=
  rieszKernel_nonneg h.pos h.lt _

theorem Range.K0_int (h : Range N α) (ht : ((N:ℝ)-α)*t < (N:ℝ)) (R : ℝ) :
    Integrable (fun y => (K0 N α y)^t) (coreMeasure N R) := by
  have hm : Measurable (K0 N α) :=
    (rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using h.dim
  have hs : ((N:ℝ)-α)*t < (Module.finrank ℝ (Space N):ℝ) := by simpa [Space] using ht
  apply integrableOn_ball_of_norm_le_rpow hdim hs (C:=(rieszConstant N α)^t)
    ?_ ((hm.pow measurable_const).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (h.K0_nonneg x) _)]
  rw [show K0 N α x = ‖K0 N α x‖ by rw [Real.norm_eq_abs,abs_of_nonneg (h.K0_nonneg x)]]
  rw [K0,norm_rieszKernel_rpow h.pos h.lt,zero_sub,norm_neg,
    show (α-(N:ℝ))*t = -(((N:ℝ)-α)*t) by ring]

def peak (v : P) (s : Y) : ℝ := amp v (s.1 (atI 0))

theorem Shape.peak_pos (hs : Shape s) (hv : Valid v) : 0 < peak v s :=
  hv.amp_pos (hs.positive _)

theorem actual.center (hs : actual N α v s) (h : Range N α) :
    potential (par N α v) (phys N α v s) 0 = boundaryNonlinearity (p v) (q v) (peak v s) := by
  let : NeZero N := ⟨Nat.ne_of_gt h.dim⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  obtain ⟨T,ht,_⟩ := h.kernel he
  have hz : index (rad α v s) (0:Space N) = atI 0 := by
    rw [← atI_index (hs.rad_pos h),norm_zero,zero_div]
  rw [phys_potential h hs.1 hs.shape he ht (mem_ball_self (hs.rad_pos h)),hz,
    ← ((hs.stat h he ht).2.1 (atI 0)).2,peak,
    (h.valid hs.1).boundary (hs.shape.positive _)]

theorem actual.peak_power (hs : actual N α v s) (h : Range N α) {d : ℝ}
    (hd : 0 < d) (hdp : d < p v) (hc : t.HolderConjugate (q v/d))
    (ht : ((N:ℝ)-α)*t < (N:ℝ)) (hr : rad α v s ≤ R) :
    (peak v s)^(q v - p v - (p v - d)) ≤
      (∫ y, (K0 N α y)^t ∂coreMeasure N R) + localLq (q v) (phys N α v s) := by
  have hv := h.valid hs.1
  have hp := hs.shape.peak_pos hv
  let M := peak v s
  let u := phys N α v s
  have hI : Integrable (absPow (q v) u) volume :=
    (hs.ground h).isSolution.1.localLq_integrable hv.q_pos
  have hK := h.K0_int ht R
  have hQ : Integrable (absPow (q v) u) (coreMeasure N R) := hI.restrict
  have hu : ∫ y, absPow (q v) u y ∂coreMeasure N R ≤ localLq (q v) u :=
    setIntegral_le_integral hI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.rpow_sub hp,div_le_iff₀' (Real.rpow_pos_of_pos hp (p v-d))]
  calc
    M^(q v-p v) ≤ potential (par N α v) u 0 := by
      rw [hs.center h,boundaryNonlinearity]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hp.le _)
    _ = ∫ y, K0 N α y * |u y|^(p v) ∂coreMeasure N R := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hy' := hr.trans (not_lt.mp (mt mem_ball_zero_iff.mpr hy))
      unfold u
      rw [phys_outside hy',abs_zero,Real.zero_rpow hv.p_pos.ne',mul_zero]
    _ ≤ ∫ y, M^(p v-d) * ((K0 N α y)^t + absPow (q v) u y) ∂coreMeasure N R := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
        mul_nonneg (h.K0_nonneg y) (Real.rpow_nonneg (abs_nonneg _) _))
        ((hK.add hQ).const_mul _) ?_
      filter_upwards with y
      have hb := phys_bounds (α:=α) hv hs.shape y
      exact young_gain hv.q_pos hd hdp hc (h.K0_nonneg y) (abs_nonneg _)
        (by rw [abs_of_nonneg hb.1]; exact hb.2)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hK hQ]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (Real.rpow_nonneg hp.le _)

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {V : ℕ → P} {S : ℕ → Y}

theorem varying_gain (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i)) :
    ∃ (t g : ℝ) (d : ℕ → ℝ), ((N:ℝ)-α)*t < (N:ℝ) ∧ 0 < g ∧
    Tendsto (fun i => q (V i)-p (V i)-(p (V i)-d i)) atTop (𝓝 g) ∧
    (∀ᶠ i in atTop, 0 < d i ∧ d i < p (V i) ∧ t.HolderConjugate (q (V i)/d i)) := by
  obtain ⟨a,t,ha,hap,hgap,hc,ht⟩ := gain (h.par_adm hd)
  have hv := h.valid hd
  let c := q v/a
  have hc0 : 0 < c := div_pos hv.q_pos ha
  let d := fun i => q (V i)/c
  have hp : Tendsto (fun i => p (V i)) atTop (𝓝 (p v)) := hv.p_cont.tendsto.comp hV
  have hq : Tendsto (fun i => q (V i)) atTop (𝓝 (q v)) := hv.q_cont.tendsto.comp hV
  have hd' : Tendsto d atTop (𝓝 a) := by
    have hq' := hq.div_const c
    rwa [show q v/c = a by unfold c; exact div_div_cancel₀ hv.q_pos.ne'] at hq'
  refine ⟨t,q v-p v-(p v-a),d,ht,sub_pos.mpr hgap,(hq.sub hp).sub (hp.sub hd'),?_⟩
  filter_upwards [(hp.sub hd').eventually_const_lt (sub_pos.mpr hap)] with i hi
  have hiq := (h.valid (hS i).1).q_pos
  refine ⟨div_pos hiq hc0,sub_pos.mp hi,?_⟩
  rw [show q (V i)/d i = c by unfold d; exact div_div_cancel₀ hiq.ne']
  exact hc

theorem peak_upper (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i))
    {C R : ℝ} (hC : 0 < C)
    (hc : ∀ i, localEnergy (par N α (V i)) (phys N α (V i) (S i)) ≤ C)
    (hr : ∀ i, rad α (V i) (S i) ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, peak (V i) (S i) ≤ B := by
  obtain ⟨t,g,d,ht,hg,hgt,hgd⟩ := varying_gain h hd hV hS
  have hv := h.valid hd
  let K := ∫ y, (K0 N α y)^t ∂coreMeasure N R
  have hK : 0 ≤ K := integral_nonneg fun y => Real.rpow_nonneg (h.K0_nonneg y) _
  have hq : Tendsto (fun i => q (V i)) atTop (𝓝 (q v)) := hv.q_cont.tendsto.comp hV
  have hB := ((hq.mul_const C).const_add K).rpow (hgt.inv₀ hg.ne')
    (Or.inl (add_pos_of_nonneg_of_pos hK (mul_pos hv.q_pos hC)).ne')
  refine seq_bound (f:=fun i => peak (V i) (S i)) hB ?_
  filter_upwards [hgd,hgt.eventually_const_lt hg] with i hi hgi
  have hv' := h.valid (hS i).1
  have hp := (hS i).shape.peak_pos hv'
  apply (Real.le_rpow_inv_iff_of_pos hp.le
    (add_nonneg hK (mul_pos hv'.q_pos hC).le) hgi).mpr
  exact ((hS i).peak_power h hi.1 hi.2.1 hi.2.2 ht (hr i)).trans
    (add_le_add le_rfl (((hS i).q_cost h).trans (mul_le_mul_of_nonneg_left (hc i) hv'.q_pos.le)))

theorem seq_upper (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : ∀ i, actual N α (V i) (S i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖(S i).1‖ ≤ C ∧ (S i).2 ≤ C := by
  obtain ⟨C,hC,hc⟩ := local_upper h hd (fun i => (hS i).1) hV (fun i => (hS i).ground h)
  obtain ⟨R,_,hr⟩ := radius_upper h hd hV hS hC hc
  obtain ⟨B,hB,hb⟩ := peak_upper h hd hV hS hC hc hr
  obtain ⟨L,_,hl⟩ := lambda_upper h hd hV hS hr
  obtain ⟨M,hM,hm⟩ := curve_upper h hd hV hS hB hb
  exact ⟨max M L,hM.trans_le (le_max_left _ _),fun i =>
    ⟨(hm i).trans (le_max_left _ _),(hl i).trans (le_max_right _ _)⟩⟩

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

theorem separated {A B : Type} [MetricSpace A] [MetricSpace B] {K : Set A}
    (hk : IsCompact K) {f : A → B} (hc : ContinuousOn f K) (hi : InjOn f K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < δ → dist x y < ε := by
  let S := K ×ˢ K ∩ {p : A × A | ε ≤ dist p.1 p.2}
  let d := fun p : A × A => dist (f p.1) (f p.2)
  have hs : IsCompact S :=
    (hk.prod hk).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have h1 : MapsTo Prod.fst S K := fun _ h => h.1.1
  have h2 : MapsTo Prod.snd S K := fun _ h => h.1.2
  have hd : ContinuousOn d S :=
    continuous_dist.comp_continuousOn ((hc.comp continuous_fst.continuousOn h1).prodMk
      (hc.comp continuous_snd.continuousOn h2))
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hn hd
    refine ⟨d z,dist_pos.mpr (fun hh => ?_),?_⟩
    · have heq := hi hz.1.1 hz.1.2 hh
      exact ((he.trans_le hz.2).ne (dist_eq_zero.mpr heq).symm)
    · intro x hx y hy hxy
      exact lt_of_not_ge (fun h => hxy.not_ge (hmin (a:=(x,y)) ⟨⟨hx,hy⟩,h⟩))
  · exact ⟨1,one_pos,fun x hx y hy _ => lt_of_not_ge
      (fun h => hn ⟨(x,y),⟨hx,hy⟩,h⟩)⟩

def chart (z : P × ℝ) := (z.1,F z.1 z.2)

theorem chart_uniform {K : Set P} (hk : IsCompact K) (hv : ∀ v ∈ K, Valid v)
    (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K ×ˢ Icc (1:ℝ) B, ∀ y ∈ K ×ˢ Icc (1:ℝ) B,
      dist (chart x) (chart y) < δ → dist x y < ε := by
  apply separated (hk.prod isCompact_Icc) _ _ he
  · intro z hz
    exact (continuousAt_fst.prodMk ((hv z.1 hz.1).cont_F
      (zero_lt_one.trans_le hz.2.1))).continuousWithinAt
  · rintro ⟨v,x⟩ ⟨hv',hx⟩ ⟨w,y⟩ ⟨_,hy⟩ heq
    have h : v = w := congrArg Prod.fst heq
    subst w
    exact Prod.ext rfl ((hv v hv').F_strict.injOn
      (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) (congrArg Prod.snd heq))

variable {V : ℕ → P} {S : ℕ → Y} {T : E →L[ℝ] E}

theorem grouped_cauchy (hV : Tendsto V atTop (𝓝 v)) (hv : Valid v) (hva : ∀ i, Valid (V i))
    (hs : ∀ i, Shape (S i)) (hz : ∀ i, stat T (V i) (S i))
    {C : ℝ} (hc : ∀ i, ‖(S i).1‖ ≤ C)
    (hF : CauchySeq (fun i => (V i, (S i).2 • T (S i).1))) :
    CauchySeq (fun i => (S i).1) := by
  let K := insert v (Set.range V)
  have hvalid : ∀ w ∈ K, Valid w := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact hv
    · exact hva i
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := chart_uniform hV.isCompact_insert_range hvalid C (half_pos he)
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hF δ hδ
  refine ⟨k,fun m hm n hn => ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [ContinuousMap.dist_le (half_pos he).le]
  intro r
  have mem (i : ℕ) : (V i,(S i).1 r) ∈ K ×ˢ Icc (1:ℝ) C :=
    ⟨Or.inr ⟨i,rfl⟩,(hs i).floor r,
      (le_abs_self _).trans (((S i).1.norm_coe_le_norm r).trans (hc i))⟩
  have hf : dist (chart (V m,(S m).1 r)) (chart (V n,(S n).1 r)) < δ := by
    have h' := hk m hm n hn
    rw [Prod.dist_eq,max_lt_iff] at h'
    rw [Prod.dist_eq]
    change max (dist (V m) (V n)) (dist (F (V m) ((S m).1 r)) (F (V n) ((S n).1 r))) < δ
    rw [((hz m).2.1 r).2,((hz n).2.1 r).2]
    exact max_lt h'.1 ((ContinuousMap.dist_apply_le_dist r).trans_lt h'.2)
  have h' := hd _ (mem m) _ (mem n) hf
  rw [Prod.dist_eq,max_lt_iff] at h'
  exact h'.2.le

theorem extract_curve (hV : Tendsto V atTop (𝓝 v)) (hv : Valid v) (hva : ∀ i, Valid (V i))
    (hs : ∀ i, Shape (S i)) (hz : ∀ i, stat T (V i) (S i))
    {C : ℝ} (hc : ∀ i, ‖(S i).1‖ ≤ C ∧ (S i).2 ≤ C) (ht : IsCompactOperator T) :
    ∃ (φ : ℕ → ℕ) (s : Y), StrictMono φ ∧ Tendsto (S ∘ φ) atTop (𝓝 s) := by
  obtain ⟨K,hK,hTK⟩ := ht.image_closedBall_subset_compact (f:=T.toLinearMap) C
  have hm (i : ℕ) : ((S i).2,T (S i).1) ∈ Icc (0:ℝ) C ×ˢ K := by
    refine ⟨⟨(hs i).pos.le,(hc i).2⟩,hTK ⟨(S i).1,?_,rfl⟩⟩
    rw [mem_closedBall,dist_zero_right]
    exact (hc i).1
  obtain ⟨z,_,φ,hφ,hz'⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x:=fun i => ((S i).2,T (S i).1)) hm
  have hV' := hV.comp hφ.tendsto_atTop
  have hL : Tendsto (fun i => (S (φ i)).2) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hz'
  have hQ : Tendsto (fun i => T (S (φ i)).1) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hz'
  have hC := grouped_cauchy (S:=S ∘ φ) hV' hv (fun i => hva (φ i))
    (fun i => hs (φ i)) (fun i => hz (φ i)) (fun i => (hc (φ i)).1)
    (hV'.prodMk_nhds (hL.smul hQ)).cauchySeq
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨φ,(g,z.1),hφ,hg.prodMk_nhds hL⟩

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {V : ℕ → P} {S : ℕ → Y} {T : E →L[ℝ] E}

theorem curve_limit (hS : Tendsto S atTop (𝓝 s)) :
    Tendsto (fun i => (S i).1) atTop (𝓝 s.1) := (continuous_fst.tendsto s).comp hS

theorem factor_limit (hS : Tendsto S atTop (𝓝 s)) :
    Tendsto (fun i => (S i).2) atTop (𝓝 s.2) := (continuous_snd.tendsto s).comp hS

theorem point_limit (hS : Tendsto S atTop (𝓝 s)) (r : Segment) :
    Tendsto (fun i => (S i).1 r) atTop (𝓝 (s.1 r)) :=
  (curve_limit hS).eval tendsto_const_nhds

theorem field_limit (hS : Tendsto S atTop (𝓝 s)) (T : E →L[ℝ] E) (r : Segment) :
    Tendsto (fun i => (S i).2 * T (S i).1 r) atTop (𝓝 (s.2*T s.1 r)) :=
  (factor_limit hS).mul (((T.continuous.tendsto s.1).comp (curve_limit hS)).eval
    (tendsto_const_nhds (x:=r)))

theorem shape_limit (hS : Tendsto S atTop (𝓝 s)) (hs : ∀ i, Shape (S i))
    (hz : ∀ i, stat T (V i) (S i)) : Shape s := by
  constructor
  · have h : s.2 * T s.1 (atI 1) = 1 :=
      tendsto_nhds_unique_of_eventuallyEq (field_limit hS T (atI 1)) tendsto_const_nhds
        (Eventually.of_forall fun i => (hz i).edge.symm)
    have hp : 0 ≤ s.2 := ge_of_tendsto' (factor_limit hS) (fun i => (hs i).pos.le)
    exact hp.lt_of_ne (fun he => by rw [← he,zero_mul] at h; exact zero_ne_one h)
  · exact fun r => ge_of_tendsto' (point_limit hS r) (fun i => (hs i).floor r)
  · exact tendsto_nhds_unique_of_eventuallyEq (point_limit hS _) tendsto_const_nhds
      (Eventually.of_forall fun i => (hs i).edge)
  · exact fun x y hxy => le_of_tendsto_of_tendsto' (point_limit hS y) (point_limit hS x)
      (fun i => (hs i).anti hxy)

theorem scalar_limit {a : ℕ → ℝ} (hv : Valid v) (hV : Tendsto V atTop (𝓝 v))
    (ht : 0 < t) (ha : Tendsto a atTop (𝓝 t)) :
    Tendsto (fun i => F (V i) (a i)) atTop (𝓝 (F v t)) := by
  have h1 : Tendsto (fun i => (V i).1) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp hV
  have h2 : Tendsto (fun i => (V i).2) atTop (𝓝 v.2) := (continuous_snd.tendsto v).comp hV
  have hm : Tendsto (fun i => mix (V i)) atTop (𝓝 (mix v)) := hv.mix_cont.tendsto.comp hV
  exact (hm.mul (ha.rpow (h1.sub_const 1) (Or.inl ht.ne'))).add
    ((hm.const_sub 1).mul (ha.rpow (h2.sub_const 1) (Or.inl ht.ne')))

theorem stat_limit (hv : Valid v) (hV : Tendsto V atTop (𝓝 v))
    (hS : Tendsto S atTop (𝓝 s)) (hs : Shape s) (hz : ∀ i, stat T (V i) (S i)) :
    stat T v s := by
  refine ⟨hs.pos,fun r => ⟨hs.positive r,?_⟩,hs.edge⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (scalar_limit hv hV (hs.positive r) (point_limit hS r)) (field_limit hS T r)
    (Eventually.of_forall fun i => ((hz i).2.1 r).2)

theorem amp_limit {a : ℕ → ℝ} (hv : Valid v) (hV : Tendsto V atTop (𝓝 v))
    (ht : 0 < t) (ha : Tendsto a atTop (𝓝 t)) :
    Tendsto (fun i => amp (V i) (a i)) atTop (𝓝 (amp v t)) := by
  have hr : Tendsto (fun i => ρ (V i)) atTop (𝓝 (ρ v)) := hv.ρ_cont.tendsto.comp hV
  have hp : Tendsto (fun i => p (V i)) atTop (𝓝 (p v)) := hv.p_cont.tendsto.comp hV
  simp only [amp,one_div]
  exact (hr.mul ha).rpow (hp.inv₀ hv.p_pos.ne') (Or.inl (mul_pos hv.ρ_pos ht).ne')

theorem rad_limit (hv : Valid v) (hV : Tendsto V atTop (𝓝 v))
    (hs : Shape s) (hS : Tendsto S atTop (𝓝 s)) :
    Tendsto (fun i => rad α (V i) (S i)) atTop (𝓝 (rad α v s)) := by
  have hr : Tendsto (fun i => ρ (V i)) atTop (𝓝 (ρ v)) := hv.ρ_cont.tendsto.comp hV
  have hb : Tendsto (fun i => b (V i)) atTop (𝓝 (b v)) := hv.b_cont.tendsto.comp hV
  exact (((factor_limit hS).mul hb).div hr hv.ρ_pos.ne').rpow_const
    (Or.inl (div_pos (mul_pos hs.pos hv.b_pos) hv.ρ_pos).ne')

theorem common_env (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s))
    (hs : Shape s) (ha : ∀ i, actual N α (V i) (S i)) :
    ∃ R M, Env R M (phys N α v s) ∧ ∀ i, Env R M (phys N α (V i) (S i)) := by
  have hv := h.valid hd
  have hr := rad_limit (α:=α) hv hV hs hS
  have hm := amp_limit hv hV (hs.positive _) (point_limit hS (atI 0))
  obtain ⟨R,hR⟩ := hr.bddAbove_range
  obtain ⟨M,hM⟩ := hm.bddAbove_range
  exact ⟨R,M,(hs.env hv).expand (le_of_tendsto' hr (fun i => hR ⟨i,rfl⟩))
      (le_of_tendsto' hm (fun i => hM ⟨i,rfl⟩)),fun i =>
    ((ha i).shape.env (h.valid (ha i).1)).expand (hR ⟨i,rfl⟩) (hM ⟨i,rfl⟩)⟩

theorem physical_limit (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s)) (hs : Shape s) :
    ∀ᵐ x ∂volume, Tendsto (fun i => phys N α (V i) (S i) x) atTop (𝓝 (phys N α v s x)) := by
  let : NeZero N := ⟨Nat.ne_of_gt h.dim⟩
  have hv := h.valid hd
  have hr := rad_limit (α:=α) hv hV hs hS
  have h0 : 0 < rad α v s := hv.rad_pos hs.pos
  have hae : ∀ᵐ x ∂(volume : Measure (Space N)), ‖x‖ ≠ rad α v s := by
    rw [ae_iff]
    simpa only [not_not,Metric.sphere,dist_zero_right] using
      (Measure.addHaar_sphere volume (0:Space N) (rad α v s))
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · have ht := (atI_cont.tendsto _).comp ((tendsto_const_nhds (x:=‖x‖)).div hr h0.ne')
    have hu := amp_limit hv hV (hs.positive _) ((curve_limit hS).eval ht)
    rw [phys,ite_eq_left hx]
    refine hu.congr' ?_
    filter_upwards [hr.eventually_const_lt hx] with i hi
    exact (ite_eq_left hi).symm
  · rw [phys_outside hx.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_lt_const hx] with i hi
    exact (phys_outside hi.le).symm

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {V : ℕ → P} {S : ℕ → Y}

theorem actual_limit (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s))
    (ha : ∀ i, actual N α (V i) (S i)) : actual N α v s := by
  let : NeZero N := ⟨Nat.ne_of_gt h.dim⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  obtain ⟨T,ht,_⟩ := h.kernel he
  have hv := h.valid hd
  have hz (i : ℕ) := (ha i).stat h he ht
  have hs := shape_limit hS (fun i => (ha i).shape) hz
  have hstat := stat_limit hv hV hS hs hz
  obtain ⟨R,M,hu,hf⟩ := common_env h hd hV hS hs ha
  have ht' := physical_limit h hd hV hS hs
  have hds (i : ℕ) := (ha i).1
  have hgs (i : ℕ) := (ha i).ground h
  have hA : AdmissibleFunction (par N α v) (phys N α v s) := hu.adm _
  have hn := phys_nonzero (N:=N) (α:=α) hv hs
  have hp := pohozaev_limit h hd hds hf hA hV ht'
    (fun i => (hgs i).isPohozaevCompetitor.2.2)
  have hc : IsPohozaevCompetitor (par N α v) (phys N α v s) := ⟨hA,hn,hp⟩
  have hsol : IsSolution (par N α v) (phys N α v s) :=
    ⟨hA,hu.nonneg,hn,hstat.equation h hd hs he ht⟩
  refine ⟨hd,hs.pos,hs.floor,hs.edge,hs.anti,target_of_ground
    (m:=par N α v) ⟨h.par_adm hd,hsol,hc,?_⟩⟩
  obtain ⟨s₀,hs₀⟩ := h.exists_actual hd
  have hg := hs₀.ground h
  obtain ⟨c,hct,hc'⟩ := local_comparison h hd hds hV (hs₀.shape.env hv) hg.isPohozaevCompetitor
  have hu' := local_limit (α:=α) hf (fun i => h.valid (hds i)) hv hV ht'
  have hle := le_of_tendsto_of_tendsto' hu' hct (fun i => hc' i _ (hgs i))
  intro w hw
  refine le_trans ?_ (hg.minimizes w hw)
  rw [energy_at (h.par_adm hd) hc,energy_at (h.par_adm hd) hg.isPohozaevCompetitor]
  exact mul_le_mul_of_nonneg_left hle (div_pos h.pos (add_pos h.npos h.pos)).le

theorem actual_extract (h : Range N α) (hd : v ∈ D N α)
    (hV : Tendsto V atTop (𝓝 v)) (ha : ∀ i, actual N α (V i) (S i)) :
    ∃ (φ : ℕ → ℕ) (s : Y), StrictMono φ ∧ actual N α v s ∧ Tendsto (S ∘ φ) atTop (𝓝 s) := by
  let : NeZero N := ⟨Nat.ne_of_gt h.dim⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  obtain ⟨T,ht,hT⟩ := h.kernel he
  obtain ⟨_,_,hc⟩ := seq_upper h hd hV ha
  obtain ⟨φ,s,hφ,hS⟩ := extract_curve hV (h.valid hd) (fun i => h.valid (ha i).1)
    (fun i => (ha i).shape) (fun i => (ha i).stat h he ht) hc hT
  exact ⟨φ,s,hφ,actual_limit h hd (hV.comp hφ.tendsto_atTop) hS (fun i => ha (φ i)),hS⟩

def graph (N : ℕ) (α : ℝ) (K : Set P) : Set (P × Y) :=
  {z | z.1 ∈ K ∧ actual N α z.1 z.2}

theorem Range.compact (h : Range N α) {K : Set P} (hk : IsCompact K) (hd : K ⊆ D N α) :
    IsCompact (graph N α K) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro Z hZ
  obtain ⟨v,hv,φ,hφ,hV⟩ := hk.tendsto_subseq (x:=fun i => (Z i).1) (fun i => (hZ i).1)
  obtain ⟨ψ,s,hψ,hs,hS⟩ := actual_extract (S:=fun i => (Z (φ i)).2) h (hd hv)
    hV (fun i => (hZ (φ i)).2)
  exact ⟨(v,s),⟨hv,hs⟩,φ ∘ ψ,hφ.comp hψ,(hV.comp hψ.tendsto_atTop).prodMk_nhds hS⟩

theorem actual.energy_eq (hs : actual N α v s) {s' : Y} (hs' : actual N α v s')
    (h : Range N α) : en α v (phys N α v s) = en α v (phys N α v s') := by
  rw [en_eq,en_eq]
  exact le_antisymm ((hs.ground h).minimizes _ (hs'.ground h).isPohozaevCompetitor)
    ((hs'.ground h).minimizes _ (hs.ground h).isPohozaevCompetitor)

theorem actual.min_eq (hs : actual N α v s) (h : Range N α) :
    minEnergy N α v = en α v (phys N α v s) := by
  have he : {r : ℝ | ∃ w, actual N α v w ∧ en α v (phys N α v w)=r} =
      {en α v (phys N α v s)} := by
    ext r
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw.energy_eq hs h
    · rintro rfl
      exact ⟨s,hs,rfl⟩
  rw [minEnergy,he,csInf_singleton]

theorem en_limit (h : Range N α) (hs : actual N α v s)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s))
    (ha : ∀ i, actual N α (V i) (S i)) :
    Tendsto (fun i => en α (V i) (phys N α (V i) (S i))) atTop
      (𝓝 (en α v (phys N α v s))) := by
  obtain ⟨_,_,_,hf⟩ := common_env h hs.1 hV hS hs.shape ha
  have ht := physical_limit h hs.1 hV hS hs.shape
  have hc := local_limit (α:=α) hf (fun i => h.valid (ha i).1) (h.valid hs.1) hV ht
  rw [en_eq,energy_at (h.par_adm hs.1) (hs.ground h).isPohozaevCompetitor]
  refine (hc.const_mul (α/((N:ℝ)+α))).congr' (Eventually.of_forall fun i => ?_)
  exact ((en_eq α (V i) _).trans
    (energy_at (h.par_adm (ha i).1) ((ha i).ground h).isPohozaevCompetitor)).symm

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {V : ℕ → P} {S : ℕ → Y}

theorem Range.nearby (h : Range N α) (hd : v ∈ D N α) {Q : P → Y → Prop}
    (hq : ∀ (s : Y), actual N α v s → ∀ (V : ℕ → P) (S : ℕ → Y),
      Tendsto V atTop (𝓝 v) → Tendsto S atTop (𝓝 s) →
      (∀ i, actual N α (V i) (S i)) → ∀ᶠ i in atTop, Q (V i) (S i)) :
    ∀ᶠ w in 𝓝 v, ∀ t, actual N α w t → Q w t := by
  by_contra hbad
  obtain ⟨V,hV,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  push Not at hb
  choose S ha hm using hb
  obtain ⟨φ,s,hφ,hs,hS⟩ := actual_extract h hd hV ha
  obtain ⟨i,hi⟩ := (hq s hs (V ∘ φ) (S ∘ φ) (hV.comp hφ.tendsto_atTop) hS
    (fun i => ha (φ i))).exists
  exact hm (φ i) hi

theorem Range.cont_min (h : Range N α) : ContinuousOn (minEnergy N α) (D N α) := by
  intro v hd
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_def]
  intro U hU
  have hb : ∀ᶠ w in 𝓝 v, ∀ t, actual N α w t → en α w (phys N α w t) ∈ U := by
    refine h.nearby hd ?_
    intro s hs V S hV hS ha
    rw [hs.min_eq h] at hU
    exact (en_limit h hs hV hS ha).eventually hU
  filter_upwards [hb,(D_open N α).mem_nhds hd] with w hw hd'
  obtain ⟨t,ht⟩ := h.exists_actual hd'
  change minEnergy N α w ∈ U
  rw [ht.min_eq h]
  exact hw t ht

theorem uniform_amp (h : Range N α) (hs : actual N α v s)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s))
    (ha : ∀ i, actual N α (V i) (S i)) :
    TendstoUniformly (fun i r => amp (V i) ((S i).1 r)) (fun r => amp v (s.1 r)) atTop := by
  let Z := fun i => (V i,S i)
  let K := insert (v,s) (Set.range Z)
  have hz : Tendsto Z atTop (𝓝 (v,s)) := hV.prodMk_nhds hS
  have hk : IsCompact K := hz.isCompact_insert_range
  have hka (z : P × Y) (h : z ∈ K) : actual N α z.1 z.2 := by
    rcases h with rfl|⟨i,rfl⟩
    · exact hs
    · exact ha i
  let A := fun x : (P × Y) × Segment => amp x.1.1 (x.1.2.1 x.2)
  have hc : ContinuousOn A (K ×ˢ univ) := by
    intro z hx
    have ha' := hka z.1 hx.1
    have hf : ContinuousAt (fun x : (P × Y) × Segment => (x.1.1,x.1.2.1 x.2)) z :=
      continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.eval continuousAt_snd)
    exact (((h.valid ha'.1).cont_amp (ha'.shape.positive z.2)).comp'
      (f:=fun x : (P × Y) × Segment => (x.1.1,x.1.2.1 x.2)) (x:=z) hf).continuousWithinAt
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((hk.prod isCompact_univ).uniformContinuousOn_of_continuous hc) ε he
  filter_upwards [Metric.tendsto_nhds.mp hz δ hδ] with i hi
  intro r
  refine hd ((v,s),r) ⟨Or.inl rfl,mem_univ _⟩ (Z i,r) ⟨Or.inr ⟨i,rfl⟩,mem_univ _⟩ ?_
  rw [Prod.dist_eq,max_lt_iff,dist_self]
  exact ⟨(dist_comm _ _).trans_lt hi,hδ⟩

theorem diff_limit (h : Range N α) (hs : actual N α v s)
    (hV : Tendsto V atTop (𝓝 v)) (hS : Tendsto S atTop (𝓝 s))
    (ha : ∀ i, actual N α (V i) (S i)) {A : ℕ → ℝ} {a : ℝ}
    (ha' : 0 < a) (hA : ∀ i, 0 < A i) (ht : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun i => ∫ x, |phys N α (V i) (S i) x - phys N α v s x|^(A i))
      atTop (𝓝 0) := by
  obtain ⟨R,M,hu,hf⟩ := common_env h hs.1 hV hS hs.shape ha
  have hp := physical_limit h hs.1 hV hS hs.shape
  let d := fun i x => |phys N α (V i) (S i) x - phys N α v s x|
  have hd : ∀ᵐ x ∂volume, Tendsto (fun i => d i x) atTop (𝓝 0) := by
    filter_upwards [hp] with x hx
    simpa only [sub_self,abs_zero,d] using (hx.sub_const (phys N α v s x)).abs
  have hc := moment_limit (f:=d) (u:=fun _ => 0) (fun i => (hf i).diff hu) hA ha' ht hd
  simpa only [localLq,absPow,d,abs_abs,abs_zero,Real.zero_rpow ha'.ne',integral_zero,lebesgue]
    using hc

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {K : Set P}

theorem two_sided {A : Type} [TopologicalSpace A] {X : Set A} (hk : IsCompact X)
    (hne : X.Nonempty) (f : A → ℝ) (hc : ContinuousOn f X) (hp : ∀ x ∈ X, 0 < f x) :
    ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ X, a ≤ f x ∧ f x ≤ C := by
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hc
  obtain ⟨C,hC⟩ := hk.bddAbove_image hc
  exact ⟨f x,C,hp x hx,fun y hy => ⟨hmin hy,hC ⟨y,hy,rfl⟩⟩⟩

theorem Range.bounds (h : Range N α) (hne : K.Nonempty) (hk : IsCompact K)
    (hd : K ⊆ D N α) :
    ∃ a C : ℝ, 0<a ∧ a<C ∧ ∀ v ∈ K, ∀ s, actual N α v s →
      a ≤ s.2 ∧ s.2 ≤ C ∧ a ≤ rad α v s ∧ rad α v s ≤ C ∧
      a ≤ ρ v ∧ ρ v ≤ C ∧ a ≤ b v ∧ b v ≤ C ∧
      (∀ r : Segment, 1 ≤ s.1 r ∧ s.1 r ≤ C) := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨s,hs⟩ := h.exists_actual (hd hv)
  have hg := h.compact hk hd
  have hn : (graph N α K).Nonempty := ⟨(v,s),hv,hs⟩
  have hcρ : ContinuousOn (fun z : P × Y => ρ z.1) (graph N α K) :=
    fun z hz => ((h.valid hz.2.1).ρ_cont.comp' (f:=Prod.fst) (x:=z)
      continuousAt_fst).continuousWithinAt
  have hcb : ContinuousOn (fun z : P × Y => b z.1) (graph N α K) :=
    fun z hz => ((h.valid hz.2.1).b_cont.comp' (f:=Prod.fst) (x:=z)
      continuousAt_fst).continuousWithinAt
  have hcr : ContinuousOn (fun z : P × Y => rad α z.1 z.2) (graph N α K) := by
    intro z hz
    have hv' := h.valid hz.2.1
    have a : ContinuousAt (fun z : P × Y => ρ z.1) z :=
      hv'.ρ_cont.comp' (f:=Prod.fst) (x:=z) continuousAt_fst
    have c : ContinuousAt (fun z : P × Y => b z.1) z :=
      hv'.b_cont.comp' (f:=Prod.fst) (x:=z) continuousAt_fst
    exact (((continuousAt_snd.snd.mul c).div a hv'.ρ_pos.ne').rpow continuousAt_const
      (Or.inl (div_pos (mul_pos hz.2.shape.pos hv'.b_pos) hv'.ρ_pos).ne')).continuousWithinAt
  obtain ⟨a₁,B₁,ha₁,h₁⟩ := two_sided hg hn (fun z => z.2.2)
    continuous_snd.snd.continuousOn (fun _ hz => hz.2.shape.pos)
  obtain ⟨a₂,B₂,ha₂,h₂⟩ := two_sided hg hn _ hcr (fun _ hz => hz.2.rad_pos h)
  obtain ⟨a₃,B₃,ha₃,h₃⟩ := two_sided hg hn _ hcρ (fun _ hz => (h.valid hz.2.1).ρ_pos)
  obtain ⟨a₄,B₄,ha₄,h₄⟩ := two_sided hg hn _ hcb (fun _ hz => (h.valid hz.2.1).b_pos)
  obtain ⟨B₅,h₅⟩ := hg.bddAbove_image (f:=fun z => ‖z.2.1‖) continuous_snd.fst.norm.continuousOn
  let a := min (min a₁ a₂) (min a₃ a₄)
  let C := max (a+1) (max (max B₁ B₂) (max (max B₃ B₄) B₅))
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)
  have hac : a < C := (lt_add_one a).trans_le (le_max_left _ _)
  refine ⟨a,C,ha,hac,?_⟩
  intro w hw t ht
  have hz : (w,t) ∈ graph N α K := ⟨hw,ht⟩
  have q1 := h₁ _ hz
  have q2 := h₂ _ hz
  have q3 := h₃ _ hz
  have q4 := h₄ _ hz
  have q5 : ‖t.1‖ ≤ B₅ := h₅ ⟨(w,t),hz,rfl⟩
  refine ⟨le_trans ?_ q1.1,q1.2.trans ?_,le_trans ?_ q2.1,q2.2.trans ?_,
    le_trans ?_ q3.1,q3.2.trans ?_,le_trans ?_ q4.1,q4.2.trans ?_,
    fun r => ⟨ht.shape.floor _,(le_abs_self _).trans
      ((t.1.norm_coe_le_norm r).trans (q5.trans ?_))⟩⟩
  all_goals (simp only [C,a]; order)

theorem Range.equicontinuous (h : Range N α) (hk : IsCompact K) (hd : K ⊆ D N α)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ K, ∀ s, actual N α v s → ∀ x y : Segment,
      dist x y < δ → |s.1 x-s.1 y| < ε := by
  let g := fun z : (P × Y) × Segment => z.1.2.1 z.2
  have hc : Continuous g := continuous_fst.snd.fst.eval continuous_snd
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (((h.compact hk hd).prod isCompact_univ).uniformContinuousOn_of_continuous hc.continuousOn)
    ε he
  refine ⟨δ,hδ,?_⟩
  intro v hv s hs x y hxy
  rw [← Real.dist_eq]
  refine hu ((v,s),x) ⟨⟨hv,hs⟩,mem_univ _⟩ ((v,s),y) ⟨⟨hv,hs⟩,mem_univ _⟩ ?_
  rw [Prod.dist_eq,dist_self]
  exact max_lt hδ hxy

end Control057
end
end
