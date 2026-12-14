import Conjectures.Tfc.Tf035.Ground

namespace Tf035Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def width (N : ℕ) (α : ℝ) : ℝ := ((N:ℝ)-α)/(16*(N:ℝ))

structure Geo (N : ℕ) (α : ℝ) : Prop where
  hN : 2 ≤ N
  ha : 0 < α
  lt : α < (N:ℝ)

structure Zone (N : ℕ) (α p q : ℝ) : Prop extends Geo N α where
  hpδ : 2-width N α < p
  hp' : p < 2
  hq : 8+4*(N:ℝ)/α < q

abbrev Ground (α p q : ℝ) (u : Profile N) := IsGroundState ⟨N,α,p,q⟩ u
abbrev Pot (α p q : ℝ) (u : Profile N) := potential ⟨N,α,p,q⟩ u
def mom (q : ℝ) (u : Profile N) := massL2 u + localLq q u
def charge (α : ℝ) (p : ℝ) (u : Profile N) (x y : Space N) :=
  rieszKernel N α (x-y)*src p u y

theorem Geo.dim (h : Geo N α) : 1 ≤ N := le_trans (by decide) h.hN
theorem Geo.dim2 (h : Geo N α) : (2:ℝ) ≤ N := by exact_mod_cast h.hN
theorem Geo.n (h : Geo N α) : (0:ℝ) < N := by linarith [h.dim2]
theorem Geo.wp (h : Geo N α) : 0 < width N α :=
  div_pos (sub_pos.mpr h.lt) (mul_pos (by norm_num) h.n)
theorem Geo.wu (h : Geo N α) : width N α ≤ 1/16 := by
  rw [width,div_le_iff₀ (mul_pos (by norm_num) h.n)]
  linarith [h.ha]
theorem Geo.wn (h : Geo N α) : width N α * (N:ℝ) = ((N:ℝ)-α)/16 := by
  have hn := h.n.ne'
  unfold width
  field_simp
theorem Geo.coeff (h : Geo N α) : 0 < rieszConstant N α :=
  rieszConstant_pos h.ha h.lt

theorem Zone.hp (h : Zone N α p q) : 2-1/16 < p := by linarith [h.hpδ,h.wu]
theorem Zone.ppos (h : Zone N α p q) : 0 < p := by linarith [h.hp]
theorem Zone.q8 (h : Zone N α p q) : 8 < q := by
  have hα := h.ha
  have hn := h.n
  linarith [h.hq,show 0 < 4*(N:ℝ)/α by positivity]
theorem Zone.qpos (h : Zone N α p q) : 0 < q := by linarith [h.q8]

theorem mom_pos (hu : Ground α p q u) : 0 < mom q u := by
  exact add_pos_of_pos_of_nonneg (hu.isSolution.1.massL2_pos hu.isSolution.2.2.1)
    (localLq_nonneg q u)

theorem mom_i (hu : Ground α p q u) :
    Integrable (fun x => |u x|^2 + |u x|^q) volume :=
  hu.isSolution.1.massL2_integrable.add (hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos)

theorem mom_eq (hu : Ground α p q u) :
    (∫ x, |u x|^2 + |u x|^q) = mom q u := by
  have hf : Integrable (fun x => |u x|^2) volume := hu.isSolution.1.massL2_integrable
  have hg : Integrable (fun x => |u x|^q) volume :=
    hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos
  rw [integral_add hf hg]
  rfl

theorem ground_relation (h : Zone N α p q) (hu : Ground α p q u) :
    4 * width N α * massL2 u ≤ localLq q u ∧ localLq q u ≤ 2*massL2 u := by
  have hD := hu.isPohozaevCompetitor.cost_balance
  rw [hu.isSolution.nehari hu.isAdmissible] at hD
  change (N:ℝ)*(massL2 u/2+localLq q u/q) =
    ((N:ℝ)+α)*(massL2 u + localLq q u)/(2*p) at hD
  rw [eq_div_iff (ne_of_gt (show 0 < 2*p by linarith [h.ppos]))] at hD
  have he : ((N:ℝ)*p-(N:ℝ)-α)*massL2 u =
      ((N:ℝ)+α-2*(N:ℝ)*p/q)*localLq q u := by
    linear_combination hD
  have hn := h.n
  have h₁ : 8*(width N α * (N:ℝ)) ≤ (N:ℝ)*p-(N:ℝ)-α := by
    linarith [h.wn,mul_lt_mul_of_pos_right h.hpδ hn,h.lt]
  have h₂ : (N:ℝ)*p-(N:ℝ)-α ≤ (N:ℝ) := by nlinarith [h.hp',h.ha]
  have h₃ : (N:ℝ)/2 ≤ (N:ℝ)+α-2*(N:ℝ)*p/q := by
    have h₄ : 2*(N:ℝ)*p/q ≤ (N:ℝ)/2 :=
      (div_le_iff₀ h.qpos).mpr (by nlinarith [h.q8,h.hp'])
    linarith [h.ha]
  have h₄ : (N:ℝ)+α-2*(N:ℝ)*p/q ≤ 2*(N:ℝ) := by
    have hp := h.ppos
    have hq := h.qpos
    linarith [h.lt,show 0 < 2*(N:ℝ)*p/q by positivity]
  have hA := massL2_nonneg u
  have hB := localLq_nonneg q u
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_right h₁ hA,mul_le_mul_of_nonneg_right h₄ hB]
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_right h₂ hA,mul_le_mul_of_nonneg_right h₃ hB]

theorem component_lb (h : Zone N α p q) (hu : Ground α p q u) :
    width N α * mom q u ≤ massL2 u ∧ width N α * mom q u ≤ localLq q u := by
  obtain ⟨h₁,h₂⟩ := ground_relation h hu
  unfold mom
  have ha := massL2_nonneg u
  have hb := localLq_nonneg q u
  constructor
  · linarith [mul_le_mul_of_nonneg_right h.wu (add_nonneg ha hb)]
  · linarith [mul_le_mul_of_nonneg_right h.wu hb]

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
open Height033
namespace UniformWork35

theorem beta_id (h : Geo N α) : (N:ℝ) * beta N α = (N:ℝ)-α := by
  rw [beta,mul_sub,mul_one,mul_div_cancel₀ _ h.n.ne']

theorem beta_gt (h : Geo N α) : 0 < beta N α := by
  rw [beta,sub_pos]
  exact (div_lt_one h.n).mpr h.lt

theorem breadth_scale (h : Geo N α) (hL : 1 ≤ L) (hb : Bounds α p q L u) (t : ℝ) :
    breadth (unit p u) t = (∫ x, src p u x)⁻¹ * breadth (src p u) t := by
  let M := ∫ x, src p u x
  let s := M^(-(N:ℝ)⁻¹)
  have hM : 0 < M := (one_div_pos.mpr (zero_lt_one.trans_le hL)).trans_le hb.mass
  have hs : 0 < s := Real.rpow_pos_of_pos hM _
  have he : s^N = M⁻¹ := by
    rw [show s = M^(-(N:ℝ)⁻¹) by rfl,Real.rpow_neg hM.le,inv_pow,← Real.rpow_natCast,
      Real.rpow_inv_rpow hM.le h.n.ne']
  let Q := {x | t < src p u x}
  change (volume ((s⁻¹ • ·) ⁻¹' Q)).toReal = M⁻¹ * (volume Q).toReal
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hs.ne') Q,finrank_euclideanSpace_fin,
    inv_pow,inv_inv,abs_of_pos (pow_pos hs _),he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hM).le]

theorem ball_beta (h : Geo N α) (hr : 0 < r) :
    ((lebesgue N).real (ball (0:Space N) r)) ^ beta N α =
      r^((N:ℝ)-α) * unitVolume N ^ beta N α := by
  rw [ball_real_eq hr,Real.mul_rpow (pow_pos hr _).le (unitVolume_pos N).le,
    ← Real.rpow_natCast,← Real.rpow_mul hr.le,beta_id h]

theorem breadth_below (h : Geo N α) (hr : 0 < r)
    (hb : ∀ᵐ x ∂volume, t < u x → ‖x‖ < r) :
    superlevelDistribution u t ≠ ∞ ∧
    breadth u t ^ beta N α ≤ r^((N:ℝ)-α) * unitVolume N ^ beta N α := by
  have hv : superlevelDistribution u t ≤ lebesgue N (ball (0:Space N) r) := by
    apply measure_mono_ae
    filter_upwards [hb] with x hx
    exact fun hy => mem_ball_zero_iff.mpr (hx hy)
  have hv' : lebesgue N (ball (0:Space N) r) < ∞ := measure_ball_lt_top (μ:=volume)
  exact ⟨(hv.trans_lt hv').ne,
    (Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hv'.ne hv)
      (beta_gt h).le).trans_eq (ball_beta h hr)⟩

theorem breadth_above (h : Geo N α) (hr : 0 < r)
    (hn : superlevelDistribution u t ≠ ∞)
    (hb : ∀ᵐ x ∂volume, ‖x‖ < r → t < u x) :
    r^((N:ℝ)-α) * unitVolume N ^ beta N α ≤ breadth u t ^ beta N α := by
  have hv : lebesgue N (ball (0:Space N) r) ≤ superlevelDistribution u t := by
    apply measure_mono_ae
    filter_upwards [hb] with x hx
    exact fun hy => hx (mem_ball_zero_iff.mp hy)
  rw [← ball_beta h hr]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hn hv) (beta_gt h).le

theorem inverse_radius (h : Geo N α) (hc : 0 < c) :
    (c^(((N:ℝ)-α)⁻¹))^((N:ℝ)-α) = c :=
  Real.rpow_inv_rpow hc.le (sub_pos.mpr h.lt).ne'

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
open Height033
namespace UniformWork35

variable {d e : ℝ}

theorem raw_upper (h : Geo N α) (hL : 1 ≤ L) (hd : 0 < d) (ht : 0 < t)
    (hb : ∀ᵐ x ∂volume, u x^d * (1+‖x‖)^((N:ℝ)-α) ≤ L) :
    superlevelDistribution u t ≠ ∞ ∧
      t^d * breadth u t ^ beta N α ≤ L * unitVolume N ^ beta N α := by
  have hLp := zero_lt_one.trans_le hL
  have ht' := Real.rpow_pos_of_pos ht d
  have hB := sub_pos.mpr h.lt
  let r := (L/t^d)^(((N:ℝ)-α)⁻¹)
  have hr : 0 < r := by unfold r;positivity
  have he : r^((N:ℝ)-α) = L/t^d := inverse_radius h (div_pos hLp ht')
  have hsm : ∀ᵐ x ∂volume, t < u x → ‖x‖ < r := by
    filter_upwards [hb] with x hx
    intro hxu
    have hm := Real.rpow_le_rpow ht.le hxu.le hd.le
    have hg := (mul_le_mul_of_nonneg_right hm (show 0 ≤ (1+‖x‖)^((N:ℝ)-α)
      by positivity)).trans hx
    have hp : (1+‖x‖)^((N:ℝ)-α) ≤ r^((N:ℝ)-α) :=
      he.symm ▸ (le_div_iff₀ ht').mpr (by rw [mul_comm];exact hg)
    have hs := (Real.rpow_le_rpow_iff (by positivity) hr.le hB).mp hp
    linarith
  obtain ⟨hfin,hvol⟩ := breadth_below h hr hsm
  refine ⟨hfin,(mul_le_mul_of_nonneg_left hvol ht'.le).trans_eq ?_⟩
  rw [he,← mul_assoc,mul_div_cancel₀ _ ht'.ne']

theorem raw_lower (h : Geo N α) (hL : 1 ≤ L) (hd : 0 < d) (he : 0 < e)
    (ht : 0 < t) (hfin : superlevelDistribution u t ≠ ∞)
    (hn : NonnegativeAE u)
    (hb : ∀ᵐ x ∂volume, 1/L ≤ u x^d * (1+‖x‖)^((N:ℝ)-α))
    (hc : ∀ᵐ x ∂volume, ‖x‖ < 1/L → 1/L ≤ u x^e)
    (hs : t^e < 1/L) :
    (1/(L*(2*L)^((N:ℝ)-α))) * unitVolume N ^ beta N α ≤
      t^d * breadth u t ^ beta N α := by
  have hLp := zero_lt_one.trans_le hL
  have ht' := Real.rpow_pos_of_pos ht d
  have hB := sub_pos.mpr h.lt
  let R := ((1/L)/t^d)^(((N:ℝ)-α)⁻¹)
  let r := R/(2*L)
  have hR : 0 < R := by unfold R;positivity
  have hr : 0 < r := by unfold r;positivity
  have hR' : R^((N:ℝ)-α) = (1/L)/t^d := inverse_radius h (by positivity)
  have hr' : t^d * r^((N:ℝ)-α) = 1/(L*(2*L)^((N:ℝ)-α)) := by
    rw [show r = R/(2*L) by rfl,Real.div_rpow hR.le (by positivity),hR']
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (breadth_above h hr hfin ?_) ht'.le)
  · rw [← hr',mul_assoc]
  filter_upwards [hn,hb,hc] with x hn' hx hy
  intro hxr
  have hs' : ‖x‖*(2*L) < R := (lt_div_iff₀ (by positivity)).mp hxr
  by_contra! hxt
  by_cases hc' : ‖x‖ < 1/L
  · exact hs.not_ge ((hy hc').trans (Real.rpow_le_rpow hn' hxt he.le))
  have hc'' : 1 ≤ ‖x‖*L := (div_le_iff₀ hLp).mp (not_lt.mp hc')
  have hg : 1+‖x‖ < R := by nlinarith [norm_nonneg x]
  have hw := (Real.rpow_lt_rpow (by positivity) hg hB).trans_eq hR'
  have hm := Real.rpow_le_rpow hn' hxt hd.le
  have hv := hx.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [mul_comm] at hv
  exact (not_le.mpr ((lt_div_iff₀ ht').mp hw)) hv

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def ballCost (N : ℕ) (α : ℝ) :=
  interaction ⟨N,α,2,8⟩ (ballTrial N)

theorem ballCost_pos (h : Geo N α) : 0 < ballCost N α := by
  have ha : (⟨N,α,2,8⟩ : Parameters).IsAdmissible := by
    refine ⟨h.dim,h.ha,h.lt,?_,?_⟩
    · change ((N:ℝ)+α)/(N:ℝ) < 2
      exact (div_lt_iff₀ h.n).mpr (by linarith [h.lt])
    · change 2*(N:ℝ)*2/((N:ℝ)+α) < 8
      exact (div_lt_iff₀ (add_pos h.n h.ha)).mpr (by linarith [h.n,h.ha])
  exact (ballTrial_admissible _).interaction_pos ha (ballTrial_nonzero h.dim)

theorem ground_floor (h : Zone N α p q) (hu : Ground α p q u) :
    ballCost N α ≤ quotient ⟨N,α,p,q⟩ u := by
  have hcmp := ground_quotient_bound hu (ballTrial_admissible _)
  have hmp : momentProduct ⟨N,α,p,q⟩ (ballTrial N) = 1 := by
    change massL2 (ballTrial N)^massExponent ⟨N,α,p,q⟩ *
      localLq q (ballTrial N)^localExponent ⟨N,α,p,q⟩ = 1
    rw [ballTrial_massL2 h.dim,ballTrial_localLq h.dim h.qpos,
      Real.one_rpow,Real.one_rpow,mul_one]
  have he : ballCost N α = interaction ⟨N,α,p,q⟩ (ballTrial N) := by
    unfold ballCost interaction potential
    simp only [ballTrial_absPow (show (0:ℝ) < 2 by norm_num),ballTrial_absPow h.ppos]
  rw [hmp,mul_one,← he] at hcmp
  exact hcmp

theorem mp_lower (h : Zone N α p q) (hu : Ground α p q u) :
    (width N α * mom q u)^(1+α/(N:ℝ)) ≤ momentProduct ⟨N,α,p,q⟩ u := by
  have hm : 0 < width N α * mom q u := mul_pos h.wp (mom_pos hu)
  have he : 1+α/(N:ℝ) = massExponent ⟨N,α,p,q⟩ + localExponent ⟨N,α,p,q⟩ := by
    apply mul_left_cancel₀ h.n.ne'
    rw [exponents_dilation hu.isAdmissible,mul_add,mul_one,mul_div_cancel₀ _ h.n.ne']
  obtain ⟨hA,hB⟩ := component_lb h hu
  rw [he,Real.rpow_add hm,momentProduct]
  exact mul_le_mul (Real.rpow_le_rpow hm.le hA (massExponent_pos hu.isAdmissible).le)
    (Real.rpow_le_rpow hm.le hB (localExponent_pos hu.isAdmissible).le) (by positivity)
    (Real.rpow_nonneg (massL2_nonneg u) _)

def maxMom (N : ℕ) (α : ℝ) := (1/(width N α * ballCost N α))^((α/(N:ℝ))⁻¹) / width N α

theorem maxMom_pos (h : Geo N α) : 0 < maxMom N α := by
  have hw := h.wp
  have hc := ballCost_pos h
  unfold maxMom
  positivity

theorem mom_le (h : Zone N α p q) (hu : Ground α p q u) :
    mom q u ≤ maxMom N α := by
  have hC := ballCost_pos h.toGeo
  have hx : 0 < width N α * mom q u := mul_pos h.wp (mom_pos hu)
  have hs := div_pos h.ha h.n
  have hf := ground_floor h hu
  rw [quotient,hu.isSolution.nehari hu.isAdmissible] at hf
  have hp := momentProduct_pos hu.isSolution.1 hu.isAdmissible.q_pos hu.isSolution.2.2.1
  have ht : ballCost N α * (width N α * mom q u)^(1+α/(N:ℝ)) ≤ mom q u :=
    (mul_le_mul_of_nonneg_left (mp_lower h hu) hC.le).trans ((le_div_iff₀ hp).mp hf)
  rw [Real.rpow_add hx,Real.rpow_one] at ht
  have hi : (width N α * mom q u)^(α/(N:ℝ)) ≤ 1/(width N α * ballCost N α) := by
    rw [le_div_iff₀ (mul_pos h.wp hC)]
    apply le_of_mul_le_mul_left _ (mom_pos hu)
    linarith only [ht]
  have hu' := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hi (inv_pos.mpr hs).le
  rw [Real.rpow_rpow_inv hx.le hs.ne'] at hu'
  unfold maxMom
  rw [le_div_iff₀ h.wp,mul_comm]
  exact hu'

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

variable {β : ℝ} {f : Profile N}
def localPiece (β : ℝ) (y : Space N) : ℝ :=
  (ball (0:Space N) 12).indicator (fun z => ‖z‖ ^ (-β)) y

def farPiece (β : ℝ) (y : Space N) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)) ‖y‖

theorem localPiece_int (hN : 1 ≤ N) (hb : β < (N:ℝ)) :
    Integrable (localPiece (N:=N) β) volume := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := (1:ℝ)) (α := β)
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (by simpa only [finrank_euclideanSpace_fin] using hb)
    (.of_forall ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  intro y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

theorem farPiece_int (hN : 1 ≤ N) (hb : (N:ℝ) < β) :
    Integrable (farPiece (N:=N) β) volume := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply (integrable_fun_norm_addHaar (f := (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)))
    (volume : Measure (Space N))).mpr
  rw [finrank_euclideanSpace_fin]
  have hi : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-β)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  refine hi'.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [smul_eq_mul]
  by_cases h : y ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,← Real.rpow_natCast,
      ← Real.rpow_add (mem_Ioi.mp hy), Nat.cast_sub hN,Nat.cast_one,sub_eq_add_neg _ β]
  · simp only [indicator_of_notMem h, mul_zero]

theorem localPiece_nn (β : ℝ) (y : Space N) : 0 ≤ localPiece β y :=
  Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y

theorem farPiece_nn (β : ℝ) (y : Space N) : 0 ≤ farPiece β y := by
  apply Set.indicator_nonneg _ ‖y‖
  exact fun z hz => Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hz).le) _

def capFactor (β : ℝ) := (1/2:ℝ)^(-β)

theorem capFactor_pos (β : ℝ) : 0 < capFactor β := by unfold capFactor; positivity


def blow (r : ℝ) (f : Profile N) (x : Space N) := f (r⁻¹ • x)

theorem blow_int (hr : 0 < r) (hf : Integrable f volume) :
    Integrable (blow r f) volume :=
  (integrable_comp_smul_iff volume f (inv_ne_zero hr.ne')).mpr hf

theorem blow_integral (hr : 0 < r) (f : Profile N) :
    (∫ x, blow r f x) = r^(N:ℝ) * ∫ x, f x := by
  unfold blow
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,finrank_euclideanSpace_fin,
    Real.rpow_natCast,smul_eq_mul]

theorem blow_norm (hr : 0 < r) (x : Space N) : ‖r⁻¹ • x‖ = ‖x‖/r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_mul_inv,mul_comm]

theorem blow_local (hr : 0 < r) {x : Space N} (hx : ‖x‖ < 12*r) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (localPiece β) x := by
  have h : r⁻¹ • x ∈ ball (0:Space N) 12 :=
    mem_ball_zero_iff.mpr (by rw [blow_norm hr];exact (div_lt_iff₀ hr).mpr hx)
  rw [blow,localPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']

theorem blow_far (hr : 0 < r) {x : Space N} (hx : r < ‖x‖) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (farPiece β) x := by
  have h : ‖r⁻¹ • x‖ ∈ Ioi (1:ℝ) :=
    mem_Ioi.mpr (by rw [blow_norm hr];exact (one_lt_div hr).mpr hx)
  rw [blow,farPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']


theorem inv_weight (hc : 0 < c) (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : 0 < s) :
    a*b ≤ c*a^(1+1/s) + c^(-s)*b^(1+s) := by
  have h₁ : 0 ≤ c*a^(1+1/s) := by positivity
  have h₂ : 0 ≤ c^(-s)*b^(1+s) := by positivity
  by_cases he : b ≤ c*a^(1/s)
  · refine le_trans ?_ (le_add_of_nonneg_right h₂)
    rw [Real.rpow_add_of_nonneg ha zero_le_one (by positivity),Real.rpow_one,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he ha
  · have h : a^(1/s) ≤ b/c := (le_div_iff₀ hc).mpr (by rw [mul_comm];exact (not_le.mp he).le)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hs.le
    rw [one_div,Real.rpow_inv_rpow ha hs.ne',Real.div_rpow hb hc.le] at h'
    refine le_trans ?_ (le_add_of_nonneg_left h₁)
    rw [Real.rpow_add_of_nonneg hb zero_le_one hs.le,Real.rpow_one,Real.rpow_neg hc.le]
    exact (mul_le_mul_of_nonneg_right h' hb).trans_eq (by rw [div_eq_mul_inv];ring)

theorem power_bound (hx : 0 ≤ a) (hlo : 2 ≤ s) (hhi : s ≤ q) :
    a^s ≤ a^2 + a^q := by
  by_cases hz : a = 0
  · rw [hz,Real.zero_rpow (by linarith : s ≠ 0),Real.zero_rpow (by linarith : q ≠ 0)]
    norm_num
  rcases le_total a 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx (Ne.symm hz)) h hlo
  exact (Real.rpow_le_rpow_of_exponent_le h hhi).trans (le_add_of_nonneg_left (sq_nonneg _))

def nearK (N : ℕ) (α : ℝ) := 2*(N:ℝ)/α
def nearExp (N : ℕ) (α : ℝ) := ((N:ℝ)-α)*(1+1/nearK N α)
def farK (N : ℕ) (α : ℝ) := 8*width N α
def farExp (N : ℕ) (α : ℝ) := ((N:ℝ)-α)*(1+1/farK N α)

theorem farK_pos (h : Geo N α) : 0 < farK N α := mul_pos (by norm_num) h.wp

theorem farExp_eq (h : Geo N α) : farExp N α = ((N:ℝ)-α) + 2*(N:ℝ) := by
  rw [farExp,mul_add,mul_one,mul_one_div,add_right_inj,div_eq_iff (farK_pos h).ne']
  unfold farK
  linarith [h.wn]

theorem k_ge (h : Geo N α) : 1 ≤ nearK N α := by
  rw [nearK,le_div_iff₀ h.ha]
  linarith [h.lt,h.n]

theorem nearExp_lt (h : Geo N α) : nearExp N α < (N:ℝ) := by
  have hk : 0 < nearK N α := zero_lt_one.trans_le (k_ge h)
  unfold nearExp
  rw [mul_add,mul_one,mul_one_div]
  have hi : ((N:ℝ)-α)/nearK N α < α := by
    rw [div_lt_iff₀ hk,nearK,mul_div_cancel₀ _ h.ha.ne']
    linarith [h.ha,h.n]
  linarith

theorem farExp_gt (h : Geo N α) : (N:ℝ) < farExp N α := by
  rw [farExp_eq h]
  linarith [h.lt,h.n]

theorem near_power (h : Zone N α p q) (x : Space N) (u : Profile N) :
    (src p u x)^(1+nearK N α) ≤ |u x|^2 + |u x|^q := by
  rw [src,absPow,← Real.rpow_mul (abs_nonneg _)]
  have hk := k_ge h.toGeo
  apply power_bound (abs_nonneg _)
  · nlinarith [h.hp]
  · have hq : 8+2*nearK N α < q := by
      rw [nearK,show (2:ℝ)*(2*(N:ℝ)/α) = 4*(N:ℝ)/α by ring]; exact h.hq
    nlinarith [h.hp']

theorem far_power (h : Zone N α p q) (x : Space N) (u : Profile N) :
    (src p u x)^(1+farK N α) ≤ |u x|^2 + |u x|^q := by
  rw [src,absPow,← Real.rpow_mul (abs_nonneg _)]
  apply power_bound (abs_nonneg _)
  · unfold farK
    linarith [h.hpδ,mul_lt_mul_of_pos_right h.hp h.wp,h.wp]
  · unfold farK
    linarith [h.hp',h.q8,mul_lt_mul_of_pos_right h.hp' h.wp,h.wu]

theorem src_nn (p : ℝ) (u : Profile N) (x : Space N) : 0 ≤ src p u x :=
  Real.rpow_nonneg (abs_nonneg _) _

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

theorem rev_int (x : Space N) (hf : Integrable v volume) :
    Integrable (fun y => v (x-y)) volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Space N))).comp
    (measurePreserving_sub_right volume x)
  simpa only [Function.comp_def,neg_sub] using h.integrable_comp_of_integrable hf

theorem pot_covers {F G B : Profile N} (h : Geo N α) (p q : ℝ) (x : Space N)
    (hF : Integrable F volume) (hG : Integrable G volume) (hB : Integrable B volume)
    (hdom : ∀ᵐ y ∂volume, ‖x-y‖^(α-(N:ℝ)) * src p u y ≤ F (x-y)+G (x-y)+B y) :
    Pot α p q u x ≤ rieszConstant N α * ((∫ z, F z)+(∫ z, G z)+(∫ z, B z)) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,h.dim⟩⟩
  have hi := rev_int x hF
  have hj := rev_int x hG
  have h₁ : Integrable (fun y => F (x-y)+G (x-y)) volume := hi.add hj
  have h₂ : Integrable (fun y => F (x-y)+G (x-y)+B y) volume := h₁.add hB
  rw [← integral_sub_left_eq_self F volume x,← integral_sub_left_eq_self G volume x,
    ← integral_add hi hj,← integral_add h₁ hB,← integral_const_mul]
  change (∫ y, rieszKernel N α (x-y)*src p u y) ≤ _
  apply integral_mono_of_nonneg (.of_forall fun y =>
    mul_nonneg (rieszKernel_nonneg h.ha h.lt _) (src_nn p u y)) (h₂.const_mul _)
  filter_upwards [hdom,volume.ae_ne x] with y hy hy'
  rw [rieszKernel_eq_of_ne_zero _ _ (sub_ne_zero.mpr (Ne.symm hy')),mul_assoc]
  exact mul_le_mul_of_nonneg_left hy h.coeff.le

def epsCoef (N : ℕ) (α c : ℝ) := c^(-nearK N α) + c^(-farK N α)
def polarCoef (N : ℕ) (α : ℝ) := (∫ z : Space N, localPiece (nearExp N α) z) +
  (∫ z : Space N, farPiece (farExp N α) z)

theorem epsCoef_pos (N : ℕ) (α : ℝ) (hc : 0 < c) : 0 < epsCoef N α c := by
  unfold epsCoef;positivity

theorem polarCoef_nn (N : ℕ) (α : ℝ) : 0 ≤ polarCoef N α := by
  exact add_nonneg (integral_nonneg (localPiece_nn _)) (integral_nonneg (farPiece_nn _))

theorem pot_row (h : Zone N α p q) (hc : 0 < c) (z : Space N) (u : Profile N)
    (y : Space N) :
    ‖z‖^(α-(N:ℝ)) * src p u y ≤
      c*localPiece (nearExp N α) z + c*farPiece (farExp N α) z +
      epsCoef N α c * (|u y|^2 + |u y|^q) := by
  have hn := Real.rpow_nonneg (norm_nonneg z) (α-(N:ℝ))
  have hf := src_nn p u y
  have hM : 0 ≤ |u y|^2 + |u y|^q := by positivity
  by_cases hz : ‖z‖ < 12
  · have hs := zero_lt_one.trans_le (k_ge h.toGeo)
    have hw := inv_weight hc hf hn hs
    rw [← Real.rpow_mul (norm_nonneg z),
      show (α-(N:ℝ))*(1+1/nearK N α) = -nearExp N α by unfold nearExp;ring] at hw
    rw [localPiece,indicator_of_mem (mem_ball_zero_iff.mpr hz)]
    refine hw.trans (add_le_add
      (le_add_of_nonneg_right (mul_nonneg hc.le (farPiece_nn _ _))) ?_)
    exact (mul_le_mul_of_nonneg_left (near_power h y u) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ c^(-farK N α))) hM)
  have hw := inv_weight hc hf hn (farK_pos h.toGeo)
  rw [← Real.rpow_mul (norm_nonneg z),
    show (α-(N:ℝ))*(1+1/farK N α) = -farExp N α by unfold farExp;ring] at hw
  rw [farPiece,indicator_of_mem (mem_Ioi.mpr (by linarith : 1 < ‖z‖))]
  refine hw.trans (add_le_add (le_add_of_nonneg_left (mul_nonneg hc.le (localPiece_nn _ _))) ?_)
  exact (mul_le_mul_of_nonneg_left (far_power h y u) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ c^(-nearK N α))) hM)

theorem pot_upper (h : Zone N α p q) (hu : Ground α p q u) (hc : 0 < c) (x : Space N) :
    Pot α p q u x ≤ rieszConstant N α *
      (c*polarCoef N α + epsCoef N α c*mom q u) := by
  have hi := (localPiece_int h.dim (nearExp_lt h.toGeo)).const_mul c
  have hj := (farPiece_int h.dim (farExp_gt h.toGeo)).const_mul c
  have hk := (mom_i hu).const_mul (epsCoef N α c)
  have hv := pot_covers h.toGeo p q x hi hj hk (.of_forall fun y => pot_row h hc (x-y) u y)
  simp only [integral_const_mul,mom_eq hu] at hv
  unfold polarCoef
  rw [mul_add c]
  exact hv

def maxPot (N : ℕ) (α : ℝ) := 1 + rieszConstant N α *
  (polarCoef N α + epsCoef N α 1 * maxMom N α)

theorem maxPot_one (h : Geo N α) : 1 ≤ maxPot N α := by
  have hM := maxMom_pos h
  have hε := epsCoef_pos N α zero_lt_one
  have hP := polarCoef_nn N α
  exact le_add_of_nonneg_right (mul_nonneg h.coeff.le (by positivity))

theorem pot_le (h : Zone N α p q) (hu : Ground α p q u) (x : Space N) :
    Pot α p q u x ≤ maxPot N α := by
  have hp := pot_upper h hu zero_lt_one x
  rw [one_mul] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mom_le h hu) (epsCoef_pos N α zero_lt_one).le))
      h.coeff.le).trans (le_add_of_nonneg_left zero_le_one))

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def Pos (u : Profile N) : Prop := ∀ᵐ x ∂volume, 0 < u x

theorem pot_eq (hu : Ground α p q u) (hpos : Pos u) :
    ∀ᵐ x ∂volume, Pot α p q u x = u x^(2-p) + u x^(q-p) := by
  filter_upwards [hu.isSolution.interaction_integrand_eq_local hu.isAdmissible,hpos] with x hx hp
  change Pot α p q u x * |u x|^p = |u x|^2 + |u x|^q at hx
  rw [abs_of_pos hp] at hx
  apply mul_right_cancel₀ (Real.rpow_pos_of_pos hp p).ne'
  rw [hx,add_mul,← Real.rpow_add hp,← Real.rpow_add hp,sub_add_cancel,sub_add_cancel,Real.rpow_two]

theorem pot_parts (hu : Ground α p q u) (hpos : Pos u) :
    ∀ᵐ x ∂volume, u x^(2-p) ≤ Pot α p q u x ∧ u x^(q-p) ≤ Pot α p q u x := by
  filter_upwards [pot_eq hu hpos,hpos] with x hx hp
  rw [hx]
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

theorem src_powers (h : Zone N α p q) (hpos : Pos u) :
    ∀ᵐ x ∂volume, (src p u x)^(2/p-1) = u x^(2-p) ∧
      (src p u x)^(q/p-1) = u x^(q-p) := by
  have hp := h.ppos
  filter_upwards [hpos] with x hx
  rw [src,absPow,abs_of_pos hx,← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,
    mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',mul_one]
  exact ⟨rfl,rfl⟩

theorem point_cap (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u) :
    ∀ᵐ x ∂volume, src p u x ≤ maxPot N α ∧ |u x|^q ≤ maxPot N α ^ 2 := by
  have hM := maxPot_one h.toGeo
  have hq := h.qpos
  filter_upwards [pot_parts hu hpos,hpos] with x hx h₁
  have ht := hx.2.trans (pot_le h hu x)
  rw [src,absPow,abs_of_pos h₁]
  rcases le_total (u x) 1 with hs|hs
  · exact ⟨(Real.rpow_le_one h₁.le hs h.ppos.le).trans hM,
      (Real.rpow_le_one h₁.le hs hq.le).trans (one_le_pow₀ hM)⟩
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hs (by linarith [h.hp',h.q8])).trans ht,?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 2)
  rw [← Real.rpow_mul_natCast h₁.le]
  exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast;linarith [h.hp',h.q8])

theorem Geo.wsq (h : Geo N α) : width N α ^ 2 ≤ 1 :=
  pow_le_one₀ h.wp.le (by linarith [h.wu])

theorem power_low (h : Zone N α p q) (ha : 0 < a) (ha' : width N α ≤ a^(q-2)) :
    width N α^2 ≤ a^(q-p) := by
  rcases le_total a 1 with he|he
  · have ht := pow_le_pow_left₀ h.wp.le ha' 2
    rw [← Real.rpow_mul_natCast ha.le] at ht
    exact ht.trans (Real.rpow_le_rpow_of_exponent_ge ha he (by push_cast;linarith [h.hp,h.q8]))
  exact le_trans h.wsq (Real.one_le_rpow he (by linarith [h.q8,h.hp']))

theorem potential_floor (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u) :
    ∃ x : Space N, width N α^2 ≤ Pot α p q u x := by
  by_contra! ht
  have hA := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hB := (ground_relation h hu).1
  have hq : localLq q u ≤ (width N α)*massL2 u := by
    rw [localLq,massL2,← integral_const_mul]
    apply integral_mono_ae (hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos)
      (hu.isSolution.1.massL2_integrable.const_mul _)
    filter_upwards [pot_parts hu hpos,hpos] with x hx hz
    have hsm : u x^(q-2) ≤ width N α := (not_le.mp (fun h₁ =>
      (ht x).not_ge ((power_low h hz h₁).trans hx.2))).le
    rw [absPow,abs_of_pos hz]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsm (sq_nonneg _))
    rw [← Real.rpow_two,← Real.rpow_add hz,sub_add_cancel]
  linarith [mul_pos h.wp hA]

def eta (N : ℕ) (α : ℝ) := width N α^2 / (2 * (1 + rieszConstant N α * polarCoef N α))
def minMom (N : ℕ) (α : ℝ) :=
  (width N α^2/2) / (rieszConstant N α * epsCoef N α (eta N α))
theorem eta_pos (h : Geo N α) : 0 < eta N α := by
  have hp := polarCoef_nn N α
  have hC := h.coeff
  have hw := h.wp
  unfold eta;positivity
theorem minMom_pos (h : Geo N α) : 0 < minMom N α :=
  div_pos (div_pos (pow_pos h.wp 2) (by norm_num)) (mul_pos h.coeff (epsCoef_pos _ _ (eta_pos h)))

theorem mom_lower (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u) :
    minMom N α ≤ mom q u := by
  obtain ⟨x,hx⟩ := potential_floor h hu hpos
  have hc := eta_pos h.toGeo
  have hC := h.coeff
  have hP := polarCoef_nn N α
  have he : eta N α * (1 + rieszConstant N α * polarCoef N α) = width N α^2/2 := by
    unfold eta
    field_simp
  have hw := hx.trans (pot_upper h hu hc x)
  rw [minMom,div_le_iff₀ (mul_pos hC (epsCoef_pos _ _ hc))]
  linarith only [he,hw,hc]

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def blob (r : ℝ) (x : Space N) := (ball (0:Space N) r).indicator (1:Profile N) x
theorem blob_int (N : ℕ) (r : ℝ) : Integrable (blob (N:=N) r) volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
theorem blob_nn (r : ℝ) (x : Space N) : 0 ≤ blob r x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x
theorem blob_eq (N : ℕ) (hr : 0 < r) :
    (∫ x : Space N, blob r x) = r^(N:ℝ)*unitVolume N := by
  unfold blob
  rw [integral_indicator_one measurableSet_ball,Real.rpow_natCast]
  exact ball_real_eq hr

def coreMass (N : ℕ) (α : ℝ) := width N α * minMom N α / (4*maxPot N α^2)
def coreRad (N : ℕ) (α : ℝ) := volumeRadius N (ENNReal.ofReal (coreMass N α))

theorem coreMass_pos (h : Geo N α) : 0 < coreMass N α := by
  have hm := minMom_pos h
  have hp := zero_lt_one.trans_le (maxPot_one h)
  have hw := h.wp
  unfold coreMass;positivity
theorem coreRad_pos (h : Geo N α) : 0 < coreRad N α :=
  volumeRadius_pos (ENNReal.ofReal_pos.mpr (coreMass_pos h)).ne' ENNReal.ofReal_ne_top
theorem coreRad_eq (h : Geo N α) :
    (∫ x : Space N, blob (coreRad N α) x) = coreMass N α := by
  unfold blob
  rw [integral_indicator_one measurableSet_ball,measureReal_def]
  change (lebesgue N (ball (0:Space N) (coreRad N α))).toReal = _
  rw [coreRad,volumeRadius_ball_measure h.dim ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (coreMass_pos h).le]

theorem centered_order (hc : centered u) :
    ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, ‖x‖ ≤ ‖y‖ → u y ≤ u x := by
  obtain ⟨F,hF,he⟩ := hc
  filter_upwards [he] with x hx
  filter_upwards [he] with y hy
  intro hxy
  rw [hx,hy]
  exact hF (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (norm_nonneg y)) hxy

theorem centered_reverse (hc : centered u) :
    ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, ‖y‖ ≤ ‖x‖ → u x ≤ u y := by
  obtain ⟨F,hF,he⟩ := hc
  filter_upwards [he] with x hx
  filter_upwards [he] with y hy
  intro hxy
  rw [hx,hy]
  exact hF (mem_Ici.mpr (norm_nonneg y)) (mem_Ici.mpr (norm_nonneg x)) hxy

theorem small_interior (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    {x : Space N} (hr : ‖x‖ < r)
    (hord : ∀ᵐ y ∂volume, ‖x‖ ≤ ‖y‖ → u y ≤ u x)
    (hw : u x^(q-2) < width N α) :
    localLq q u ≤ (maxPot N α)^2 * (∫ y : Space N, blob r y) + width N α * massL2 u := by
  have hδ := h.wp
  have hA : Integrable (fun x => |u x|^2) volume := hu.isSolution.1.massL2_integrable
  have hB : Integrable (fun x => |u x|^q) volume :=
    hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos
  change (∫ y, |u y|^q) ≤ _ + width N α * (∫ y, |u y|^2)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((blob_int N r).const_mul _) (hA.const_mul _)]
  apply integral_mono_ae hB (((blob_int N r).const_mul _).add (hA.const_mul _))
  filter_upwards [point_cap h hu hpos,hord,hpos] with y hy hy' hy''
  simp only [Pi.add_apply]
  by_cases hg : ‖y‖ < r
  · rw [blob,indicator_of_mem (mem_ball_zero_iff.mpr hg),Pi.one_apply,mul_one]
    exact hy.2.trans (le_add_of_nonneg_right (by positivity))
  have hlow := (Real.rpow_le_rpow hy''.le (hy' (hr.le.trans (not_lt.mp hg)))
    (by linarith [h.q8] : 0 ≤ q-2)).trans hw.le
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (blob_nn _ _)))
  rw [abs_of_pos hy'']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hlow (sq_nonneg _))
  rw [← Real.rpow_two,← Real.rpow_add hy'',sub_add_cancel]

theorem core_high (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    (hc : centered u) :
    ∀ᵐ x ∂volume, ‖x‖ < coreRad N α → width N α^2 ≤ u x^(q-p) ∧ width N α^2 ≤ src p u x := by
  have hm := minMom_pos h.toGeo
  have hp := zero_lt_one.trans_le (maxPot_one h.toGeo)
  have hcM := mom_lower h hu hpos
  filter_upwards [hpos,centered_order hc] with x hx ho
  intro hr
  have hlow : width N α ≤ u x^(q-2) := by
    by_contra! hw
    have ht := small_interior h hu hpos hr ho hw
    rw [coreRad_eq h.toGeo] at ht
    have he : (maxPot N α)^2 * coreMass N α = width N α * minMom N α/4 := by
      unfold coreMass
      field_simp
    rw [he] at ht
    linarith only [mul_pos h.wp hm,ht,(ground_relation h hu).1,(component_lb h hu).2,
      mul_le_mul_of_nonneg_left hcM h.wp.le]
  have h' := power_low h hx hlow
  refine ⟨h',?_⟩
  rw [src,absPow,abs_of_pos hx]
  rcases le_total (u x) 1 with hs|hs
  · exact h'.trans (Real.rpow_le_rpow_of_exponent_ge hx hs (by linarith [h.q8,h.hp']))
  exact le_trans h.wsq (Real.one_le_rpow hs h.ppos.le)

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def simpleCoef (N : ℕ) (α : ℝ) := 1+maxMom N α / unitVolume N

theorem simpleCoef_pos (h : Geo N α) : 0 < simpleCoef N α := by
  exact add_pos zero_lt_one (div_pos (maxMom_pos h) (unitVolume_pos _))

theorem ball_mass (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u) :
    ∀ᵐ x ∂volume, ∀ r : ℝ, 0 < r → r ≤ ‖x‖ →
      |u x|^2 * r^(N:ℝ) ≤ maxMom N α / unitVolume N := by
  have hA : Integrable (fun x => |u x|^2) volume := hu.isSolution.1.massL2_integrable
  filter_upwards [centered_reverse hc,hu.isSolution.2.1] with x hx h₁
  intro r hr hh
  have he : |u x|^2 * (∫ y : Space N, blob r y) ≤ massL2 u := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((blob_int N _).const_mul _) hA
    filter_upwards [hx,hu.isSolution.2.1] with y hy hy'
    by_cases he : ‖y‖ < r
    · rw [blob,indicator_of_mem (mem_ball_zero_iff.mpr he),Pi.one_apply,mul_one,
        abs_of_nonneg h₁,abs_of_nonneg hy']
      exact pow_le_pow_left₀ h₁ (hy (he.le.trans hh)) _
    rw [blob,indicator_of_notMem (mt mem_ball_zero_iff.mp he),mul_zero]
    exact sq_nonneg _
  rw [blob_eq N hr,← mul_assoc] at he
  exact (le_div_iff₀ (unitVolume_pos _)).mpr
    (he.trans ((le_add_of_nonneg_right (localLq_nonneg q u)).trans (mom_le h hu)))

def Decay (u : Profile N) (γ D : ℝ) : Prop :=
  ∀ᵐ x ∂volume, ∀ r : ℝ, 1 ≤ r → r ≤ ‖x‖ → u x ≤ D*r^(-γ)

theorem simple_decay (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u) :
    Decay (src p u) (((N:ℝ)+α)/2) (simpleCoef N α) := by
  have hd := div_pos (maxMom_pos h.toGeo) (unitVolume_pos N)
  have hp := half_pos h.ppos
  have hn := h.n
  filter_upwards [ball_mass h hu hc] with x hx
  intro r hr hrx
  have hr' := zero_lt_one.trans_le hr
  have he : (|u x|^2*r^(N:ℝ))^(p/2) =
      src p u x * r^((N:ℝ)*(p/2)) := by
    rw [Real.mul_rpow (sq_nonneg _) (by positivity),← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg _),← Real.rpow_mul hr'.le,mul_div_cancel₀ _ two_ne_zero]
    rfl
  have hb := Real.rpow_le_rpow (by positivity) (hx r hr' hrx) hp.le
  rw [he] at hb
  have ht : (maxMom N α / unitVolume N)^(p/2) ≤ simpleCoef N α := by
    unfold simpleCoef
    rcases le_total (maxMom N α / unitVolume N) 1 with h₁|h₁
    · exact (Real.rpow_le_one hd.le h₁ hp.le).trans (le_add_of_nonneg_right hd.le)
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [h.hp'] : p/2 ≤ 1)) ?_
      rw [Real.rpow_one]
      exact le_add_of_nonneg_left zero_le_one
  rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
    (by linarith [h.wn,mul_lt_mul_of_pos_right h.hpδ hn,h.lt] : ((N:ℝ)+α)/2 ≤ (N:ℝ)*(p/2))) (src_nn _ _ _)).trans (hb.trans ht)

theorem local_dom (hr : 1 ≤ r) (hd : Decay (src p u) γ D)
    {x : Space N} (hx : ‖x‖ = 3*r) :
    ∀ᵐ y ∂volume, ‖x-y‖ < 2*r → ‖x-y‖^(α-(N:ℝ))*src p u y ≤
      (D*r^(-γ)*r^(α-(N:ℝ))) * blow r (localPiece ((N:ℝ)-α)) (x-y) := by
  have hr' := zero_lt_one.trans_le hr
  filter_upwards [hd] with y hy
  intro h
  have ht := hy r hr (by linarith [norm_sub_norm_le x y])
  have he := blow_local hr' (show ‖x-y‖ < 12*r by linarith) ((N:ℝ)-α)
  rw [neg_sub] at he
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [he]
  ring

def localK (N : ℕ) (α : ℝ) := ∫ z : Space N, localPiece ((N:ℝ)-α) z
def distantK (N : ℕ) (α : ℝ) := ∫ z : Space N, farPiece (farExp N α) z

theorem localK_nn (N : ℕ) (α : ℝ) : 0 ≤ localK N α :=
  integral_nonneg (localPiece_nn _)
theorem distantK_nn (N : ℕ) (α : ℝ) : 0 ≤ distantK N α :=
  integral_nonneg (farPiece_nn _)

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def roughK (N : ℕ) (α : ℝ) := rieszConstant N α *
  (simpleCoef N α * localK N α + distantK N α + maxMom N α)

theorem roughK_pos (h : Geo N α) : 0 < roughK N α :=
  mul_pos h.coeff (add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (simpleCoef_pos h).le (localK_nn _ _)) (distantK_nn _ _))
    (maxMom_pos h))

theorem rough_major (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u)
    (hr : 1 ≤ r) {x : Space N} (hx : ‖x‖ = 3*r) :
    ∀ᵐ y ∂volume, ‖x-y‖^(α-(N:ℝ))*src p u y ≤
      (simpleCoef N α*r^(-(((N:ℝ)+α)/2))*r^(α-(N:ℝ))) *
        blow r (localPiece ((N:ℝ)-α)) (x-y) +
      (r^((N:ℝ)/2)*r^(-farExp N α)) * blow r (farPiece (farExp N α)) (x-y) +
      r^(-(((N:ℝ)-α)/4)) * (|u y|^2 + |u y|^q) := by
  have hr' := zero_lt_one.trans_le hr
  have hd := simpleCoef_pos h.toGeo
  filter_upwards [local_dom (α:=α) hr (simple_decay h hu hc) hx] with y hy
  by_cases hy' : ‖x-y‖ < 2*r
  · exact (hy hy').trans ((le_add_of_nonneg_right
      (mul_nonneg (by positivity) (farPiece_nn _ _))).trans (le_add_of_nonneg_right (by positivity)))
  have ht := inv_weight (Real.rpow_pos_of_pos hr' ((N:ℝ)/2)) (src_nn p u y)
    (Real.rpow_nonneg (norm_nonneg (x-y)) (α-(N:ℝ))) (farK_pos h.toGeo)
  rw [← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul hr'.le,
    show (α-(N:ℝ))*(1+1/farK N α) = -farExp N α by unfold farExp;ring,
    show (N:ℝ)/2 * -farK N α = -(((N:ℝ)-α)/4) by unfold farK;linarith [h.wn],
    blow_far hr' (by linarith : r < ‖x-y‖) (farExp N α),← mul_assoc] at ht
  exact ht.trans (add_le_add (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (localPiece_nn _ _))) (mul_le_mul_of_nonneg_left (far_power h y u) (by positivity)))

theorem local_decay_exp (hr : 1 ≤ r) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (h : α-γ ≤ s) :
    D*r^(-γ)*r^(α-(N:ℝ))*(r^(N:ℝ)*C) ≤ D*C*r^s := by
  have hr' := zero_lt_one.trans_le hr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr h) (mul_nonneg hD hC))
  rw [show α-γ = -γ+(α-(N:ℝ))+(N:ℝ) by ring,Real.rpow_add hr',Real.rpow_add hr']
  ring

theorem pot_rough (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u)
    (hr : 1 ≤ r) {x : Space N} (hx : ‖x‖ = 3*r) :
    Pot α p q u x ≤ roughK N α*r^(-(((N:ℝ)-α)/4)) := by
  have hr' := zero_lt_one.trans_le hr
  have hi := (blow_int hr' (localPiece_int h.dim
    (by linarith [h.ha] : (N:ℝ)-α < (N:ℝ)))).const_mul
    (simpleCoef N α*r^(-(((N:ℝ)+α)/2))*r^(α-(N:ℝ)))
  have hj := (blow_int hr' (farPiece_int h.dim (farExp_gt h.toGeo))).const_mul
    (r^((N:ℝ)/2)*r^(-farExp N α))
  have hk := (mom_i hu).const_mul (r^(-(((N:ℝ)-α)/4)))
  have hw := pot_covers h.toGeo p q x hi hj hk (rough_major h hu hc hr hx)
  simp only [integral_const_mul,mom_eq hu,blow_integral hr'] at hw
  refine hw.trans ?_
  rw [roughK,mul_assoc (rieszConstant N α),add_mul,add_mul]
  apply mul_le_mul_of_nonneg_left _ h.coeff.le
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact local_decay_exp hr (simpleCoef_pos h.toGeo).le (localK_nn N α)
      (by linarith [h.lt,h.n] : α-((N:ℝ)+α)/2 ≤ -(((N:ℝ)-α)/4))
  · have he : (N:ℝ)/2 + -farExp N α + (N:ℝ) ≤ -(((N:ℝ)-α)/4) := by
      rw [farExp_eq h.toGeo]
      linarith [h.lt,h.n]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr he) (distantK_nn N α))
    rw [Real.rpow_add hr',Real.rpow_add hr']
    unfold distantK
    ring
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mom_le h hu) (by positivity)

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def liftCoef (N : ℕ) (α D γ : ℝ) := (maxPot N α + D)*4^γ

theorem lift_pos (h : Geo N α) (hD : 0 < D) (γ : ℝ) : 0 < liftCoef N α D γ :=
  mul_pos (add_pos (zero_lt_one.trans_le (maxPot_one h)) hD) (by positivity)

theorem decay_lift (h : Zone N α p q) (hu : Ground α p q u) (hγ : 0 ≤ γ) (hD : 0 < D)
    (hpot : ∀ {r : ℝ}, 1 ≤ r → ∀ {x : Space N}, ‖x‖ = 3*r →
      Pot α p q u x ≤ D*r^(-γ)) (x : Space N) :
    Pot α p q u x * (1+‖x‖)^γ ≤ liftCoef N α D γ := by
  have hM := zero_lt_one.trans_le (maxPot_one h.toGeo)
  unfold liftCoef
  rcases le_total ‖x‖ 3 with hx|hx
  · exact mul_le_mul ((pot_le h hu x).trans (le_add_of_nonneg_right hD.le))
      (Real.rpow_le_rpow (by positivity) (by linarith) hγ) (by positivity) (by positivity)
  let r := ‖x‖/3
  have hr : 1 ≤ r := by unfold r;linarith
  have hr' := zero_lt_one.trans_le hr
  have he : ‖x‖ = 3*r := by unfold r;ring
  have he' : 1+‖x‖ ≤ 4*r := by linarith
  refine le_trans (mul_le_mul (hpot hr he) (Real.rpow_le_rpow (by positivity) he' hγ)
    (by positivity) (by positivity)) ?_
  rw [Real.mul_rpow (by norm_num) hr'.le,Real.rpow_neg hr'.le]
  calc
    _ = D * 4^γ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) (by positivity)

def improvedK (N : ℕ) (α : ℝ) :=
  maxPot N α * (liftCoef N α (roughK N α) (((N:ℝ)-α)/4))^(1/(2*width N α))

theorem improvedK_pos (h : Geo N α) : 0 < improvedK N α :=
  mul_pos (zero_lt_one.trans_le (maxPot_one h)) (Real.rpow_pos_of_pos (lift_pos h (roughK_pos h) _) _)

theorem improved (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u) (hpos : Pos u) :
    ∀ᵐ x ∂volume, src p u x * (1+‖x‖)^(2*(N:ℝ)) ≤ improvedK N α := by
  have hM := maxPot_one h.toGeo
  have hw0 : 0 < 2*width N α := mul_pos two_pos h.wp
  have hσ : 0 < 1/(2*width N α) := one_div_pos.mpr hw0
  have hrough := decay_lift h hu (show 0 ≤ ((N:ℝ)-α)/4 by linarith [h.lt]) (roughK_pos h.toGeo)
    (fun {_} hr {_} hx => pot_rough h hu hc hr hx)
  filter_upwards [hpos,point_cap h hu hpos,pot_parts hu hpos] with x hx hcap ht
  have hh := (mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ (1+‖x‖)^(((N:ℝ)-α)/4)
    by positivity)).trans (hrough x)
  have hw := Real.rpow_le_rpow (by positivity) hh hσ.le
  have he : (((N:ℝ)-α)/4)*(1/(2*width N α)) = 2*(N:ℝ) := by
    rw [mul_one_div,div_eq_iff hw0.ne']
    linarith [h.wn]
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (show 0 ≤ 1+‖x‖ by positivity),he] at hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hM))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total (u x) 1 with he|he
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hM)
    rw [src,absPow,abs_of_pos hx,← Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_ge hx he (by
      rw [mul_one_div,div_le_iff₀ hw0]
      linarith [h.hpδ,mul_lt_mul_of_pos_right h.hp h.wp,h.wp])
  exact hcap.1.trans (le_mul_of_one_le_right (zero_le_one.trans hM)
    (Real.one_le_rpow (Real.one_le_rpow he (sub_nonneg.mpr h.hp'.le)) hσ.le))

theorem strong_decay (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u)
    (hpos : Pos u) :
    Decay (src p u) (2*(N:ℝ)) (improvedK N α) := by
  filter_upwards [improved h hu hc hpos] with x hx
  intro r hr hrx
  have hr' := zero_lt_one.trans_le hr
  rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le (by linarith : r ≤ 1+‖x‖)
    (by positivity)) (src_nn _ _ _)).trans hx

def maxCharge (N : ℕ) (α : ℝ) :=
  maxPot N α * (2^(N:ℝ)*unitVolume N) + improvedK N α * ∫ y : Space N, farPiece (2*(N:ℝ)) y

theorem maxCharge_pos (h : Geo N α) : 0 < maxCharge N α := by
  exact add_pos_of_pos_of_nonneg
    (mul_pos (zero_lt_one.trans_le (maxPot_one h)) (mul_pos (by positivity) (unitVolume_pos N)))
    (mul_nonneg (improvedK_pos h).le (integral_nonneg (farPiece_nn _)))

theorem source_upper (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u)
    (hpos : Pos u) :
    Integrable (src p u) volume ∧ (∫ y, src p u y) ≤ maxCharge N α := by
  have hK := improvedK_pos h.toGeo
  have hM := zero_lt_one.trans_le (maxPot_one h.toGeo)
  have hi := (blob_int N 2).const_mul (maxPot N α)
  have hj := (farPiece_int h.dim (by linarith [h.n] : (N:ℝ) < 2*(N:ℝ))).const_mul (improvedK N α)
  have hm : AEStronglyMeasurable (src p u) volume :=
    (hu.isSolution.1.1.aemeasurable.abs.pow_const p).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, src p u y ≤ maxPot N α*blob 2 y +
      improvedK N α*farPiece (2*(N:ℝ)) y := by
    filter_upwards [point_cap h hu hpos,strong_decay h hu hc hpos] with x hx hd
    by_cases hx' : ‖x‖ < 2
    · rw [blob,indicator_of_mem (mem_ball_zero_iff.mpr hx'),Pi.one_apply,mul_one]
      exact hx.1.trans (le_add_of_nonneg_right (mul_nonneg hK.le (farPiece_nn _ _)))
    rw [farPiece,indicator_of_mem (mem_Ioi.mpr (by linarith : 1 < ‖x‖))]
    exact (hd _ (by linarith) le_rfl).trans (le_add_of_nonneg_left (mul_nonneg hM.le (blob_nn _ _)))
  have hf : Integrable (src p u) volume := by
    apply (hi.add hj).mono' hm
    filter_upwards [hbound] with y hy
    rw [Real.norm_of_nonneg (src_nn _ _ _)]
    exact hy
  refine ⟨hf,(integral_mono_ae hf (hi.add hj) hbound).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,blob_eq N two_pos]
  rfl

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def minPot (N : ℕ) (α : ℝ) :=
  rieszConstant N α * (1+coreRad N α)^(α-(N:ℝ)) * (width N α^2) * coreMass N α

theorem minPot_pos (h : Geo N α) : 0 < minPot N α := by
  have hc := coreRad_pos h
  have hM := coreMass_pos h
  have hk := h.coeff
  have hw := h.wp
  unfold minPot;positivity

theorem core_low (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    (hc : centered u) :
    ∀ᵐ x ∂volume, minPot N α ≤ Pot α p q u x * (1+‖x‖)^((N:ℝ)-α) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,h.dim⟩⟩
  have hr := coreRad_pos h.toGeo
  have hk := h.coeff
  filter_upwards [hu.isSolution.potential_integrable_on_positive,hpos] with x hi hx
  have hp : 0 < 1+‖x‖ := by positivity
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  let c := rieszConstant N α * ((1+‖x‖)*(1+coreRad N α))^(α-(N:ℝ)) * (width N α^2)
  have he : minPot N α / (1+‖x‖)^((N:ℝ)-α) = c * (∫ y : Space N, blob (coreRad N α) y) := by
    rw [coreRad_eq h.toGeo,minPot,div_eq_mul_inv,← Real.rpow_neg hp.le,
      neg_sub]
    unfold c
    rw [Real.mul_rpow hp.le (by positivity)]
    ring
  rw [he,← integral_const_mul]
  apply integral_mono_ae ((blob_int N _).const_mul _) (hi hx)
  filter_upwards [core_high h hu hpos hc,volume.ae_ne x] with y hy hyx
  change c * blob (coreRad N α) y ≤ rieszKernel N α (x-y)*src p u y
  by_cases h' : ‖y‖ < coreRad N α
  · have hdist : ‖x-y‖ ≤ (1+‖x‖)*(1+coreRad N α) :=
      (norm_sub_le x y).trans (by nlinarith [norm_nonneg x])
    have hxy := sub_ne_zero.mpr (Ne.symm hyx)
    have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy) hdist (sub_nonpos.mpr h.lt.le)
    rw [blob,indicator_of_mem (mem_ball_zero_iff.mpr h'),Pi.one_apply,mul_one,
      rieszKernel_eq_of_ne_zero N α hxy]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hk.le) (hy h').2 (sq_nonneg _)
      (by positivity)
  · rw [blob,indicator_of_notMem (mt mem_ball_zero_iff.mp h'),mul_zero]
    exact mul_nonneg (rieszKernel_nonneg h.ha h.lt _) (src_nn _ _ _)

theorem adjusted_low (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    (hc : centered u) :
    ∀ᵐ x ∂volume, min 1 (minPot N α/2) ≤
      (src p u x)^(2/p-1) * (1+‖x‖)^((N:ℝ)-α) := by
  filter_upwards [core_low h hu hpos hc,pot_eq hu hpos,src_powers h hpos,hpos]
    with x hx he hs hp
  rw [hs.1]
  rcases le_total (u x) 1 with ht|ht
  · have hc' := Real.rpow_le_rpow_of_exponent_ge hp ht (by linarith [h.q8] : 2-p ≤ q-p)
    rw [he] at hx
    have hne : 0 ≤ (1+‖x‖)^((N:ℝ)-α) := by positivity
    exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonneg_right hc' hne])
  exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow ht (sub_nonneg.mpr h.hp'.le))
    (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) (sub_nonneg.mpr h.lt.le)))

theorem charge_mass_lb (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    (hc : centered u) (hi : Integrable (src p u) volume) :
    width N α^2 * coreMass N α ≤ ∫ x, src p u x := by
  rw [← coreRad_eq h.toGeo,← integral_const_mul]
  apply integral_mono_ae ((blob_int N _).const_mul _) hi
  filter_upwards [core_high h hu hpos hc] with x hx
  by_cases h' : ‖x‖ < coreRad N α
  · rw [blob,indicator_of_mem (mem_ball_zero_iff.mpr h'),Pi.one_apply,mul_one]
    exact (hx h').2
  rw [blob,indicator_of_notMem (mt mem_ball_zero_iff.mp h'),mul_zero]
  exact src_nn _ _ _

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def finalK (N : ℕ) (α : ℝ) := rieszConstant N α *
  (improvedK N α * localK N α + maxCharge N α)

theorem finalK_pos (h : Geo N α) : 0 < finalK N α :=
  mul_pos h.coeff (add_pos_of_nonneg_of_pos
    (mul_nonneg (improvedK_pos h).le (localK_nn _ _)) (maxCharge_pos h))

theorem pot_strong (h : Zone N α p q) (hu : Ground α p q u) (hc : centered u) (hpos : Pos u)
    (hr : 1 ≤ r) {x : Space N} (hx : ‖x‖ = 3*r) :
    Pot α p q u x ≤ finalK N α * r^(-((N:ℝ)-α)) := by
  have hr' := zero_lt_one.trans_le hr
  have hK := improvedK_pos h.toGeo
  obtain ⟨hs,hm⟩ := source_upper h hu hc hpos
  have hi := (blow_int hr' (localPiece_int h.dim
    (by linarith [h.ha] : (N:ℝ)-α < (N:ℝ)))).const_mul
    (improvedK N α*r^(-(2*(N:ℝ)))*r^(α-(N:ℝ)))
  have hj : Integrable (fun _ : Space N => (0:ℝ)) volume := integrable_zero _ _ _
  have hk := hs.const_mul (r^(α-(N:ℝ)))
  refine le_trans (pot_covers h.toGeo p q x hi hj hk ?_) ?_
  · filter_upwards [local_dom (α:=α) hr (strong_decay h hu hc hpos) hx] with y hy
    rw [add_zero]
    by_cases he : ‖x-y‖ < 2*r
    · exact (hy he).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (src_nn _ _ _)))
    have hw := Real.rpow_le_rpow_of_nonpos hr' (by linarith : r ≤ ‖x-y‖)
      (sub_nonpos.mpr h.lt.le)
    exact (mul_le_mul_of_nonneg_right hw (src_nn p u y)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (localPiece_nn _ _)))
  · simp only [integral_const_mul,blow_integral hr',integral_zero,add_zero,neg_sub]
    rw [finalK,mul_assoc (rieszConstant N α),add_mul]
    apply mul_le_mul_of_nonneg_left _ h.coeff.le
    apply add_le_add
    · exact local_decay_exp hr hK.le (localK_nn N α)
        (by linarith [h.n] : α-2*(N:ℝ) ≤ α-(N:ℝ))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem adjusted_upper (h : Zone N α p q) (hu : Ground α p q u) (hpos : Pos u)
    (hc : centered u) :
    ∀ᵐ x ∂volume, (src p u x)^(2/p-1) * (1+‖x‖)^((N:ℝ)-α) ≤
      liftCoef N α (finalK N α) ((N:ℝ)-α) := by
  have he := decay_lift h hu (sub_nonneg.mpr h.lt.le) (finalK_pos h.toGeo)
    (fun {_} hr {_} hx => pot_strong h hu hc hpos hr hx)
  filter_upwards [src_powers h hpos,pot_parts hu hpos] with x hx ht
  rw [hx.1]
  exact (mul_le_mul_of_nonneg_right ht.1 (by positivity)).trans (he x)

theorem uniform_with_pos (h : Geo N α)
    (hpos : ∀ {p q : ℝ}, Zone N α p q → ∀ u : Profile N, Ground α p q u → centered u → Pos u) :
    Uniform N α := by
  let lo := min (min (width N α^2*coreMass N α) (min 1 (minPot N α/2))) (min (coreRad N α) (width N α^2))
  let up := max (max (maxCharge N α) (maxMom N α))
    (max (liftCoef N α (finalK N α) ((N:ℝ)-α)) (maxPot N α))
  have hlo : 0 < lo := by
    have h₁ := coreMass_pos h
    have h₂ := minPot_pos h
    have h₃ := coreRad_pos h
    have hw := h.wp
    unfold lo;positivity
  let L := max 1 (max up (1/lo))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  have hl : 1/L ≤ lo := by
    rw [div_le_iff₀ hL',mul_comm]
    exact (div_le_iff₀ hlo).mp ((le_max_right up _).trans (le_max_right _ _))
  have hh : up ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hd : width N α < 1-α/(N:ℝ) := by
    rw [lt_sub_comm,div_lt_iff₀ h.n]
    linarith [h.wn,h.lt]
  have hq : 4 < 8+4*(N:ℝ)/α := by
    have ha := h.ha
    linarith [show 0 ≤ 4*(N:ℝ)/α by positivity]
  refine ⟨L,width N α,8+4*(N:ℝ)/α,hL,h.wp,hd,hq,?_⟩
  intro p q hp hp' hq' u hu hc
  have hz : Zone N α p q := ⟨h,hp,hp',hq'⟩
  have hi := hpos hz u hu hc
  obtain ⟨hint,hub⟩ := source_upper hz hu hc hi
  have h₁ := le_min_iff.mp hl
  have h₂ := le_min_iff.mp h₁.1
  have h₃ := le_min_iff.mp h₁.2
  have h₄ := max_le_iff.mp hh
  have h₅ := max_le_iff.mp h₄.1
  have h₆ := max_le_iff.mp h₄.2
  refine ⟨hint,h₂.1.trans (charge_mass_lb hz hu hi hc hint),hub.trans h₅.1,
    (mom_le hz hu).trans h₅.2,?_,?_,?_,?_⟩
  · filter_upwards [adjusted_low hz hu hi hc] with x hx
    exact h₂.2.trans hx
  · filter_upwards [adjusted_upper hz hu hi hc] with x hx
    exact hx.trans h₆.1
  · filter_upwards [core_high hz hu hi hc,src_powers hz hi] with x hx ht'
    intro hx'
    rw [ht'.2]
    exact h₃.2.trans (hx (hx'.trans_le h₃.1)).1
  · filter_upwards [point_cap hz hu hi] with x hx
    exact hx.1.trans h₆.2

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}

theorem supply_pos {N : ℕ} {α p q : ℝ} (h : UniformWork35.Zone N α p q)
    (u : Profile N) (hu : UniformWork35.Ground α p q u)
    (_hc : centered u) : UniformWork35.Pos u :=
  @ground_pos (⟨N,α,p,q⟩ : Parameters) u hu h.hp'

theorem uniform_bounds (N : ℕ) (α : ℝ) (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ)) :
    Uniform N α :=
  UniformWork35.uniform_with_pos (N:=N) (α:=α) ⟨hN,hα,hα'⟩ (@supply_pos N α)

end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}

open Height033 UniformWork35

theorem breadth_bounds {N : ℕ} {α L : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ)) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ}, 1 < p → p < 2 → 4 < q →
      ∀ {u : Profile N}, Bounds α p q L u → ∀ t : ℝ, 0 < t →
        t^(2/p-1)*(breadth (unit p u) t)^(beta N α) ≤ C ∧
        (t^(q/p-1) < 1/C → 1/C ≤ t^(2/p-1)*(breadth (unit p u) t)^(beta N α)) := by
  have h : Geo N α := ⟨hN,hα,hα'⟩
  have hLp := zero_lt_one.trans_le hL
  have hV := unitVolume_pos N
  have hβ := beta_gt h
  let lo := L⁻¹ ^ beta N α * ((1/(L*(2*L)^((N:ℝ)-α))) * unitVolume N ^ beta N α)
  let up := L ^ beta N α * (L * unitVolume N ^ beta N α)
  let C := max L (max up (1/lo))
  have hlo : 0 < lo := by unfold lo;positivity
  have hC : L ≤ C := le_max_left _ _
  have hCp := hLp.trans_le hC
  have hl : 1/C ≤ lo := by
    rw [div_le_iff₀ hCp,mul_comm]
    exact (div_le_iff₀ hlo).mp ((le_max_right up _).trans (le_max_right _ _))
  have hh : up ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,hL.trans hC,?_⟩
  intro p q hp hp' hq u hu t ht
  have hp0 := zero_lt_one.trans hp
  have hd : 0 < 2/p-1 := sub_pos.mpr ((one_lt_div hp0).mpr hp')
  have he : 0 < q/p-1 := sub_pos.mpr ((one_lt_div hp0).mpr (by linarith))
  let M := ∫ x, src p u x
  have hM : 0 < M := (one_div_pos.mpr hLp).trans_le hu.mass
  have hMu : M⁻¹ ≤ L := by
    have hf : 1/L ≤ M := hu.mass
    rw [div_le_iff₀ hLp,mul_comm] at hf
    rwa [← one_div,div_le_iff₀ hM]
  have hMl : L⁻¹ ≤ M⁻¹ := inv_anti₀ hM hu.mass_le
  obtain ⟨hfin,hhigh⟩ := raw_upper h hL hd ht hu.upper
  rw [breadth_scale h hL hu,Real.mul_rpow (inv_pos.mpr hM).le (breadth_nn _ _),mul_left_comm]
  constructor
  · exact (mul_le_mul (Real.rpow_le_rpow (inv_pos.mpr hM).le hMu hβ.le) hhigh
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (breadth_nn _ _) _))
      (by positivity)).trans hh
  intro hs
  have hs' := hs.trans_le (one_div_le_one_div_of_le hLp hC)
  have hn : NonnegativeAE (src p u) := .of_forall (src_nn _ _)
  have hlow := raw_lower h hL hd he ht hfin hn hu.lower hu.center hs'
  exact hl.trans (mul_le_mul (Real.rpow_le_rpow (inv_pos.mpr hLp).le hMl hβ.le) hlow
    (by positivity) (by positivity))

end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
open Height033
namespace UniformWork35

theorem source_center (hp : 1 < p) (hu : NonnegativeAE u) (hc : centered u) :
    centered (src p u) := by
  obtain ⟨F,hF,hf⟩ := hc
  refine ⟨fun r => (max (F r) 0)^p,?_,?_⟩
  · intro x hx y hy hxy
    exact Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (hF hx hy hxy) le_rfl) (zero_le_one.trans hp.le)
  filter_upwards [hf,hu] with x hx hy
  rw [src,absPow,abs_of_nonneg hy,← hx,max_eq_left hy]

theorem center_dilate (hs : 0 < s) (hc : centered u) : centered (dilate s u) := by
  obtain ⟨F,hF,hf⟩ := hc
  have hi := (inv_pos.mpr hs).le
  refine ⟨fun r => F (s⁻¹*r),?_,?_⟩
  · intro x hx y hy hxy
    exact hF (mem_Ici.mpr (mul_nonneg hi (mem_Ici.mp hx)))
      (mem_Ici.mpr (mul_nonneg hi (mem_Ici.mp hy))) (mul_le_mul_of_nonneg_left hxy hi)
  have hqp := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N))
    (inv_ne_zero hs.ne')
  filter_upwards [hqp.ae hf] with x hx
  rw [dilate,hx,norm_smul,Real.norm_of_nonneg hi]

theorem centered_unit (h : Geo N α) (hL : 1 ≤ L) (hp : 1 < p)
    (hu : NonnegativeAE u) (hc : centered u) (hb : Bounds α p q L u) :
    NonnegativeAE (unit p u) ∧ centered (unit p u) ∧ Integrable (unit p u) volume ∧
      (∫ x, unit p u x) = 1 ∧ ∀ᵐ x ∂volume, unit p u x ≤ L := by
  let M := ∫ x, src p u x
  let s := M^(-(N:ℝ)⁻¹)
  have hM : 0 < M := (one_div_pos.mpr (zero_lt_one.trans_le hL)).trans_le hb.mass
  have hs : 0 < s := Real.rpow_pos_of_pos hM _
  have he : s^N = M⁻¹ := by
    rw [show s = M^(-(N:ℝ)⁻¹) by rfl,Real.rpow_neg hM.le,inv_pow,← Real.rpow_natCast,
      Real.rpow_inv_rpow hM.le h.n.ne']
  have hi : Integrable (dilate s (src p u)) volume :=
    (integrable_comp_smul_iff volume (src p u) (inv_ne_zero hs.ne')).mpr hb.int
  have hm : (∫ x, dilate s (src p u) x) = 1 := by
    unfold dilate
    rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hs.le,
      finrank_euclideanSpace_fin,he,smul_eq_mul]
    exact inv_mul_cancel₀ hM.ne'
  have hn : NonnegativeAE (dilate s (src p u)) :=
    .of_forall fun x => src_nn p u (s⁻¹ • x)
  have hu' := center_dilate hs (source_center hp hu hc)
  have hcap : ∀ᵐ x ∂volume, dilate s (src p u) x ≤ L :=
    (Measure.quasiMeasurePreserving_smul _ (inv_ne_zero hs.ne')).ae hb.cap
  exact ⟨hn,hu',hi,hm,hcap⟩

theorem reg_from_bounds (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hb : ∀ t : ℝ, 0 < t → t^(2/p-1)*breadth u t^(beta N α) ≤ C ∧
      (t^(q/p-1) < 1/C → 1/C ≤ t^(2/p-1)*breadth u t^(beta N α)))
    {A : ℝ → ℝ} (ha : Ladder A) (hm : (∫ s, A s ∂seg 1) ≤ L)
    (he : ∀ s ∈ Ioo (0:ℝ) 1,
      A s = (breadth u (prefixH A s))⁻¹ ∧ 0 < breadth u (prefixH A s)) :
    Reg N α p q (max C L) A := by
  have hc := zero_lt_one.trans_le hC
  have hh : C ≤ max C L := le_max_left _ _
  refine ⟨ha,hm.trans (le_max_right _ _),?_,?_⟩
  · intro s hs
    obtain ⟨heq,hb'⟩ := he s hs
    have ht := (hb _ (ha.pre_pos hs)).1
    rw [heq,Real.inv_rpow hb'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact ht.trans hh
  · intro s hs ht
    obtain ⟨heq,hb'⟩ := he s hs
    have hx := ((hb _ (ha.pre_pos hs)).2 (ht.trans_le (one_div_le_one_div_of_le hc hh)))
    have hl := (one_div_le_one_div_of_le hc hh).trans hx
    have hh' := zero_lt_one.trans_le hL
    rw [heq,Real.inv_rpow hb'.le,← one_div,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity : 0 < max C L)] at hl
    linarith only [hl]

end UniformWork35
end Height036
end
end

section
open Height033
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036

variable {N : ℕ} {v : Profile N} {b t : ℝ} 
open TfcTf000.OriginalRearrangement

structure CapSeed {N : ℕ} (v : Profile N) : Prop where
  nonnegative : NonnegativeAE v
  l1 : Integrable v volume
  l2 : MemLp v 2 volume
  one : (∫ x, v x) = 1
  rad : centered v

theorem seed_of_cap {C : ℝ} (hn : NonnegativeAE v) (hc : centered v)
    (hi : Integrable v volume) (h1 : (∫ x, v x) = 1)
    (hcap : ∀ᵐ x ∂volume, v x ≤ C) : CapSeed v := by
  refine ⟨hn,hi,?_,h1,hc⟩
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  apply (hi.const_mul C).mono' (hi.aestronglyMeasurable.pow 2)
  filter_upwards [hn,hcap] with x hx hb
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right hb hx

theorem CapSeed.quantile_ae (h : CapSeed v) (hN : 1 ≤ N) :
    v =ᵐ[volume] quantileRadialRepresentative v := by
  obtain ⟨F,hF,hv⟩ := h.rad
  let w : Profile N := fun x => max 0 (F ‖x‖)
  have he : v =ᵐ[volume] w := by
    filter_upwards [hv,h.nonnegative] with x hx hx'
    change v x = max 0 (F ‖x‖)
    rw [← hx,max_eq_right hx']
  have hm : IsSymmetricDecreasingRearrangement v w := by
    refine ⟨h.l2.aemeasurable,h.nonnegative,fun _ ht => superlevelDistribution_lt_top h.l2 ht,
      h.l2.aemeasurable.congr he,fun _ => le_max_left _ _,?_,?_⟩
    · refine ⟨fun r => max 0 (F r),fun r hr s hs hrs =>
        max_le_max le_rfl (hF (mem_Ici.mpr (mem_Ioi.mp hr).le) (mem_Ici.mpr (mem_Ioi.mp hs).le) hrs),fun _ _ => le_max_left _ _,fun _ _ => rfl⟩
    · intro t ht
      apply measure_congr
      filter_upwards [he] with x hx
      exact (show t < w x ↔ t < v x from by rw [hx])
  have hm' : IsSymmetricDecreasingRearrangement v (quantileRadialRepresentative v) := by
    refine ⟨h.l2.aemeasurable,h.nonnegative,fun _ ht => superlevelDistribution_lt_top h.l2 ht,
      (quantileRadialRepresentative_measurable hN h.l2).aemeasurable,
      quantileRadialRepresentative_nonnegative h.l2,?_,?_⟩
    · refine ⟨quantileRadialProfile v,quantileRadialProfile_antitoneOn h.l2,
        fun _ hr => quantileRadialProfile_nonnegative h.l2 hr,?_⟩
      intro x hx
      simp only [quantileRadialRepresentative,radialRepresentative,ite_eq_right hx]
    · exact fun _ ht => quantileRadialRepresentative_superlevel_measure hN h.l2 ht
  exact he.trans (IsSymmetricDecreasingRearrangement.unique_ae hN hm hm')

theorem CapSeed.breadth_anti (h : CapSeed v) :
    AntitoneOn (breadth v) (Ioi 0) := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (superlevelDistribution_lt_top h.l2 hx).ne
    (superlevelDistribution_antitone v hxy)

theorem CapSeed.breadth_mass (h : CapSeed v) (hN : 1 ≤ N)
    (he : v =ᵐ[volume] quantileRadialRepresentative v) (hb : ∀ᵐ x ∂volume, v x ≤ b) :
    Integrable (breadth v) (seg b) ∧ (∫ t, breadth v t ∂seg b) = 1 := by
  let q := quantileRadialRepresentative v
  let F : Space N → ℝ → ℝ := fun x t => if t < q x then 1 else 0
  have hq : Measurable q := quantileRadialRepresentative_measurable hN h.l2
  have hm : Measurable (uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd (hq.comp measurable_fst))
      measurable_const measurable_const
  have hx : ∀ᵐ x ∂volume, Integrable (F x) (seg b) ∧
      (∀ᵐ t ∂seg b, 0 ≤ F x t) ∧ (∫ t, F x t ∂seg b) = v x := by
    filter_upwards [he,hb,h.nonnegative] with x hx hb' hx'
    have hf : F x = (Iio (v x)).indicator 1 := by
      ext t
      simp only [F,q,indicator,mem_Iio,Pi.one_apply,hx]
    rw [hf]
    refine ⟨(integrable_const (1:ℝ)).indicator measurableSet_Iio,.of_forall ?_,seg_below hx' hb'⟩
    intro t
    simp only [indicator,Pi.one_apply]
    split <;> simp
  have hy : ∀ᵐ t ∂seg b, Integrable (fun x => F x t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ F x t) ∧ (∫ x, F x t) = breadth v t := by
    filter_upwards [on_seg] with t ht
    have hs : MeasurableSet {x | t < q x} := measurableSet_lt measurable_const hq
    have heq := quantileRadialRepresentative_superlevel_measure hN h.l2 ht.1
    have hef : (fun x => F x t) = {x | t < q x}.indicator 1 := by
      ext x
      simp only [F,indicator,mem_ofPred_eq,Pi.one_apply]
    have hfin : volume {x | t < q x} < ∞ := heq.trans_lt (superlevelDistribution_lt_top h.l2 ht.1)
    rw [hef]
    refine ⟨(integrable_indicator_iff hs).mpr (integrableOn_const hfin.ne),.of_forall ?_,?_⟩
    · intro x
      change 0 ≤ if t < q x then (1:ℝ) else 0
      split <;> simp
    · rw [integral_indicator_one hs,measureReal_def]
      exact congrArg ENNReal.toReal heq
  obtain ⟨hi,hj⟩ := nn_fubini hm hx hy
  exact ⟨hi.mp h.l1,(hj h.l1).symm.trans h.one⟩

end Height036
end
end

section
open Height033
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036

variable {N : ℕ} {v : Profile N} {b t : ℝ}

theorem CapSeed.at_level (h : CapSeed v) (hN : 1 ≤ N) (ht : 0 < t) {x : Space N}
    (hx : x ≠ 0) :
    breadth v t * unitBall N (breadth v t)⁻¹ x =
      (Iio (quantileRadialRepresentative v x)).indicator (1 : ℝ → ℝ) t := by
  have hp := (superlevelDistribution_lt_top h.l2 ht).ne
  have he : ENNReal.ofReal (breadth v t) = superlevelDistribution v t :=
    ENNReal.ofReal_toReal hp
  let r := volumeRadius N (superlevelDistribution v t)
  have hb : t < quantileRadialRepresentative v x ↔ x ∈ Metric.ball (0 : Space N) r := by
    change x ∈ {y | t < quantileRadialRepresentative v y} ↔ _
    rw [quantileRadialRepresentative_superlevel_eq hN h.l2 ht,Set.mem_sdiff,mem_singleton_iff,
      and_iff_left hx]
  rw [unitBall,inv_inv,he]
  by_cases hxt : t < quantileRadialRepresentative v x
  · have hpos : breadth v t ≠ 0 := by
      intro hz
      have hx' := hb.mp hxt
      rw [hz,ENNReal.ofReal_zero] at he
      unfold r at hx'
      rw [← he,volumeRadius_zero hN,Metric.mem_ball,dist_zero_right] at hx'
      exact not_lt_of_ge (norm_nonneg x) hx'
    rw [indicator_of_mem (hb.mp hxt),indicator_of_mem (mem_Iio.mpr hxt),
      Pi.one_apply,mul_inv_cancel₀ hpos]
  · rw [indicator_of_notMem (mt hb.mpr hxt),indicator_of_notMem (mt mem_Iio.mp hxt),mul_zero]

theorem CapSeed.breadth_pos (h : CapSeed v) (ht : 0 < t)
    (h1 : (flux b (breadth v)).real univ = 1)
    (hs : front (flux b (breadth v)) t < 1) : 0 < breadth v t := by
  by_contra! hz
  have he : Iic t =ᵐ[flux b (breadth v)] univ := by
    apply (ae_withDensity_iff (breadth_meas v).ennreal_ofReal).mpr
    filter_upwards [on_seg] with s hs'
    intro hne
    refine iff_of_true ?_ (mem_univ s)
    by_contra hle
    have hst : t ≤ s := le_of_not_ge hle
    exact hne (ENNReal.ofReal_eq_zero.mpr ((h.breadth_anti ht hs'.1 hst).trans hz))
  exact hs.ne (by rw [front,measureReal_congr he,h1])

theorem ladder_of_cap (hN : 1 ≤ N) {v : Profile N} {b : ℝ} (hb : 1 ≤ b)
    (hnn : NonnegativeAE v) (hc : centered v) (hi : Integrable v volume)
    (h1 : (∫ x, v x) = 1) (hb' : ∀ᵐ x ∂volume, v x ≤ b) :
    ∃ A : ℝ → ℝ, Ladder A ∧ v =ᵐ[volume] layer N A ∧ (∫ s, A s ∂seg 1) ≤ b ∧
      ∀ s ∈ Ioo 0 1, A s = (breadth v (prefixH A s))⁻¹ ∧ 0 < breadth v (prefixH A s) := by
  have h := seed_of_cap hnn hc hi h1 hb'
  have he := h.quantile_ae hN
  obtain ⟨hi,h1⟩ := h.breadth_mass hN he hb'
  let W := breadth v
  have hW : Measurable W := breadth_meas _
  have hn : 0 ≤ᵐ[seg b] W := .of_forall (breadth_nn _)
  have htot : (flux b W).real univ = 1 := (flux_total hi hn).trans h1
  let _ := flux_finite hi
  obtain ⟨Q,hQ,hm,hq⟩ := quantile _ htot (zero_le_one.trans hb) ((flux_abs b W).ae_le on_seg)
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 < W (Q s) :=
    h.breadth_pos (hq s hs).1.1 htot (by rw [(hq s hs).2]; exact hs.2)
  let A := fun s => (W (Q s))⁻¹
  have hmA : Measurable A := (hW.comp hQ.measurable).inv
  have hpA (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 < A s := inv_pos.mpr (hpos s hs)
  have hmon : MonotoneOn A (Ioo 0 1) := by
    intro s hs t ht hst
    exact one_div_le_one_div_of_le (hpos t ht) (h.breadth_anti (hq s hs).1.1 (hq t ht).1.1
      (hm.monotoneOn hs ht hst)) |>.trans_eq (one_div (W (Q t))) |>
        (fun hh => (one_div (W (Q s))).symm.le.trans hh)
  have hv : Integrable (fun t => (W t)⁻¹) (flux b W) := by
    apply (integrable_withDensity_iff_integrable_smul' hW.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (breadth_nn v t),smul_eq_mul]
    by_cases hz : W t = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ hz,Real.norm_of_nonneg zero_le_one]
  have hiA : Integrable A (seg 1) := hQ.integrable_comp_of_integrable hv
  have hsum : (∫ s, A s ∂seg 1) ≤ b := by
    unfold A
    rw [integral_transport hQ (show Measurable (fun t => (W t)⁻¹) from hW.inv),
      flux_integral hW.aemeasurable hn]
    have hbd : (∫ _s, (1:ℝ) ∂seg b) = b := by
      rw [integral_const,smul_eq_mul,measureReal_def,seg,Measure.restrict_apply_univ,
        Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (zero_le_one.trans hb),mul_one]
    refine le_trans ?_ hbd.le
    have hw : Integrable (fun t => W t * (W t)⁻¹) (seg b) := by
      apply (integrable_const (1:ℝ)).mono' ((hW.mul hW.inv).aestronglyMeasurable)
      filter_upwards with t
      rw [Pi.mul_apply,Pi.inv_apply]
      by_cases hz : W t = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ hz,Real.norm_of_nonneg zero_le_one]
    apply integral_mono hw (integrable_const _)
    intro t
    by_cases hz : W t = 0
    · simp [hz]
    · exact (mul_inv_cancel₀ hz).le
  have heq (s : ℝ) (hs : s ∈ Ioo 0 1) : prefixH A s = Q s := by
    let H := (Iio (Q s)).indicator (fun t => (W t)⁻¹)
    have hH : Measurable H := hW.inv.indicator measurableSet_Iio
    have heq₁ : (Iic s).indicator A =ᵐ[seg 1] fun r => H (Q r) := by
      filter_upwards [on_seg,ae_restrict_of_ae (volume.ae_ne s)] with r hr hn
      unfold H
      rcases hn.lt_or_gt with hrs | hrs
      · rw [indicator_of_mem (mem_Iic.mpr hrs.le),indicator_of_mem (mem_Iio.mpr (hm hr hs hrs))]
      · rw [indicator_of_notMem (show r ∉ Iic s from not_le.mpr hrs),
          indicator_of_notMem (show Q r ∉ Iio (Q s) from not_lt.mpr (hm hs hr hrs).le)]
    rw [prefixH,← integral_indicator measurableSet_Iic,integral_congr_ae heq₁,integral_transport hQ hH,
      flux_integral hW.aemeasurable hn]
    refine Eq.trans ?_ (seg_below (hq s hs).1.1.le (hq s hs).1.2.le)
    apply integral_congr_ae
    filter_upwards [on_seg] with t ht
    unfold H
    by_cases htq : t < Q s
    · have hwt : 0 < W t := (hpos s hs).trans_le
        (h.breadth_anti ht.1 (hq s hs).1.1 htq.le)
      rw [indicator_of_mem (mem_Iio.mpr htq),indicator_of_mem (mem_Iio.mpr htq),
        Pi.one_apply,mul_inv_cancel₀ hwt.ne']
    · rw [indicator_of_notMem (mt mem_Iio.mp htq),indicator_of_notMem (mt mem_Iio.mp htq),mul_zero]
  refine ⟨A,⟨hmA,hiA,hpA,hmon⟩,?_,hsum,?_⟩
  swap
  · intro s hs
    rw [heq s hs]
    exact ⟨rfl,hpos s hs⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  filter_upwards [he,hb',h.nonnegative,volume.ae_ne (0 : Space N)] with x hx hb'' hn' hx'
  have hfun : Measurable (fun t => unitBall N (W t)⁻¹ x) := atom_meas hW.inv measurable_const
  change v x = ∫ s, unitBall N (W (Q s))⁻¹ x ∂seg 1
  rw [integral_transport hQ hfun,flux_integral hW.aemeasurable hn]
  refine (seg_below hn' hb'').symm.trans ?_
  apply integral_congr_ae
  filter_upwards [on_seg] with t ht
  rw [hx]
  exact (h.at_level hN ht.1 hx').symm

end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}

open Height033 UniformWork35

theorem reg_of_bounds {N : ℕ} {α L : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hα' : α < (N:ℝ)) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ}, 1 < p → p < 2 → 4 < q →
      ∀ {u : Profile N}, IsGroundState ⟨N,α,p,q⟩ u → centered u → Bounds α p q L u →
        ∃ A : ℝ → ℝ, Reg N α p q C A ∧ unit p u =ᵐ[volume] layer N A := by
  obtain ⟨C,hC,h⟩ := breadth_bounds hN hα hα' hL
  have hg : Geo N α := ⟨hN,hα,hα'⟩
  refine ⟨max C L,hC.trans (le_max_left _ _),?_⟩
  intro p q hp hp' hq u hu hc hb
  have hn : NonnegativeAE u := hu.isSolution.2.1
  obtain ⟨hnn,huC,hi,h₁,hcap⟩ := centered_unit hg hL hp hn hc hb
  obtain ⟨A,ha,he,hm,hf⟩ := ladder_of_cap hg.dim hL hnn huC hi h₁ hcap
  exact ⟨A,reg_from_bounds hL hC (h hp hp' hq hb) ha hm hf,he⟩

end Height036
end
end

end Tf035Proof
