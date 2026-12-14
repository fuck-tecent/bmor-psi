import Conjectures.Tfc.Tf052.Prior45CollisionTest
import Conjectures.Tfc.Tf052.Prior45CollisionOrth
import Conjectures.Tfc.Tf052.Prior45Plateau
noncomputable section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g h : Profile N}

private theorem extractPoint {u : ℕ → Profile N} (hf : MemLp f 2 volume)
    (hu : ∀ i, MemLp (u i) 2 volume) (ht : Tendsto (fun i => massL2 (u i-f)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, Tendsto (fun i => u (φ i) x) atTop (𝓝 (f x)) := by
  have he := ENNReal.tendsto_ofReal ht.sqrt
  rw [sqrt_zero,ENNReal.ofReal_zero] at he
  have h : Tendsto (fun i => eLpNorm (u i-f) 2 volume) atTop (𝓝 0) := by
    apply he.congr'
    refine Eventually.of_forall fun i => ?_
    have hd := (hu i).sub hf
    have hm : massL2 (u i-f) = ‖hd.toLp _‖^2 := by
      rw [Weak.l2sq]
      simp only [massL2,lebesgue,sq_abs]
    change ENNReal.ofReal √(massL2 (u i-f)) = eLpNorm (u i-f) 2 volume
    rw [hm,sqrt_sq (norm_nonneg _),← Lp.eNorm_toLp hd]
    exact ofReal_norm _
  have hμ : TendstoInMeasure volume u atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) h
  exact hμ.exists_seq_tendsto_ae

private theorem radialLimit {d : ℕ → Profile N} (hs : Strong d h)
    (hd : ∀ i, ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, d i x = F ‖x‖) :
    ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ := by
  choose F e using hd
  refine ⟨fun r => limUnder atTop (fun i => F i r),?_⟩
  filter_upwards [hs.point, ae_all_iff.mpr e] with x hx ex
  exact (hx.congr' (Eventually.of_forall ex)).limUnder_eq.symm

private theorem collisionEnd {C L : ℝ} (hm : 1 < m) (hL : 0 < L)
    (hh : MemLp h 2 volume) (hu : massL2 h = 1)
    (hi : Integrable (fun x => L*((m-1)*f x^(m-2)+C)*h x^2) volume)
    (hl : (∫ x, L*((m-1)*f x^(m-2)+C)*h x^2) ≤ L*(C+1)-criticalForm f+criticalForm h) :
    Integrable (fun x => f x^(m-2)*h x^2) volume ∧
      criticalForm f-L+L*(m-1)*(∫ x, f x^(m-2)*h x^2) ≤ criticalForm h := by
  have he : (fun x => L*((m-1)*f x^(m-2)+C)*h x^2) =
      (fun x => L*(m-1)*(f x^(m-2)*h x^2) + L*C*h x^2) := by ext; ring
  rw [he] at hi hl
  have hj := hh.integrable_sq.const_mul (L*C)
  have hk : Integrable (fun x => L*(m-1)*(f x^(m-2)*h x^2)) volume := by
    apply (hi.sub hj).congr
    filter_upwards with x
    exact add_sub_cancel_right _ _
  refine ⟨?_,?_⟩
  · have h0 := mul_pos hL (sub_pos.mpr hm)
    apply (hk.div_const (L*(m-1))).congr
    filter_upwards with x
    exact mul_div_cancel_left₀ _ h0.ne'
  · have hu' : (∫ x, h x^2) = 1 := by simpa only [massL2,lebesgue,sq_abs] using hu
    rw [integral_add hk hj,integral_const_mul, integral_const_mul,hu'] at hl
    linarith

theorem collision (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) {g : ℕ → Profile N}
    (hg : ∀ i, maxer (offset N) m (g i)) (hne : ∀ i, ¬ f =ᵐ[volume] g i)
    (ht : Tendsto (fun i => massL2 (g i-f)) atTop (𝓝 0)) :
    let L := m/((N:ℝ)*(2-m))
    ∃ h : Profile N, MemLp h 2 volume ∧ massL2 h = 1 ∧
      (∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, h x = F ‖x‖) ∧ FiniteNearForm h ∧
      Integrable (fun x => f x^(m-2)*h x^2) volume ∧ dot f h = 0 ∧
      criticalForm f-L+L*(m-1)*(∫ x, f x^(m-2)*h x^2) ≤ criticalForm h := by
  intro L
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hm0 := zero_lt_one.trans hm
  have hL : 0 < L := div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu))
  have hF := domain_max hn hm0 hu hf
  obtain ⟨ψ,hψ,htg⟩ := extractPoint hF.2.l2 (fun i => (domain_max hn hm0 hu (hg i)).2.l2) ht
  let u := g ∘ ψ
  have hG i := domain_max hn hm0 hu (hg (ψ i))
  have pos {v : Profile N} (hv : maxer (offset N) m v) : ∀ᵐ x ∂volume, 0 < v x := by
    obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hv
    exact hs.mono hp
  have hp := pos hf
  have hq i := pos (hg (ψ i))
  -- Normalize the signed difference as in Tf042.Obstruction.normalize_collision.
  have hw (i) : Domain m (f-u i) := hF.2.sub (hG i).2
  have hmz (i) : 0 < massL2 (f-u i) := by
    refine lt_of_le_of_ne (massL2_nonneg _) ?_
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |(f-u i) x|)
      (sq_int (hw i).l2)).mp he.symm
    apply hne (ψ i)
    filter_upwards [he'] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hx))
  let t := fun i => √(massL2 (f-u i))
  have pt i : 0 < t i := sqrt_pos.mpr (hmz i)
  have tt : Tendsto t atTop (𝓝 0) := by
    have ht' := (ht.comp hψ.tendsto_atTop).sqrt
    rw [sqrt_zero] at ht'
    refine ht'.congr' (Eventually.of_forall fun i => ?_)
    change √(massL2 (u i-f)) = √(massL2 (f-u i))
    simp only [massL2,Pi.sub_apply,abs_sub_comm (u i _) (f _)]
  let d := fun i => P2Mass.amplitude (t i)⁻¹ (f-u i)
  have hd (i) : Domain m (d i) := (hw i).scale _
  have h1 i : massL2 (d i)=1 := by
    unfold d t
    rw [P2Mass.massL2_amplitude,inv_pow,sq_sqrt (hmz i).le,inv_mul_cancel₀ (hmz i).ne']
  have he (i) (x) : t i*d i x = f x-u i x := mul_inv_cancel_left₀ (pt i).ne' _
  obtain ⟨c,C,hc,_,hb⟩ := secLower hn hm hu
  let W := fun i (x : TfcTf000.Space N) => L*(secPower (m-1) (f x) (u i x)+C)
  let V := fun x => L*((m-1)*f x^(m-2)+C)
  have hw' i : ∀ᵐ x ∂volume, L*c*(1+‖x‖)^((N:ℝ)*(2-m)/m) ≤ W i x := by
    filter_upwards [hb f (u i) hf.2.1 (hg (ψ i)).2.1 hF.1.1.moment_m
      (hG i).1.1.moment_m hp (hq i)] with x hx
    unfold W
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hx) hL.le
  have hv : ∀ᵐ x ∂volume, Tendsto (fun i => W i x) atTop (𝓝 (V x)) := by
    filter_upwards [hp,htg] with x hx ex
    exact ((secLim m hx tendsto_const_nhds ex).add_const C).const_mul L
  have hb' i : Test 0 (L*(C+1)-criticalForm f) (W i) (d i) :=
    collisionTest hn hm hu hf (hg (ψ i)) hp (hq i) (hd i) (h1 i) (pt i) (he i) C
  obtain ⟨φ,hφ,h,hs,hnear,hi,hl⟩ := recover hn (div_pos (mul_pos hn0 (sub_pos.mpr hu)) hm0)
    (mul_pos hL hc) tendsto_const_nhds tendsto_const_nhds hw' hv hb'
  obtain ⟨hi',hl'⟩ := collisionEnd hm hL hs.mem hs.unit hi hl
  refine ⟨h,hs.mem,hs.unit,radialLimit hs ?_,hnear,hi',?_,hl'⟩
  · intro i
    obtain ⟨F,_,eF⟩ := hf.2.1
    obtain ⟨G,_,eG⟩ := (hg (ψ (φ i))).2.1
    refine ⟨fun r => (t (φ i))⁻¹*(F r-G r),?_⟩
    filter_upwards [eF,eG] with x hx gx
    change (t (φ i))⁻¹*(f x-g (ψ (φ i)) x) = _
    rw [hx,gx]
  · refine collisionOrth hF.2.l2 hF.1.1.moment_two (fun i => (hd (φ i)).l2)
      (fun i => h1 (φ i)) (fun i => pt (φ i)) (tt.comp hφ.tendsto_atTop) ?_ hs
    intro i
    simp only [he,sub_sub_cancel]
    exact (hG (φ i)).1.1.moment_two
end TF45
