import Conjectures.Tfc.Tf044.Prior45Weight
import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf044.Prior45Low
import Conjectures.Tfc.Tf044.Prior45Plateau

-- Adapted from Goldbach Proofs Tf045.Sec (Apache-2.0).
section Prior45Sec
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

theorem secLower (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f g : Profile N,
    (∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x = F ‖x‖) →
    (∃ G : ℝ → ℝ, AntitoneOn G (Ici 0) ∧ ∀ᵐ x ∂volume, g x = G ‖x‖) →
    (∫ x, |f x|^m) = 1 → (∫ x, |g x|^m) = 1 →
    (∀ᵐ x ∂volume, 0 < f x) → (∀ᵐ x ∂volume, 0 < g x) →
    ∀ᵐ x ∂volume, c*(1+‖x‖)^((N:ℝ)*(2-m)/m)-C ≤ Dot042.secPower (m-1) (f x) (g x) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨c,C,hc,hC,h⟩ := uniformGrowth (N:=N) hm hu 0 (m-1) (sub_pos.mpr hm)
  refine ⟨c,C,hc,hC,?_⟩
  rintro f g ⟨F,hF,he⟩ ⟨G,hG,hg⟩ hf1 hg1 hp hq
  have h₁ := h hF he hf1 (radialPos hF he hp)
  have h₂ := h hG hg hg1 (radialPos hG hg hq)
  filter_upwards [he,hg,hp,hq] with x ex gx px qx
  obtain ⟨v,hv,ev⟩ := Dot042.power_between (m-1) px qx
  rw [ev,show m-1-1 = m-2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ((lt_min px qx).trans_le hv.1) hv.2 (by linarith : m-2 ≤ 0))
    (sub_pos.mpr hm).le)
  rcases le_total (f x) (g x) with hl|hl
  · rw [max_eq_right hl,gx]
    simpa only [zero_add] using h₂ _ (norm_nonneg x)
  · rw [max_eq_left hl,ex]
    simpa only [zero_add] using h₁ _ (norm_nonneg x)

theorem secLim (m : ℝ) {a b : ℕ → ℝ} {z : ℝ} (hz : 0 < z)
    (ha : Tendsto a atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (fun i => Dot042.secPower (m-1) (a i) (b i)) atTop (𝓝 ((m-1)*z^(m-2))) := by
  let v (i : ℕ) := if h : 0 < a i ∧ 0 < b i then
    (Dot042.power_between (m-1) h.1 h.2).choose else z
  have hv : ∀ᶠ i in atTop, v i ∈ Icc (min (a i) (b i)) (max (a i) (b i)) ∧
      Dot042.secPower (m-1) (a i) (b i) = (m-1)*(v i)^(m-2) := by
    filter_upwards [ha.eventually (lt_mem_nhds hz),hb.eventually (lt_mem_nhds hz)] with i hi hj
    unfold v
    rw [show m-2=m-1-1 by ring,dite_eq_left (And.intro hi hj)]
    exact (Dot042.power_between (m-1) hi hj).choose_spec
  have hv' : Tendsto v atTop (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ha.min hb) (by simpa using ha.max hb)
      (hv.mono fun _ h => h.1.1) (hv.mono fun _ h => h.1.2)
  exact (tendsto_const_nhds.mul (hv'.rpow_const (Or.inl hz.ne'))).congr'
    (hv.mono fun _ h => h.2.symm)

theorem secInt {f g : Profile N} (hm : 1 < m)
    (hf : MemLp f (ENNReal.ofReal m) volume) (hg : MemLp g (ENNReal.ofReal m) volume)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hq : ∀ᵐ x ∂volume, 0 < g x) :
    Integrable (fun x => Dot042.secPower (m-1) (f x) (g x)*(f x-g x)^2) volume := by
  have hm0 := zero_lt_one.trans hm
  have hi {F : Profile N} (h : MemLp F (ENNReal.ofReal m) volume) :
      Integrable (fun x => |F x|^m) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm0.le] using
      (integrable_norm_rpow_iff h.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hm0)
        ENNReal.ofReal_ne_top).mpr h
  have he (x : Space N) : Dot042.secPower (m-1) (f x) (g x)*(f x-g x)^2 =
      ((f x)^(m-1)-(g x)^(m-1))*(f x-g x) := by
    rw [sq,← mul_assoc,Dot042.secPower_mul]
  simp_rw [he]
  refine ((hi hf).add (hi hg)).mono' ?_ ?_
  · have ha := hf.aestronglyMeasurable.aemeasurable
    have hb := hg.aestronglyMeasurable.aemeasurable
    exact (((ha.pow_const (m-1)).sub (hb.pow_const (m-1))).mul (ha.sub hb)).aestronglyMeasurable
  filter_upwards [hp,hq] with x ha hb
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_pos ha, abs_of_pos hb]
  have hn : 0 ≤ ((f x)^(m-1)-(g x)^(m-1))*(f x-g x) := by
    rcases le_total (g x) (f x) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le h (by linarith))) (sub_nonneg.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow ha.le h (by linarith))) (sub_nonpos.mpr h)
  rw [abs_of_nonneg hn]
  have heq (z : ℝ) (hz : 0 < z) : z^(m-1)*z = z^m := by
    rw [←Real.rpow_add_one hz.ne', sub_add_cancel]
  nlinarith [heq _ ha, heq _ hb, mul_pos (Real.rpow_pos_of_pos ha (m-1)) hb,
    mul_pos (Real.rpow_pos_of_pos hb (m-1)) ha]
end TF45
end
end Prior45Sec

-- Adapted from Goldbach Proofs Tf045.CollisionTest (Apache-2.0).
section Prior45CollisionTest
noncomputable section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042
namespace TF45
variable {N : ℕ} {m : ℝ} {f g h : Profile N}

theorem collisionTest (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : maxer (offset N) m g)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hq : ∀ᵐ x ∂volume, 0 < g x)
    (hd : Domain m h) (h1 : massL2 h = 1) {t : ℝ} (ht : 0 < t)
    (he : ∀ x, t*h x=f x-g x) (C : ℝ) :
    let L := m/((N:ℝ)*(2-m))
    Test 0 (L*(C+1)-criticalForm f) (fun x => L*(secPower (m-1) (f x) (g x)+C)) h := by
  intro L
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hm' := zero_lt_one.trans hm
  let s := fun x => secPower (m-1) (f x) (g x)
  have hi : Integrable (fun x => s x*h x^2) volume := by
    have hh := secInt hm (domain_max hn hm' hu hf).2.lm (domain_max hn hm' hu hg).2.lm hp hq
    apply (hh.div_const (t^2)).congr
    filter_upwards with x
    unfold s
    rw [←he x,mul_pow]
    field_simp
  have hh := hd.l2.integrable_sq
  have hm2 : (∫ x, h x^2) = 1 := by simpa only [massL2,lebesgue,sq_abs] using h1
  have heq : (fun x => L*(s x+C)*h x^2) = (fun x => L*(s x*h x^2+C*h x^2)) := by
    ext x; ring
  refine ⟨le_rfl,hn0,hd.l2,?_,?_,fun _ => ⟨hd.near,?_⟩,fun a => (lt_irrefl _ a).elim⟩
  · exact h1
  · rw [heq]
    exact (hi.add (hh.const_mul C)).const_mul L
  have hl := linear_eq hn hm hu hf hg hd hd ht he
  have hmixed : mixed h h = criticalForm h := by
    unfold mixed
    rw [show h+h = (fun x => 2*h x) by ext x; simp [two_mul],energy_scale hn hm' hu hd]
    ring
  have hdot : dot h h = 1 := by simpa only [dot, sq] using hm2
  have heq' : dot (fun x => coef m (f x) (g x)*h x) h =
      m/(2-m)*((∫ x, s x*h x^2) - 1) := by
    rw [← hm2,← integral_sub hi hh,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold coef s
    ring
  rw [hmixed,hdot,heq',mul_one] at hl
  rw [heq,integral_const_mul, integral_add hi (hh.const_mul C),integral_const_mul,hm2]
  have he' : (N:ℝ) * L = m/(2-m) := by
    unfold L; field_simp
  rw [←he'] at hl
  apply le_of_mul_le_mul_left _ hn0
  linarith
end TF45
end
end Prior45CollisionTest

-- Adapted from Goldbach Proofs Tf045.Collision (Apache-2.0).
section Prior45Collision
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
end
end Prior45Collision

-- Adapted from Goldbach Proofs Tf045.Isolated (Apache-2.0).
section Prior45Isolated
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology
open Tf042Selection.Selection033 Dot042

namespace TF45
theorem isolated {N : ℕ} (hn : 1 ≤ N) {p : ℝ} (hp : 1 < p) (_hu : p < 2)
    (anti : ∀ {f : Profile N}, maxer (offset N) (2/p) f → ∀ g : ℕ → Profile N,
      (∀ i, maxer (offset N) (2/p) (g i)) → (∀ i, ¬ f =ᵐ[volume] g i) →
      Tendsto (fun i => massL2 (g i-f)) atTop (𝓝 0) → False) :
    ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → CenteredRadial f →
    ∃ r : ℝ, 0 < r ∧ ∀ u : Profile N, CenteredRadial u → IsGlobalMaximizer N (2/p) u →
      massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f := by
  intro f hf cf
  have fm := (maxer_iff hn hp (offset N)).mpr ⟨hf,bounded_global hn hp hf cf⟩
  by_contra h
  have near (i : ℕ) : ∃ g : Profile N, maxer (offset N) (2/p) g ∧
      ¬ f =ᵐ[volume] g ∧ massL2 (g-f) ≤ 1/((i:ℝ)+1) := by
    by_contra bad
    apply h
    refine ⟨(1/((i:ℝ)+1))/2,by positivity,?_⟩
    intro u cu hu hdist
    by_contra ne
    exact bad ⟨u,(maxer_iff hn hp (offset N)).mpr ⟨hu,bounded_global hn hp hu cu⟩,
      fun e => ne e.symm, by linarith⟩
  choose g hg he hd using near
  exact anti fm g hg he (squeeze_zero (fun _ => massL2_nonneg _) hd
    tendsto_one_div_add_atTop_nhds_zero_nat)
end TF45
end Prior45Isolated
