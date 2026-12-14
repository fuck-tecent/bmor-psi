import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf000.RieszSplitLp
import Conjectures.Tfc.Tf044.Prior45BaseScalar
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BasePeak (Apache-2.0).
section Prior45BasePeak
section PartPeakScalar
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open scoped Topology
namespace TF45Base

private lemma piece {x H a σ t : ℝ} (hx : 0 < x) (hle : x ≤ H)
    (hH : 1 ≤ H) (hs : 0 < σ) (hs' : σ ≤ 1) (ht : 1 < t) :
    a*x ≤ H^(1-σ) * (‖a‖^(t/(t-σ)) + x^t) := by
  have h : 0 < t-σ := by linarith
  have h1 : 1 < t/(t-σ) := (one_lt_div h).2 (by linarith)
  have h2 : 1 < t/σ := (one_lt_div hs).2 (by linarith)
  have ht0 : 0<t := by linarith
  have he : HolderConjugate (t/(t-σ)) (t/σ) := by
    apply holderConjugate_iff.mpr
    refine ⟨h1, ?_⟩
    rw [inv_div, inv_div, ← add_div, sub_add_cancel, div_self ht0.ne']
  have hy := young_inequality_of_nonneg (norm_nonneg a) (rpow_nonneg hx.le σ) he
  rw [← rpow_mul hx.le, mul_div_cancel₀ _ hs.ne'] at hy
  calc
    _ ≤ ‖a‖*x := mul_le_mul_of_nonneg_right (le_abs_self _) hx.le
    _ = x^(1-σ)*(‖a‖*x^σ) := by
      rw [mul_left_comm, ← rpow_add hx, sub_add_cancel, rpow_one]
    _ ≤ _ := mul_le_mul (rpow_le_rpow hx.le hle (by linarith))
      (hy.trans (add_le_add
        (div_le_self (rpow_nonneg (norm_nonneg _) _) h1.le)
        (div_le_self (rpow_nonneg hx.le _) h2.le)))
      (by positivity) (by positivity)

lemma peakScalar {N : ℕ} {α t σ : ℝ} (ht : 1 < t) (hs : 0 < σ) (hs' : σ ≤ 1)
    {x H : ℝ} (hx : 0 < x) (hle : x ≤ H) (hH : 1 ≤ H) (y : Space N) :
    rieszKernel N α (0-y)*x ≤ H^(1-σ) *
      ((‖rieszNearKernel N α y‖^(t/(t-σ)) + ‖rieszFarKernel N α y‖^(t/(t-1))) +
      (x^t + x^t)) := by
  have hy : rieszKernel N α (0-y) = rieszKernel N α y := by
    simp [rieszKernel, rieszKernelWithOrigin]
  rw [hy, rieszKernel_eq_near_add_far, add_mul, add_add_add_comm, mul_add]
  apply add_le_add (piece hx hle hH hs hs' ht)
  have hf := piece (a := rieszFarKernel N α y) hx hle hH one_pos le_rfl ht
  rw [sub_self, rpow_zero, one_mul] at hf
  exact hf.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow hH (by linarith)))
end TF45Base
end
end PartPeakScalar

section PartPeakFixed
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open scoped Topology
namespace TF45Base

theorem peakFixed {N : ℕ} {α t σ : ℝ} (hN : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (ht : 1 < t) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hnear : (N:ℝ)*σ < α*t) (hfar : α*t < N) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Profile N, (∀ x, 0 < ρ x) → (∀ x, ρ x ≤ ρ 0) →
      Integrable (fun x => ρ x ^ t) volume → (∫ x, ρ x ^ t) ≤ B →
      Integrable (fun y => rieszKernel N α (0-y) * ρ y) volume →
      1 ≤ ρ 0 → (∫ y, rieszKernel N α (0-y)*ρ y) ≤ (ρ 0)^(1-σ) * C := by
  have ht0 : 0<t := by linarith
  have h1 : 0 < t-σ := by linarith
  have h2 : 0 < t-1 := by linarith
  let p := t/(t-σ)
  let q := t/(t-1)
  have hp : 0 < p := div_pos ht0 h1
  have hq : 0 < q := div_pos ht0 h2
  have hn : ((N:ℝ)-α)*p < N := by
    unfold p
    rw [← mul_div_assoc,div_lt_iff₀ h1]
    linarith
  have hf : (N:ℝ) < ((N:ℝ)-α)*q := by
    unfold q
    rw [← mul_div_assoc,lt_div_iff₀ h2]
    linarith
  have hn' := (rieszNearKernel_memLp hN ha han hp hn).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have hf' := (rieszFarKernel_memLp hN ha han hq hf).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hn'
  rw [ENNReal.toReal_ofReal hq.le] at hf'
  let K := fun y : Space N => ‖rieszNearKernel N α y‖^p + ‖rieszFarKernel N α y‖^q
  have hk : Integrable K volume := hn'.add hf'
  refine ⟨max 1 ((∫ y, K y) + (B+B)), lt_max_of_lt_left one_pos, ?_⟩
  intro ρ hρ ho hi hb hj hh
  have hr : Integrable (fun y => ρ y ^ t + ρ y ^ t) volume := hi.add hi
  have hx := integral_mono hj ((hk.add hr).const_mul ((ρ 0)^(1-σ)))
    (fun y => peakScalar (α:=α) ht hs hs' (hρ y) (ho y) hh y)
  simp only [Pi.add_apply, integral_const_mul] at hx
  rw [integral_add hk hr, integral_add hi hi] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (add_le_add hb hb)).trans (le_max_right _ _))
    (rpow_nonneg (hρ 0).le _))

end TF45Base
end
end PartPeakFixed

section PartPohozCalc
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}

def pv (m n r : ℝ) := r^(m-1)+r^(n-1)
def pp (m n r : ℝ) := r^m/m+r^n/n

lemma pv_mono (hm : 1 < m) (hn : 1 < n) {x y : ℝ} (hx : 0<x) (h : x≤y) :
    pv m n x ≤ pv m n y :=
  by exact add_le_add (Real.rpow_le_rpow hx.le h (sub_nonneg.mpr hm.le))
           (Real.rpow_le_rpow hx.le h (sub_nonneg.mpr hn.le))

lemma pv_cont (hm : 1 < m) (hn : 1 < n) : Continuous (pv m n) :=
  (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hm.le))).add
    (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hn.le)))

lemma pp_step (hm : 1 < m) (hn : 1 < n) {t r b δ : ℝ} (ht : 0<t) (hr : t≤r)
    (hb : 0≤b) (hb' : b≤1) (hd : pv m n r-pv m n t ≤ δ) :
    |(r-t)*(pv m n r+b*pv m n t)-(1+b)*(pp m n r-pp m n t)| ≤ δ*(r-t) := by
  rcases hr.eq_or_lt with h|h
  · simp [h]
  have hdv (z : ℝ) : HasDerivAt (pp m n) (pv m n z) z := by
    have h1 := (Real.hasDerivAt_rpow_const (x:=z) (.inr hm.le)).div_const m
    have h2 := (Real.hasDerivAt_rpow_const (x:=z) (.inr hn.le)).div_const n
    rw [mul_div_cancel_left₀ _ (by linarith : m ≠ 0)] at h1
    rw [mul_div_cancel_left₀ _ (by linarith : n ≠ 0)] at h2
    exact h1.add h2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (pp m n) (pv m n) h
    (continuous_iff_continuousAt.mpr fun x => (hdv x).continuousAt).continuousOn (fun x _ => hdv x)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  have h1 := pv_mono hm hn ht hz.1.le
  have h2 := pv_mono hm hn (ht.trans hz.1) hz.2.le
  have hh : |pv m n r+b*pv m n t-(1+b)*pv m n z| ≤ δ := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [show (r-t)*(pv m n r+b*pv m n t)-(1+b)*(pv m n z*(r-t)) =
      (pv m n r+b*pv m n t-(1+b)*pv m n z)*(r-t) by ring,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hr)

lemma pohoz_finish {a d e h w : ℝ} (hs : ∀ δ : ℝ, 0<δ → ∀ᶠ u : ℝ in 𝓝[<] 1,
    |(1-u^(d+a))*e-(1+u^a)*((1-u^d)*h)| ≤ δ*w*(1-u^d)) :
    (d+a)*e = 2*d*h := by
  let F (u : ℝ) := (1-u^(d+a))*e-(1+u^a)*((1-u^d)*h)
  have der (x : ℝ) : HasDerivAt (fun u : ℝ => u^x) x 1 := by
    simpa using Real.hasDerivAt_rpow_const (x:=1) (p:=x) (.inl one_ne_zero)
  have hF : HasDerivAt F (-(d+a)*e+2*d*h) 1 := by
    have hh := (((der (d+a)).const_sub 1).mul_const e).sub
      (((der a).const_add 1).mul (((der d).const_sub 1).mul_const h))
    convert hh using 1
    simp only [Real.one_rpow]
    ring
  have hG := (der d).const_sub 1
  have hle (δ : ℝ) (hd : 0<δ) : |-(d+a)*e+2*d*h| ≤ δ*w*d := by
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hF).1.abs
    have hu := ((hasDerivAt_iff_tendsto_slope_left_right.mp hG).1.neg).const_mul (δ*w)
    simp only [neg_neg] at hu
    apply le_of_tendsto_of_tendsto ht hu
    filter_upwards [hs δ hd,self_mem_nhdsWithin] with u hδ hu
    have hul : u < 1 := hu
    rw [slope_def_field,slope_def_field,abs_div,abs_of_neg (sub_neg.mpr hul)]
    simp only [F,Real.one_rpow,sub_self,zero_mul,mul_zero,sub_zero]
    rw [← div_neg,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hδ (neg_nonneg.mpr (sub_nonpos.mpr hul.le))
  have hl := ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds
    (a:=(0:ℝ)) (s:=Ioi 0))).mul_const w |>.mul_const d) (show ∀ᶠ δ : ℝ in 𝓝[>] 0, |-(d+a)*e+2*d*h| ≤ δ*w*d from
      by filter_upwards [self_mem_nhdsWithin] with c hc using hle c hc)
  rw [zero_mul,zero_mul,abs_nonpos_iff] at hl
  linarith

lemma pohozSmall (r : Profile N) (hc : Continuous r) (hp : ∀x,0<r x)
    (hr : ∀x y, ‖x‖ ≤ ‖y‖ → r y ≤ r x) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ u : ℝ in 𝓝[<] 1, ∀ x, r x-r (u⁻¹ • x) ≤ δ := by
  have hbb : BddBelow (range r) := ⟨0,by rintro _ ⟨x,rfl⟩; exact (hp x).le⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (range_nonempty r)
    (lt_add_of_pos_right (sInf (range r)) hd)
  obtain ⟨d,hd',hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Space N) (‖y‖+1)).uniformContinuousOn_of_continuous
      (hc).continuousOn) _ hd
  have he : Tendsto (fun u : ℝ => ‖u⁻¹-1‖*‖y‖) (𝓝[<] 1) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).inv₀
      (one_ne_zero : (1:ℝ) ≠ 0)).sub_const 1).norm.mul_const ‖y‖
  filter_upwards [he.eventually (gt_mem_nhds (lt_min hd' zero_lt_one))] with u hul x
  by_cases h : ‖x‖ ≤ ‖y‖
  · have hx : dist (u⁻¹ • x) x < min d 1 := by
      rw [dist_eq_norm,show u⁻¹ • x-x=(u⁻¹-1) • x by rw [sub_smul,one_smul],norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (norm_nonneg _)) hul
    have h₁ : x ∈ Metric.closedBall (0:Space N) (‖y‖+1) := by
      rw [Metric.mem_closedBall,dist_zero_right];linarith
    have h₂ : u⁻¹ • x ∈ Metric.closedBall (0:Space N) (‖y‖+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have htr := dist_triangle (u⁻¹ • x) x 0; rw [dist_zero_right,dist_zero_right] at htr; linarith [(lt_min_iff.mp hx).2]
    have hh := hu _ h₁ _ h₂ (by rw [dist_comm]; exact (lt_min_iff.mp hx).1)
    rw [Real.dist_eq] at hh
    exact (le_abs_self _).trans hh.le
  have hi := csInf_le hbb (mem_range_self (f:=r) (u⁻¹ • x))
  change r x-r _ ≤ δ
  have hxy : r x ≤ r y := hr _ _ (le_of_not_ge h)
  linarith

end
end TF45Base
end PartPohozCalc

section PartPeakCut
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open scoped Topology
namespace TF45Base

theorem peakCut {N : ℕ} {t u ε : ℝ} (htu : t < u) (ht : 1<t) (he : 0<ε) (R : ℝ) :
    ∃ C : ℝ, ∀ (m n : ℝ) (ρ : Profile N), 1 < m → m ≤ t → u ≤ n →
      (∀ x, 0<ρ x) → (∀ x, R ≤ ‖x‖ → ρ x ≤ 1/2) →
      Integrable (fun x => ρ x ^ n) volume →
      (∫ x, if 1 ≤ ρ x then pp m n (ρ x) else 0) ≤ (1/u+ε)*(∫ x,ρ x ^ n) + C := by
  have hu : 0<u := by linarith
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr htu)).eventually (eventually_ge_atTop (1/ε)))).exists
  let f := (Metric.ball (0 : Space N) R).indicator (fun _ => T^t)
  have hf : Integrable f volume := (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball
  have hf0 : ∀ x, 0 ≤ f x := fun _ => indicator_nonneg (fun _ _ => rpow_nonneg (by linarith) _) _
  refine ⟨∫ x, f x, ?_⟩
  intro m n ρ hm hmt hun hp hr hi
  rw [← integral_const_mul, ← integral_add (hi.const_mul _) hf]
  by_cases h : Integrable (fun x => if 1 ≤ ρ x then pp m n (ρ x) else 0) volume
  · apply integral_mono h ((hi.const_mul _).add hf)
    intro x
    simp only [Pi.add_apply]
    have hx := hp x
    by_cases hx1 : 1 ≤ ρ x
    · rw [ite_eq_left hx1]
      have hx2 : ρ x ^ n / n ≤ (1/u)*ρ x^n := by
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) hu hun
      have hx3 : ρ x^m / m ≤ ε*ρ x^n + f x := by
        refine (div_le_self (by positivity) hm.le).trans ?_
        rcases le_total T (ρ x) with htx|hxt
        · have hpow : 1/ε ≤ ρ x^(n-m) := hT'.trans
            ((rpow_le_rpow (by linarith) htx (by linarith : 0 ≤ u-t)).trans
              (rpow_le_rpow_of_exponent_le hx1 (by linarith)))
          have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hpow)
            (rpow_nonneg hx.le m)
          rw [one_mul, mul_right_comm, ← rpow_add hx, sub_add_cancel, mul_comm] at hh
          exact hh.trans (le_add_of_nonneg_right (hf0 x))
        · have hin : x ∈ Metric.ball (0:Space N) R := by
            rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_not_ge fun h' => by linarith [hr x h']
          have hf' : f x = T^t := indicator_of_mem hin _
          rw [hf']
          exact (rpow_le_rpow_of_exponent_le hx1 hmt).trans
            ((rpow_le_rpow hx.le hxt (by linarith : 0 ≤ t)).trans (le_add_of_nonneg_left (by positivity)))
      unfold pp
      linarith
    · rw [ite_eq_right hx1]
      exact add_nonneg (by positivity) (hf0 x)
  · rw [integral_undef h]
    exact integral_nonneg (fun x => add_nonneg (mul_nonneg (by positivity)
      (rpow_nonneg (hp x).le _)) (hf0 x))
end TF45Base
end
end PartPeakCut

section PartPeakMoment
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open scoped Topology
namespace TF45Base

theorem peakMoment {N : ℕ} {α t u : ℝ} (ha : 0 < α) (han : α < N)
    (ht : 1<t) (htu : t < u) (hu : 2*(N:ℝ)/(N+α) < u)
    {m n : ℕ → ℝ} (h : ∀ i, 1 < m i ∧ m i<n i ∧ n i≤2)
    (hmn : ∀ᶠ i in atTop, m i ≤ t ∧ u ≤ n i)
    (ρ : ℕ → Profile N) (hp : ∀ i x, 0 < ρ i x)
    (hn : ∀ i, Integrable (fun x => ρ i x^n i) volume)
    (hb : ∀ η : ℝ, 0<η → ∃ R : ℝ, 1≤R ∧ ∀ᶠ i in atTop, ∀ x, R≤‖x‖ → ρ i x≤η)
    (hc : ∃ c : ℝ, 0<c ∧ ∀ᶠ i in atTop, c*(∫ x, ρ i x^m i) ≤ (∫ x, ρ i x^n i))
    (hcut : ∀ η : ℝ, 0<η → ∃ C : ℝ, ∀ᶠ i in atTop,
      ((N:ℝ)+α)*((∫ x, ρ i x^n i)-η*(∫ x, ρ i x^m i)-C) ≤
      2*(N:ℝ)*(∫ x, if 1 ≤ ρ i x then pp (m i) (n i) (ρ i x) else 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, (∫ x, ρ i x^m i) ≤ B ∧ (∫ x, ρ i x^n i) ≤ B := by
  obtain ⟨c,hc,hc'⟩ := hc
  have hN : 0 < (N:ℝ) := ha.trans han
  have hu' : 0 < u := by linarith
  let D := (N:ℝ)+α
  have hd : 0 < D := by unfold D; positivity
  have hh : 2*(N:ℝ)*(1/u) < D := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hu', mul_comm D]
    exact (div_lt_iff₀ hd).mp hu
  have htend : Tendsto (fun e : ℝ => 2*(N:ℝ)*(1/u+e)+D*e) (𝓝[>] 0)
      (𝓝 (2*(N:ℝ)*(1/u))) := by
    have hh' : Continuous (fun e : ℝ => 2*(N:ℝ)*(1/u+e)+D*e) := by fun_prop
    simpa using (hh'.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  obtain ⟨ε,hε,hgap⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (htend.eventually (gt_mem_nhds hh))).exists
  change 0 < ε at hε
  let E := D-(2*(N:ℝ)*(1/u+ε)+D*ε)
  have he : 0 < E := sub_pos.mpr hgap
  obtain ⟨R,_,hr⟩ := hb (1/2) (by norm_num)
  obtain ⟨C,hC⟩ := peakCut (N:=N) htu ht hε R
  obtain ⟨A,hA⟩ := hcut (ε*c) (mul_pos hε hc)
  let B := (D*A+2*(N:ℝ)*C)/E
  refine ⟨max 1 (max (B/c) B),lt_max_of_lt_left one_pos,?_⟩
  filter_upwards [hc',hmn,hr,hA] with i hi hmi hri hai
  have hx := hC (m i) (n i) (ρ i) (h i).1 hmi.1 hmi.2 (hp i) hri (hn i)
  have hy := hai.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hz := mul_le_mul_of_nonneg_left hi (mul_pos hd hε).le
  have hb' : (∫ x, ρ i x^n i) ≤ B := by
    apply (le_div_iff₀ he).mpr
    unfold E
    change D * _ ≤ _ at hy
    linarith only [hy,hz]
  exact ⟨((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hi.trans hb'))).trans
    ((le_max_left _ _).trans (le_max_right _ _)),
    hb'.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
end TF45Base
end
end PartPeakMoment

section PartPeak
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open scoped Topology
namespace TF45Base

theorem peakBound {N : ℕ} {α m₀ n₀ : ℝ} {m n : ℕ → ℝ}
    (hN : 1 ≤ N) (ha : 0 < α) (han : α < N) (hm0 : m₀ < 2*(N:ℝ)/(N+α))
    (hn0 : 2*(N:ℝ)/(N+α) < n₀) (tm : Tendsto m atTop (𝓝 m₀)) (tn : Tendsto n atTop (𝓝 n₀))
    (h : ∀ i, 1 < m i ∧ m i<n i ∧ n i≤2) (ρ : ℕ → Profile N)
    (hp : ∀ i x, 0 < ρ i x) (ho : ∀ i x, ρ i x ≤ ρ i 0)
    (hm : ∀ i, Integrable (fun x => ρ i x^m i) volume)
    (hn : ∀ i, Integrable (fun x => ρ i x^n i) volume)
    (hi : ∀ i x, Integrable (fun y => rieszKernel N α (x-y)*ρ i y) volume)
    (he : ∀ i x, (∫ y, rieszKernel N α (x-y)*ρ i y) = ρ i x^(m i-1)+ρ i x^(n i-1))
    (hb : ∀ η : ℝ, 0<η → ∃ R : ℝ, 1≤R ∧ ∀ᶠ i in atTop, ∀ x, R≤‖x‖ → ρ i x≤η)
    (hc : ∃ c : ℝ, 0<c ∧ ∀ᶠ i in atTop, c*(∫ x, ρ i x^m i) ≤ (∫ x, ρ i x^n i))
    (hcut : ∀ η : ℝ, 0<η → ∃ C : ℝ, ∀ᶠ i in atTop,
      ((N:ℝ)+α)*((∫ x, ρ i x^n i)-η*(∫ x, ρ i x^m i)-C) ≤
      2*(N:ℝ)*(∫ x, if 1 ≤ ρ i x then pp (m i) (n i) (ρ i x) else 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      (∫ x, ρ i x^m i) ≤ B ∧ (∫ x, ρ i x^n i) ≤ B ∧ ρ i 0 ≤ B := by
  have hN' := ha.trans han
  let t := 2*(N:ℝ)/(N+α)
  have hd : 0 < (N:ℝ)+α := by positivity
  have ht : 1<t := (one_lt_div hd).mpr (by linarith)
  have ht' : t<2 := (div_lt_iff₀ hd).mpr (by linarith)
  have ht0 : t*(N+α) = 2*(N:ℝ) := div_mul_cancel₀ _ hd.ne'
  obtain ⟨u,htu,hun⟩ := exists_between hn0
  have hmn : ∀ᶠ i in atTop, m i ≤ t ∧ u ≤ n i := by
    filter_upwards [tm.eventually (gt_mem_nhds hm0),tn.eventually (lt_mem_nhds hun)]
      with i h1 h2 using ⟨h1.le,h2.le⟩
  obtain ⟨B,hB,hb'⟩ := peakMoment ha han ht htu htu h hmn ρ hp hn hb hc hcut
  obtain ⟨σ,hσ,hσ'⟩ := exists_between (show max 0 (2-u) < 2-t by
    apply max_lt <;> linarith)
  have hs : 0<σ := (le_max_left _ _).trans_lt hσ
  have hgap : 0 < u-1-(1-σ) := by linarith [(le_max_right _ _).trans_lt hσ]
  obtain ⟨C,hC,hc'⟩ := peakFixed (t:=t) hN ha han ht hs (by linarith)
    (by nlinarith) (by nlinarith) (B+B)
  refine ⟨max B (max 1 (C^((u-1-(1-σ))⁻¹))), lt_max_of_lt_left hB, ?_⟩
  filter_upwards [hmn,hb'] with i hmi hbi
  refine ⟨hbi.1.trans (le_max_left _ _),hbi.2.trans (le_max_left _ _),
    le_trans ?_ (le_max_right _ _)⟩
  rcases le_total (ρ i 0) 1 with h0|h0
  · exact h0.trans (le_max_left _ _)
  have hρ := hp i 0
  have htρ : ∀ x, ρ i x ^ t ≤ ρ i x ^ m i + ρ i x ^ n i := by
    intro x
    have hx := hp i x
    rcases le_total (ρ i x) 1 with hy|hy
    · exact (rpow_le_rpow_of_exponent_ge hx hy hmi.1).trans (le_add_of_nonneg_right (by positivity))
    · exact (rpow_le_rpow_of_exponent_le hy (htu.le.trans hmi.2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hme : AEStronglyMeasurable (fun x => ρ i x ^ t) volume := by
    have heq : (fun x => ρ i x ^ t) = fun x => (ρ i x ^ m i) ^ (t / m i) := by
      funext x
      rw [← rpow_mul (hp i x).le, mul_div_cancel₀ _ (by linarith [(h i).1] : m i ≠ 0)]
    rw [heq]
    exact ((hm i).aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  have htint : Integrable (fun x => ρ i x ^ t) volume := by
    apply ((hm i).add (hn i)).mono' hme
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (hp i x).le _)]
    exact htρ x
  have htB : (∫ x,ρ i x ^ t) ≤ B+B := by
    have hy := integral_mono htint ((hm i).add (hn i)) htρ
    simp only [Pi.add_apply] at hy
    rw [integral_add (hm i) (hn i)] at hy
    exact hy.trans (add_le_add hbi.1 hbi.2)
  have hy := hc' (ρ i) (hp i) (ho i) htint htB (hi i 0) h0
  rw [he] at hy
  have hw : ρ i 0^(u-1-(1-σ)) ≤ C := by
    rw [rpow_sub hρ, div_le_iff₀ (by positivity), mul_comm C]
    exact (rpow_le_rpow_of_exponent_le h0 (by linarith [hmi.2] : u-1 ≤ n i-1)).trans
      ((le_add_of_nonneg_left (by positivity)).trans hy)
  have hz := rpow_le_rpow (by positivity) hw (inv_pos.mpr hgap).le
  rw [rpow_rpow_inv hρ.le hgap.ne'] at hz
  exact hz.trans (le_max_right _ _)
end TF45Base
end
end PartPeak

section PartPohozDiff
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}


lemma pScale {u : ℝ} (hu : 0<u) (f : Profile N) :
    (∫ x, f (u⁻¹ • x)) = u^(N:ℝ)*(∫ x, f x) := by
  simpa [smul_eq_mul,Real.rpow_natCast] using Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure (Space N)) f hu.le

lemma pScaleSub {u : ℝ} (hu : 0<u) {f : Profile N} (hi : Integrable f volume) :
    (∫ x, f x-f (u⁻¹ • x)) = (1-u^(N:ℝ))*(∫ x, f x) := by
  rw [integral_sub hi (hi.comp_smul (inv_ne_zero hu.ne')),pScale hu]
  ring

lemma pDiff {u : ℝ} (hu : 0<u) (r V : Profile N)
    (hr : Integrable (fun x => r x * V x) volume)
    (h₁ : Integrable (fun x => r (u⁻¹ • x)*V x) volume)
    (h₂ : Integrable (fun x => r x*V (u⁻¹ • x)) volume)
    (he : (∫ x, r (u⁻¹ • x)*V x) = u^α*(∫ x, r x*V (u⁻¹ • x))) :
    Integrable (fun x => (r x-r (u⁻¹ • x))*(V x + u^α*V (u⁻¹ • x))) volume ∧
    (∫ x, (r x-r (u⁻¹ • x))*(V x + u^α*V (u⁻¹ • x))) =
      (1-u^((N:ℝ)+α))*(∫ x, r x*V x) := by
  have ht := hr.comp_smul (inv_ne_zero hu.ne')
  have h1 : Integrable (fun x => r x*V x-r (u⁻¹ • x)*V x) volume := hr.sub h₁
  have h2 : Integrable (fun x => r x*V (u⁻¹ • x)-r (u⁻¹ • x)*V (u⁻¹ • x)) volume := h₂.sub ht
  have e x : (r x-r (u⁻¹ • x))*(V x + u^α*V (u⁻¹ • x)) =
      r x*V x-r (u⁻¹ • x)*V x+u^α*(r x*V (u⁻¹ • x)-r (u⁻¹ • x)*V (u⁻¹ • x)) := by ring
  simp_rw [e]
  refine ⟨h1.add (h2.const_mul _),?_⟩
  rw [integral_add h1 (h2.const_mul _),integral_sub hr h₁,integral_const_mul,
    integral_sub h₂ ht,pScale hu (fun x => r x*V x),he,Real.rpow_add hu]
  ring

lemma pInt (hm : 1 < m) (hp : ∀ x, 0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable ρ volume) :
    Integrable (fun x => (ρ x)^m) volume := by
  have e x : (ρ x)^m = ρ x*(ρ x)^(m-1) := by
    rw [Real.rpow_sub_one (hp x).ne',mul_div_cancel₀ _ (hp x).ne']
  simp_rw [e]
  apply hi.mul_bdd (c:=(ρ 0)^(m-1)) (hc.rpow_const (fun x => .inl (hp x).ne')).aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp x).le _)]
  exact Real.rpow_le_rpow (hp x).le (hr 0 x (by simp)) (sub_nonneg.mpr hm.le)

end
end TF45Base
end PartPohozDiff

section PartPohozPair
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}


lemma pohozInt {g : Profile N} (hm : 1 < m) (hn : 1 < n) (hp : ∀ x, 0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable g volume) (u : ℝ) :
    Integrable (fun x => g x * pv m n (ρ (u⁻¹ • x))) volume := by
  apply hi.mul_bdd (c:=pv m n (ρ 0)) ((pv_cont hm hn).comp
      (hc.comp (continuous_const_smul u⁻¹))).aestronglyMeasurable
  refine .of_forall fun x => ?_
  have hp' := hp (u⁻¹ • x)
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (show 0≤pv m n (ρ (u⁻¹ • x)) by unfold pv; positivity)]
  exact pv_mono hm hn hp' (hr 0 _ (by simp))

set_option maxHeartbeats 700000 in
lemma pohozPair (ha : 0<α) (han : α<(N:ℝ))
    (hm : 1 < m) (hn : 1 < n) (hp : ∀ x, 0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable ρ volume)
    (he : ∀ x, (∫ y, rieszKernel N α (x-y)*ρ y) = (ρ x)^(m-1)+(ρ x)^(n-1))
    {u : ℝ} (hu : 0<u) :
    (∫ x, ρ (u⁻¹ • x)*pv m n (ρ x)) = u^α * (∫ x, ρ x*pv m n (ρ (u⁻¹ • x))) := by
  let v x := ρ (u⁻¹ • x)
  let k := rieszKernel N α
  have hk (x) : 0 ≤ k x := rieszKernel_nonneg ha han _
  have hrow (x) : (∫ y, k (x-y)*v y) = u^α * pv m n (v x) := by
    have h := potential_dilate (⟨N,α,1,2⟩ : Parameters) ρ hu x
    change (∫ y, k (x-y)*|v y|^(1:ℝ)) = u^α * (∫ y,k (u⁻¹ • x-y)*|ρ y|^(1:ℝ)) at h
    simpa only [v,k,Real.rpow_one,abs_of_pos (hp _), he,pv] using h
  let F (x y : Space N) := k (x-y)*v y*ρ x
  have hmF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).mul
      ((hc.comp (continuous_const_smul u⁻¹)).measurable.comp measurable_snd)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable.comp_fst
  have hiF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hmF).mpr ⟨.of_forall fun x => ?_,?_⟩
    · suffices hx : Integrable (fun y => k (x-y)*v y) volume from hx.mul_const (ρ x)
      by_contra hh
      have hz := (integral_undef hh).symm.trans (hrow x)
      have h1 := hp (u⁻¹ • x)
      exact (ne_of_gt (show 0<u^α * pv m n (v x) by unfold pv v; positivity)) hz.symm
    refine ((pohozInt hm hn hp hc hr hi u).const_mul (u^α)).congr ?_
    filter_upwards with x
    have hpos y : 0 ≤ F x y := mul_nonneg (mul_nonneg (hk (x-y)) (hp (u⁻¹ • y)).le) (hp x).le
    simp only [Function.uncurry,Real.norm_of_nonneg (hpos _)]
    unfold F
    rw [integral_mul_const,hrow]
    unfold v
    ring
  symm
  calc
    _ = ∫ x, ∫ y, F x y := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold F
      rw [integral_mul_const,hrow]
      unfold v
      ring
    _ = ∫ y, ∫ x, F x y := integral_integral_swap (f:=F) hiF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hxy x : F x y = v y * (k (y-x)*ρ x) := by
        unfold F k
        simp only [rieszKernel_eq_norm_rpow han,norm_sub_rev x y]
        ring
      simp_rw [hxy]
      unfold k v pv
      rw [integral_const_mul,he]

end
end TF45Base
end PartPohozPair

section PartPohoz
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}


set_option maxHeartbeats 650000 in
theorem pohoz (ha : 0<α) (han : α<(N:ℝ))
    (hm : 1 < m) (hn : 1 < n) (hp : ∀ x, 0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable ρ volume)
    (he : ∀ x, (∫ y, rieszKernel N α (x-y)*ρ y) = (ρ x)^(m-1)+(ρ x)^(n-1)) :
    ((N:ℝ)+α)*((∫ x,(ρ x)^m)+(∫ x,(ρ x)^n))/2 =
      (N:ℝ)*((∫ x,(ρ x)^m)/m+(∫ x,(ρ x)^n)/n) := by
  let V x := pv m n (ρ x)
  let P x := pp m n (ρ x)
  have ht := pInt hm hp hc hr hi
  have hk := pInt hn hp hc hr hi
  have hP : Integrable P volume := (ht.div_const m).add (hk.div_const n)
  have hP' : (∫ x,P x) = (∫ x,(ρ x)^m)/m+(∫ x,(ρ x)^n)/n := by
    unfold P pp
    rw [integral_add (ht.div_const _) (hk.div_const _),integral_div,integral_div]
  have hV : (∫ x, ρ x*V x) = (∫ x,(ρ x)^m)+(∫ x,(ρ x)^n) := by
    rw [← integral_add ht hk]
    apply integral_congr_ae
    filter_upwards with x
    unfold V pv
    rw [mul_add,Real.rpow_sub_one (hp x).ne',Real.rpow_sub_one (hp x).ne',
      mul_div_cancel₀ _ (hp x).ne',mul_div_cancel₀ _ (hp x).ne']
  rw [←hV,←hP',div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm _ (2:ℝ),← mul_assoc]
  apply pohoz_finish (w:=∫ x,ρ x)
  intro δ hd
  have hpos x : 0<V x := by
    have h := hp x
    unfold V pv
    positivity
  have hmono (x y : Space N) (h : ‖x‖ ≤ ‖y‖) : V y ≤ V x :=
    pv_mono hm hn (hp y) (hr x y h)
  filter_upwards [pohozSmall V ((pv_cont hm hn).comp hc) hpos hmono hd,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with u hδ hu hu'
  have hu0 : 0<u := hu
  have hu1 : u<1 := hu'
  have htu := hi.comp_smul (inv_ne_zero hu0.ne')
  have hj : ∀ g : Profile N, Integrable g volume → Integrable (fun x => g x*V x) volume :=
    fun g hg => by simpa [V] using pohozInt hm hn hp hc hr hg 1
  obtain ⟨hI,hE⟩ := pDiff hu0 ρ V (hj ρ hi) (hj _ htu)
    (pohozInt hm hn hp hc hr hi u) (pohozPair ha han hm hn hp hc hr hi he hu0)
  have hP2 : Integrable (fun x => P x-P (u⁻¹ • x)) volume :=
    hP.sub (hP.comp_smul (inv_ne_zero hu0.ne'))
  have hI2 : Integrable (fun x => ρ x-ρ (u⁻¹ • x)) volume := hi.sub htu
  rw [← hE,← pScaleSub hu0 hP,mul_right_comm δ, mul_assoc δ, ←pScaleSub hu0 hi]
  rw [←integral_const_mul,←integral_sub hI (hP2.const_mul _),←integral_const_mul δ]
  rw [←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hI2.const_mul _) (.of_forall fun x => ?_)
  have hx : ρ (u⁻¹ • x) ≤ ρ x := by
    apply hr
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hu0).le]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hu0).mpr hu1.le)
  exact (show ‖(ρ x-ρ (u⁻¹ • x))*(V x+u^α*V (u⁻¹ • x))-
      (1+u^α)*(P x-P (u⁻¹ • x))‖ ≤ δ*(ρ x-ρ (u⁻¹ • x)) by
      rw [Real.norm_eq_abs]
      exact pp_step hm hn (hp _) hx (Real.rpow_nonneg hu0.le _)
        (Real.rpow_lt_one hu0.le hu1 ha).le (hδ x))

end
end TF45Base
end PartPohoz

section PartPohozUpper
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}


set_option maxHeartbeats 700000 in
lemma pUpperPair (ha : 0<α) (han : α<(N:ℝ))
    (hp : ∀ x, 0<ρ x)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x)
    (he : ∀ x, (∫ y, rieszKernel N α (x-y)*ρ y) = (ρ x)^(m-1)+(ρ x)^(n-1))
    (w V : Profile N) (hw : Continuous w) (hwi : Integrable w volume)
    (hw0 : ∀ x,0≤w x) (hw1 : ∀ x,w x≤ρ x)
    (hV : ∀ x,(∫ y,rieszKernel N α (x-y)*w y) = V x)
    {u : ℝ} (hu : 0<u) (hu1 : u≤1)
    (hi2 : Integrable (fun x => w x*V (u⁻¹ • x)) volume) :
    (∫ x, w (u⁻¹ • x)*V x) = u^α * (∫ x, w x*V (u⁻¹ • x)) := by
  let v x := w (u⁻¹ • x)
  let k := rieszKernel N α
  have hk (x) : 0 ≤ k x := rieszKernel_nonneg ha han _
  have hrow (x) : (∫ y, k (x-y)*v y) = u^α * V (u⁻¹ • x) := by
    have h := potential_dilate (⟨N,α,1,2⟩ : Parameters) w hu x
    change (∫ y, k (x-y)*|v y|^(1:ℝ)) = u^α * (∫ y,k (u⁻¹ • x-y)*|w y|^(1:ℝ)) at h
    simpa only [v,k,Real.rpow_one,abs_of_nonneg (hw0 _), hV] using h
  let F (x y : Space N) := k (x-y)*v y*w x
  have hmF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).mul
      ((hw.comp (continuous_const_smul u⁻¹)).measurable.comp measurable_snd)).aestronglyMeasurable.mul
      hwi.aestronglyMeasurable.comp_fst
  have hiF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hmF).mpr ⟨.of_forall fun x => ?_,?_⟩
    · suffices hx : Integrable (fun y => k (x-y)*v y) volume from hx.mul_const (w x)
      have hfr : Integrable (fun y => k (x-y)*ρ y) volume := by
        by_contra hf
        have h0 := (integral_undef hf).symm.trans (he x)
        have hx := hp x
        exact (ne_of_gt (by positivity : 0<(ρ x)^(m-1)+(ρ x)^(n-1))) h0.symm
      refine hfr.mono' (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).mul
        (hw.comp (continuous_const_smul u⁻¹)).measurable).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hk _) (hw0 _))]
      apply mul_le_mul_of_nonneg_left _ (hk _)
      exact (hw1 _).trans (hr y _ (by
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hu).le]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hu).mpr hu1)))
    refine ((hi2).const_mul (u^α)).congr ?_
    filter_upwards with x
    have hpos y : 0 ≤ F x y := mul_nonneg (mul_nonneg (hk (x-y)) (hw0 (u⁻¹ • y))) (hw0 x)
    simp only [Function.uncurry,Real.norm_of_nonneg (hpos _)]
    unfold F
    rw [integral_mul_const,hrow]
    ring
  symm
  calc
    _ = ∫ x, ∫ y, F x y := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold F
      rw [integral_mul_const,hrow]
      ring
    _ = ∫ y, ∫ x, F x y := integral_integral_swap (f:=F) hiF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hxy x : F x y = v y * (k (y-x)*w x) := by
        unfold F k
        simp only [rieszKernel_eq_norm_rpow han,norm_sub_rev x y]
        ring
      simp_rw [hxy]
      unfold k v
      rw [integral_const_mul,hV]

end
end TF45Base
end PartPohozUpper

section PartPohozLocal
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}

lemma pohoz_left {a d e h w : ℝ} (hs : ∀ δ : ℝ, 0<δ → ∀ᶠ u : ℝ in 𝓝[<] 1,
    (1-u^(d+a))*e-(1+u^a)*((1-u^d)*h) ≤ δ*w*(1-u^d)) :
    (d+a)*e ≤ 2*d*h := by
  let F (u : ℝ) := (1-u^(d+a))*e-(1+u^a)*((1-u^d)*h)
  have der (x : ℝ) : HasDerivAt (fun u : ℝ => u^x) x 1 := by
    simpa using Real.hasDerivAt_rpow_const (x:=1) (p:=x) (.inl one_ne_zero)
  have hF : HasDerivAt F (-(d+a)*e+2*d*h) 1 := by
    have hh := (((der (d+a)).const_sub 1).mul_const e).sub
      (((der a).const_add 1).mul (((der d).const_sub 1).mul_const h))
    convert hh using 1
    simp only [Real.one_rpow]
    ring
  have hG := (der d).const_sub 1
  have hle (δ : ℝ) (hd : 0<δ) : -(-(d+a)*e+2*d*h) ≤ δ*w*d := by
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hF).1.neg
    have hu := ((hasDerivAt_iff_tendsto_slope_left_right.mp hG).1.neg).const_mul (δ*w)
    simp only [neg_neg] at hu
    apply le_of_tendsto_of_tendsto ht hu
    filter_upwards [hs δ hd,self_mem_nhdsWithin] with u hδ hu
    have hul : u < 1 := hu
    rw [slope_def_field,slope_def_field,← div_neg,← div_neg]
    simp only [F,Real.one_rpow,sub_self,zero_mul,mul_zero,sub_zero]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hδ (neg_nonneg.mpr (sub_nonpos.mpr hul.le))
  have hl := ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds
    (a:=(0:ℝ)) (s:=Ioi 0))).mul_const w |>.mul_const d) (show ∀ᶠ δ : ℝ in 𝓝[>] 0, -(-(d+a)*e+2*d*h) ≤ δ*w*d from
      by filter_upwards [self_mem_nhdsWithin] with c hc using hle c hc)
  rw [zero_mul,zero_mul] at hl
  linarith

lemma ppTail {m : ℝ} (hm : 1 < m) (hp : ∀x,0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable ρ volume) :
    Integrable (fun x => (max (ρ x) 1)^m/m - (1:ℝ)^m/m) volume := by
  have hm0 : 0 < m := by linarith
  refine ((pInt hm hp hc hr hi).div_const m).mono'
    ((((hc.max continuous_const).rpow_const (fun _ => .inr hm0.le)).div_const m).sub
      continuous_const).aestronglyMeasurable (.of_forall fun x => ?_)
  rcases le_total (ρ x) 1 with h|h
  · rw [max_eq_right h,sub_self,norm_zero]
    have hx := hp x
    positivity
  rw [max_eq_left h,Real.norm_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow zero_le_one h hm0.le) hm0.le))]
  exact sub_le_self _ (by positivity)

lemma pBound (ha : 0<α) (han : α<(N:ℝ))
    (hp : ∀ x, 0<ρ x)
    (he : ∀ x, (∫ y, rieszKernel N α (x-y)*ρ y) = (ρ x)^(m-1)+(ρ x)^(n-1))
    {w : Profile N} (hw : Continuous w) (hw0 : ∀ x,0≤w x) (hw1 : ∀ x,w x≤ρ x) :
    let V x := ∫ y,rieszKernel N α (x-y)*w y
    Measurable V ∧ ∀ x,0≤V x ∧ V x ≤ pv m n (ρ x) := by
  have hk := rieszKernel_nonneg ha han
  constructor
  · have hF : Measurable (fun z : Space N × Space N => rieszKernel N α (z.1-z.2)*w z.2) :=
      ((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).mul
        (hw.measurable.comp measurable_snd)
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  intro x
  have hfr : Integrable (fun y => rieszKernel N α (x-y)*ρ y) volume := by
    by_contra hf
    have h0 := (integral_undef hf).symm.trans (he x)
    have hx := hp x
    exact (ne_of_gt (by positivity : 0<(ρ x)^(m-1)+(ρ x)^(n-1))) h0.symm
  have hn0 y := mul_nonneg (hk (x-y)) (hw0 y)
  have hle y := mul_le_mul_of_nonneg_left (hw1 y) (hk (x-y))
  refine ⟨integral_nonneg hn0,?_⟩
  unfold pv
  rw [←he x]
  apply integral_mono _ hfr hle
  exact hfr.mono' (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).mul
    hw.measurable).aestronglyMeasurable (.of_forall fun y => by rw [Real.norm_of_nonneg (hn0 y)];exact hle y)
set_option maxHeartbeats 850000 in
theorem localPohoz (ha : 0<α) (han : α<(N:ℝ))
    (hm : 1 < m) (hn : 1 < n) (hp : ∀ x, 0<ρ x) (hc : Continuous ρ)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) (hi : Integrable ρ volume)
    (he : ∀ x, (∫ y, rieszKernel N α (x-y)*ρ y) = (ρ x)^(m-1)+(ρ x)^(n-1)) :
    let w := fun x => max (ρ x-1) 0
    let V := fun x => ∫ y,rieszKernel N α (x-y)*w y
    Integrable (fun x => w x * V x) volume ∧
    Integrable (fun x => pp m n (max (ρ x) 1) - pp m n 1) volume ∧
    ((N:ℝ)+α)*(∫ x,w x * V x) ≤ 2*N*(∫ x,pp m n (max (ρ x) 1) - pp m n 1) := by
  intro w V
  let r x := max (ρ x) 1
  let P x := pp m n (r x)-pp m n 1
  have hw0 x : 0≤w x := le_max_right _ _
  have hw1 x : w x≤ρ x := max_le (sub_le_self _ zero_le_one) (hp x).le
  have hw : Continuous w := (hc.sub continuous_const).max continuous_const
  have hwi : Integrable w volume :=
    hi.mono' hw.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  obtain ⟨hVm,hV⟩ := pBound ha han hp he hw hw0 hw1
  have hV' x : V x ≤ pv m n (r x) :=
    (hV x).2.trans (pv_mono hm hn (hp x) (le_max_left _ _))
  have hVP (g : Profile N) (hg : Integrable g volume) (u : ℝ) :
      Integrable (fun x => g x*V (u⁻¹ • x)) volume := by
    apply hg.mul_bdd (c:=pv m n (ρ 0))
      (hVm.comp (continuous_const_smul u⁻¹).measurable).aestronglyMeasurable
    refine .of_forall fun x => ?_
    change ‖V (u⁻¹ • x)‖ ≤ _
    rw [Real.norm_of_nonneg (hV _).1]
    exact (hV _).2.trans (pv_mono hm hn (hp _) (hr 0 _ (by simp)))
  have hj (g : Profile N) (hg : Integrable g volume) :
      Integrable (fun x => g x*V x) volume := by simpa using hVP g hg 1
  have hP : Integrable P volume := by
    refine ((ppTail hm hp hc hr hi).add (ppTail hn hp hc hr hi)).congr (.of_forall fun x => ?_)
    simp only [P,r,pp,Pi.add_apply]
    ring
  refine ⟨hj w hwi,hP,?_⟩
  apply pohoz_left (w:=∫ x,w x)
  intro δ hd
  have rp x : 0<r x := (hp x).trans_le (le_max_left _ _)
  have rc : Continuous r := hc.max continuous_const
  have hpos x : 0<pv m n (r x) := by
    have h := rp x
    unfold pv
    positivity
  have hmono (x y : Space N) (h : ‖x‖ ≤ ‖y‖) : r y ≤ r x :=
    max_le_max (hr x y h) le_rfl
  filter_upwards [pohozSmall (fun x => pv m n (r x)) ((pv_cont hm hn).comp rc) hpos
    (fun x y h => pv_mono hm hn (rp y) (hmono x y h)) hd,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with u hδ hu hu'
  have hu0 : 0<u := hu
  have hu1 : u<1 := hu'
  have htu := hwi.comp_smul (inv_ne_zero hu0.ne')
  have h2 := hVP w hwi u
  obtain ⟨hI,hE⟩ := pDiff hu0 w V (hj w hwi) (hj _ htu) h2
    (pUpperPair ha han hp hr he w V hw hwi hw0 hw1 (fun _ => rfl) hu0 hu1.le h2)
  have hP2 : Integrable (fun x => P x-P (u⁻¹ • x)) volume :=
    hP.sub (hP.comp_smul (inv_ne_zero hu0.ne'))
  have hI2 : Integrable (fun x => w x-w (u⁻¹ • x)) volume := hwi.sub htu
  rw [← hE,← pScaleSub hu0 hP,mul_right_comm δ,mul_assoc δ,←pScaleSub hu0 hwi]
  rw [←integral_const_mul,←integral_sub hI (hP2.const_mul _),←integral_const_mul δ]
  refine integral_mono (hI.sub (hP2.const_mul _)) (hI2.const_mul _) fun x => ?_
  let y := u⁻¹ • x
  have hx : r y ≤ r x := by
    apply hmono
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hu0).le]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hu0).mpr hu1.le)
  have wr z : w z = r z-1 := by
    unfold w r
    rcases le_total (ρ z) 1 with hh|hh
    · rw [max_eq_right (sub_nonpos.mpr hh),max_eq_right hh,sub_self]
    rw [max_eq_left (sub_nonneg.mpr hh),max_eq_left hh]
  have huα := Real.rpow_nonneg hu0.le α
  change (w x-w y)*(V x+u^α*V y)-(1+u^α)*(P x-P y) ≤ δ*(w x-w y)
  rw [wr,wr,sub_sub_sub_cancel_right,show P x-P y = pp m n (r x)-pp m n (r y) from sub_sub_sub_cancel_right _ _ _]
  refine le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (add_le_add (hV' x) (mul_le_mul_of_nonneg_left (hV' y) huα))
      (sub_nonneg.mpr hx)) le_rfl) ?_
  exact (le_abs_self _).trans (pp_step hm hn (rp y) hx huα
    (Real.rpow_lt_one hu0.le hu1 ha).le (hδ x))

end
end TF45Base
end PartPohozLocal

section PartCutKernel
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}

theorem cutBound (hN : 1≤N) (ha : 0<α) (han : α<(N:ℝ)) {R : ℝ} (hr : 1≤R) :
    ∃ B k : ℝ, 0 < B ∧ 0 < k ∧ ∀ z : Space N, ‖z‖ = 2*R →
      (∀ y, ‖y‖ ≤ R → k ≤ rieszKernel N α (z-y)) ∧
      ∀ (f : Profile N), (∀ y, 0 ≤ f y) →
      Integrable (fun y => rieszKernel N α (z-y)*f y) volume →
      (∫ y, rieszKernel N α (z-y)*f y) ≤ 2 →
      ∀ x, ‖x‖ ≤ R → Integrable (fun y => rieszKernel N α (x-y)*min (f y) 1) volume →
      (∫ y, rieszKernel N α (x-y)*min (f y) 1) ≤ B := by
  let K := rieszKernel N α
  let c := rieszConstant N α
  let a := α-(N:ℝ)
  let h := (Metric.ball (0:Space N) (4*R)).indicator K
  have hp : 0<R := zero_lt_one.trans_le hr
  have hc : 0<c := rieszConstant_pos ha han
  have hn : a<0 := sub_neg.mpr han
  have hk := rieszKernel_nonneg ha han
  have hh : Integrable h volume :=
    (rieszKernel_integrableOn_ball hN ha han (4*R)).integrable_indicator measurableSet_ball
  have hh0 (x) : 0 ≤ h x := indicator_nonneg (fun x _ => hk x) _
  have hh' : 0 ≤ ∫ x,h x := integral_nonneg hh0
  let L := (2:ℝ)^(-a)
  have hl : 0<L := by unfold L; positivity
  refine ⟨(∫ x,h x)+L*2,c*(3*R)^a,by positivity,by positivity,?_⟩
  intro z hz
  constructor
  · intro y hy
    have he : ‖z-y‖ ≤ 3*R := (norm_sub_le z y).trans (by linarith)
    have hd : 0 < ‖z-y‖ := by linarith [norm_sub_norm_le z y]
    rw [rieszKernel_eq_norm_rpow han]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd he hn.le) hc.le
  intro f hf hi hi' x hx hxi
  have hm (y : Space N) :
      K (x-y)*min (f y) 1 ≤ h (x-y) + L*(K (z-y)*f y) := by
    by_cases ht : ‖x-y‖ < 4*R
    · have he : h (x-y) = K (x-y) := indicator_of_mem (Metric.mem_ball.mpr
        (by rw [dist_zero_right];exact ht)) _
      rw [he]
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (hk _) (min_le_right _ _))
        (mul_nonneg hl.le (mul_nonneg (hk _) (hf y)))
    have hxy : 0 < ‖x-y‖ := lt_of_lt_of_le (by positivity : 0 < 4*R) (le_of_not_gt ht)
    have ht' : ‖x-z‖ ≤ 3*R := (norm_sub_le x z).trans (by linarith)
    have hy : 0 < ‖z-y‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub x z y]
    have he : ‖z-y‖ ≤ 2*‖x-y‖ := by
      have h' := norm_sub_le_norm_sub_add_norm_sub z x y
      rw [norm_sub_rev z x] at h'
      linarith
    have hK : K (x-y) ≤ L*K (z-y) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hy he hn.le
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hxy.le] at h1
      unfold K L
      rw [rieszKernel_eq_norm_rpow han,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
      change c * ‖x-y‖^a * 2^a ≤ c * ‖z-y‖^a
      rw [mul_assoc,mul_comm _ (2^a)]
      exact mul_le_mul_of_nonneg_left h1 hc.le
    refine le_add_of_nonneg_of_le (hh0 _) ?_
    rw [← mul_assoc]
    exact mul_le_mul hK (min_le_left _ _) (le_min (hf y) zero_le_one) (mul_nonneg hl.le (hk _))
  have hhx : Integrable (fun y => h (x-y)) volume := hh.comp_sub_left x
  have hb := integral_mono hxi (hhx.add (hi.const_mul L)) hm
  simp only [Pi.add_apply] at hb
  rw [integral_add hhx (hi.const_mul L),integral_sub_left_eq_self,integral_const_mul] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' hl.le))
end TF45Base
end
end PartCutKernel

section PartCutEnergy
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m n : ℝ} {ρ : Profile N}

private lemma cutPoint {r V B : ℝ} (hr : 0<r) (_hV : 0≤V) (hB : 0<B)
    (hn : 1<n) (hn' : n≤2) (hh : r^(n-1) ≤ V+B) :
    r^n ≤ max (r-1) 0*V+(B+1)*r := by
  have he : r^n = r^(n-1)*r := by rw [Real.rpow_sub_one hr.ne',div_mul_cancel₀ _ hr.ne']
  rw [he]
  by_cases h : 1≤r
  · have hh' := Real.rpow_le_rpow_of_exponent_le h (show n-1≤1 by linarith)
    rw [Real.rpow_one] at hh'
    rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [hB,hh',mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]
  rw [max_eq_right (by linarith : r-1≤0),zero_mul,zero_add]
  apply mul_le_mul_of_nonneg_right _ hr.le
  exact (Real.rpow_le_one hr.le (not_le.mp h).le (sub_nonneg.mpr hn.le)).trans
    (le_add_of_nonneg_left hB.le)

theorem cutEnergy (hN : 1≤N) (ha : 0<α) (han : α<(N:ℝ)) {R : ℝ} (hr : 1≤R) :
    ∃ D : ℝ, ∀ {m n η : ℝ} {ρ : Profile N},
      1 < m → m < n → n≤2 → 0<η → (∀ x,0<ρ x) → Continuous ρ →
      Integrable (fun x => ρ x^m) volume → Integrable (fun x => ρ x^n) volume →
      (∀ x, Integrable (fun y => rieszKernel N α (x-y)*ρ y) volume) →
      (∀ x, (∫ y,rieszKernel N α (x-y)*ρ y) = ρ x^(m-1)+ρ x^(n-1)) →
      (∀ x,R≤‖x‖ → ρ x ≤ 1 ∧ ρ x^(n-m) ≤ η) →
      let w := fun x => max (ρ x-1) 0
      let V := fun x => ∫ y,rieszKernel N α (x-y)*w y
      Integrable (fun x => w x*V x) volume →
      (∫ x,ρ x^n)-η*(∫ x,ρ x^m)-D ≤ ∫ x,w x*V x := by
  obtain ⟨B,k,hB,hk,hh⟩ := cutBound hN ha han hr
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨z,hz⟩ := exists_norm_eq (Space N) (by linarith : 0≤2*R)
  obtain ⟨low,high⟩ := hh z hz
  let A := (B+1)/k
  have hA : 0<A := by unfold A; positivity
  refine ⟨A*2,?_⟩
  intro m n η ρ hm hmn hn hη hp hc im jn hi he hout w V hw
  have h1 := hm.trans hmn
  have hρ := (hout z (by linarith)).1
  have hz' : (∫ y,rieszKernel N α (z-y)*ρ y) ≤ 2 := by
    rw [he]
    linarith [Real.rpow_le_one (hp z).le hρ (sub_nonneg.mpr hm.le),
      Real.rpow_le_one (hp z).le hρ (sub_nonneg.mpr h1.le)]
  have hK := rieszKernel_nonneg ha han
  have bound (x : Space N) : ρ x^n ≤
      w x * V x + η*ρ x^m + A*(rieszKernel N α (z-x)*ρ x) := by
    have hv : 0≤V x := integral_nonneg fun y => mul_nonneg (hK _) (le_max_right _ _)
    have h0 := hp x
    rcases le_total R ‖x‖ with hx|hx
    · have h2 := mul_le_mul_of_nonneg_right (hout x hx).2 (Real.rpow_pos_of_pos h0 m).le
      rw [←Real.rpow_add h0,sub_add_cancel] at h2
      exact (h2.trans (le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) hv))).trans
        (le_add_of_nonneg_right (mul_nonneg hA.le (mul_nonneg (hK _) h0.le)))
    let f := fun y => rieszKernel N α (x-y)*min (ρ y) 1
    have hf : Integrable f volume := by
      refine (hi x).mono' (((rieszKernel_measurable N α).comp
        (measurable_const.sub measurable_id)).mul (hc.measurable.min measurable_const)).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (show 0 ≤ f y from mul_nonneg (hK _) (le_min (hp y).le zero_le_one))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hK _)
    have hh' : V x = (ρ x^(m-1)+ρ x^(n-1)) - ∫ y,f y := by
      rw [← he,← integral_sub (hi x) hf]
      apply integral_congr_ae
      filter_upwards with y
      unfold f w
      rw [← mul_sub,show ρ y - min (ρ y) 1 = max (ρ y-1) 0 by
        rcases le_total (ρ y) 1 with h|h
        · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
        · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]]
    have h3 := high ρ (fun y => (hp y).le) (hi z) hz' x hx hf
    have h4 : ρ x^(n-1) ≤ V x+B := by
      rw [hh']
      change (∫ y,f y) ≤ B at h3
      linarith [Real.rpow_pos_of_pos h0 (m-1)]
    have h5 := mul_le_mul_of_nonneg_left (low x hx) hA.le
    rw [show A*k=B+1 from div_mul_cancel₀ _ hk.ne'] at h5
    refine (cutPoint h0 hv hB h1 hn h4).trans (add_le_add
      (le_add_of_nonneg_right (mul_nonneg hη.le (Real.rpow_pos_of_pos h0 m).le)) ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 h0.le
  have h := integral_mono jn ((hw.add (im.const_mul η)).add ((hi z).const_mul A)) bound
  simp only [Pi.add_apply] at h
  have hj : Integrable (fun x => w x*V x + η*ρ x^m) volume := hw.add (im.const_mul η)
  rw [integral_add hj ((hi z).const_mul A)] at h
  rw [integral_add hw (im.const_mul η),integral_const_mul,integral_const_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left hz' hA.le]
end TF45Base
end
end PartCutEnergy

section PartBounded
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
variable {N : ℕ} {α m₀ n₀ : ℝ} {m n : ℕ → ℝ}

set_option maxHeartbeats 900000 in
theorem allBounds
    (hN : 1 ≤ N) (ha : 0 < α) (han : α < N) (hm0 : m₀ < 2*(N:ℝ)/(N+α))
    (hn0 : 2*(N:ℝ)/(N+α) < n₀) (tm : Tendsto m atTop (𝓝 m₀)) (tn : Tendsto n atTop (𝓝 n₀))
    (h : ∀ i, 1 < m i ∧ m i< n i ∧ n i≤2) (ρ : ℕ → Profile N)
    (hp : ∀ i x, 0 < ρ i x) (ho : ∀ i x y, ‖x‖ ≤ ‖y‖ → ρ i y ≤ ρ i x)
    (hct : ∀ i, Continuous (ρ i)) (h1 : ∀ i, Integrable (ρ i) volume)
    (hm : ∀ i, Integrable (fun x => ρ i x^m i) volume)
    (hn : ∀ i, Integrable (fun x => ρ i x^n i) volume)
    (hi : ∀ i x, Integrable (fun y => rieszKernel N α (x-y)*ρ i y) volume)
    (he : ∀ i x, (∫ y, rieszKernel N α (x-y)*ρ i y) = ρ i x^(m i-1)+ρ i x^(n i-1))
    (hb : ∀ η : ℝ, 0<η → ∃ R : ℝ, 1≤R ∧ ∀ᶠ i in atTop, ∀ x, R≤‖x‖ → ρ i x≤η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      (∫ x, ρ i x^m i) ≤ B ∧ (∫ x, ρ i x^n i) ≤ B ∧ ρ i 0 ≤ B := by
  have hz := ha.trans han
  have hp0 : 1≤ m₀ := ge_of_tendsto tm (.of_forall fun i => (h i).1.le)
  have hm' i := (h i).1.trans (h i).2.1
  refine peakBound hN ha han hm0 hn0 tm tn h ρ hp (fun i x => ho i 0 x (by simp))
    hm hn hi he hb ?_ ?_
  · let t := 2*(N:ℝ)/(N+α)
    have hpos : 0 < m₀ := zero_lt_one.trans_le hp0
    have hc : 0 < t/m₀-1 := sub_pos.mpr ((one_lt_div hpos).mpr hm0)
    refine ⟨(t/m₀-1)/2,half_pos hc,?_⟩
    have tl := ((tendsto_const_nhds (x:=t)).div tm hpos.ne').sub_const 1
    filter_upwards [tl.eventually (lt_mem_nhds (half_lt_self hc))] with i hh
    have p := pohoz ha han (h i).1 (hm' i) (hp i) (hct i) (ho i) (h1 i) (he i)
    let A := ∫ x,ρ i x^m i
    let B := ∫ x,ρ i x^n i
    have hA : 0 ≤ A := integral_nonneg fun x => (Real.rpow_pos_of_pos (hp i x) _).le
    have hB : 0 ≤ B := integral_nonneg fun x => (Real.rpow_pos_of_pos (hp i x) _).le
    have htn : 0 ≤ t := by unfold t; positivity
    have hp' := zero_lt_one.trans (hm' i)
    have hab : A+B = t*(A/m i+B/n i) := by
      unfold t
      rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
      change ((N:ℝ)+α)*(A+B)/2 = _ at p
      linarith only [p]
    have hmA := mul_le_mul_of_nonneg_right (show (t/m₀-1)/2 ≤ t/m i-1 from hh.le) hA
    have eq : t/m i*A = t*(A/m i) := by ring
    change _ ≤ B
    linarith only [hmA,eq,hab,mul_nonneg htn (div_nonneg hB hp'.le)]
  intro η hη
  let d := (n₀-m₀)/2
  have hd : 0 < d := half_pos (sub_pos.mpr (hm0.trans hn0))
  let e := min 1 (η^d⁻¹)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨R,hR,hh⟩ := hb e ep
  obtain ⟨D,hD⟩ := cutEnergy hN ha han hR
  refine ⟨D,?_⟩
  filter_upwards [hh,(tn.sub tm).eventually (lt_mem_nhds (show d< n₀-m₀ from
    half_lt_self (sub_pos.mpr (hm0.trans hn0))))] with i hR' hgap
  have ht (x) (hx : R≤‖x‖) : ρ i x ≤ 1 ∧ ρ i x^(n i-m i) ≤ η := by
    obtain ⟨h1',h2'⟩ := le_min_iff.mp (hR' x hx)
    refine ⟨h1',(Real.rpow_le_rpow_of_exponent_ge (hp i x) h1' hgap.le).trans ?_⟩
    exact (Real.rpow_le_rpow (hp i x).le h2' hd.le).trans_eq (Real.rpow_inv_rpow hη.le hd.ne')
  obtain ⟨hw,hj,hc⟩ := localPohoz ha han (h i).1 (hm' i) (hp i) (hct i) (ho i) (h1 i) (he i)
  have lower := hD (h i).1 (h i).2.1 (h i).2.2 hη (hp i) (hct i) (hm i) (hn i) (hi i) (he i) ht hw
  refine (mul_le_mul_of_nonneg_left lower (add_pos hz ha).le).trans (hc.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpp : Integrable (fun x => pp (m i) (n i) (ρ i x)) volume :=
    ((hm i).div_const _).add ((hn i).div_const _)
  have hs : MeasurableSet {x | 1≤ρ i x} := measurableSet_le measurable_const (hct i).measurable
  refine integral_mono hj (show Integrable (fun x => if 1≤ρ i x then pp (m i) (n i) (ρ i x)
      else 0) volume from hpp.indicator hs) ?_
  intro x
  change pp (m i) (n i) (max (ρ i x) 1) - pp (m i) (n i) 1 ≤
    if 1 ≤ ρ i x then pp (m i) (n i) (ρ i x) else 0
  by_cases hx : 1≤ρ i x
  · rw [ite_eq_left hx,max_eq_left hx]
    apply sub_le_self
    unfold pp
    have := (h i).1
    have := hm' i
    positivity
  rw [ite_eq_right hx,max_eq_right (not_le.mp hx).le,sub_self]
end TF45Base
end
end PartBounded

section PartPeakPower
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.Sub45NearNewtonRieszDecay Filter Set Real
open scoped Topology
namespace TF45Base

private lemma peakOrder {a b k d c r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 < r) (hrb : r ≤ 2*b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a^(-k)*b^(-d) ≤ 2^c*r^(-c)*a^(-(k+d-c)) := by
  have hb := ha.trans_le hab
  have h1 : b^(-c) ≤ 2^c*r^(-c) := by
    rw [rpow_neg hb.le, rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_eq_div,div_le_iff₀ (by positivity), ← mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb.le]
    exact rpow_le_rpow hr.le hrb hc
  calc
    _ = b^(-c) * (a^(-k)*b^(c-d)) := by
      rw [mul_left_comm,← rpow_add hb,show -c+(c-d) = -d by ring]
    _ ≤ 2^c*r^(-c)*(a^(-k)*a^(c-d)) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hab (by linarith))
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add ha,show -k+(c-d) = -(k+d-c) by ring]

variable {N : ℕ} {α k c : ℝ}
private theorem peakKernel (ha : 0 < α) (han : α < N) :
    ∃ L : ℝ, 0<L ∧ ∀ y : Space N, rieszKernel N α y ≤
      rieszNearKernel N α y + L*decay ((N:ℝ)-α) y := by
  let b := (N:ℝ)-α
  have hb : 0 < b := sub_pos.mpr han
  have hk := rieszConstant_pos ha han
  refine ⟨rieszConstant N α * 2^b,by positivity,?_⟩
  intro y
  by_cases hy : y ∈ Metric.ball (0 : Space N) 1
  · unfold rieszNearKernel
    rw [indicator_of_mem hy]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (decay_pos _ _).le)
  rw [rieszKernel_eq_norm_rpow han, show α-(N:ℝ) = -b by unfold b; ring,
    show rieszNearKernel N α y = 0 from indicator_of_notMem hy _,zero_add,mul_assoc]
  have h : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold decay
  change ‖y‖^(-b) ≤ _*(1+‖y‖)^(-b)
  rw [rpow_neg (norm_nonneg y), rpow_neg (by positivity : 0 ≤ 1+‖y‖),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (by have := zero_lt_one.trans_le h; positivity),
    ← mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (norm_nonneg y)]
  exact rpow_le_rpow (by positivity) (by linarith) hb.le

private theorem peakOrderPair {k b c : ℝ} (hc : 0 ≤ c) (hck : c ≤ k) (hcb : c ≤ b)
    (x y : Space N) : decay b (x-y)*decay k y ≤ 2^c*decay c x*
      (decay (k+b-c) y + decay (k+b-c) (x-y)) := by
  have hn := norm_sub_norm_le x y
  rcases le_total ‖y‖ ‖x-y‖ with h|h
  · rw [mul_comm (decay b _)]
    exact (peakOrder (a:=1+‖y‖) (b:=1+‖x-y‖) (r:=1+‖x‖) (k:=k)
      (by positivity) (by linarith) (by positivity) (by linarith) hc hcb).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (decay_pos _ _).le)
          (mul_nonneg (by positivity) (decay_pos _ _).le))
  rw [add_comm k b]
  exact (peakOrder (a:=1+‖x-y‖) (b:=1+‖y‖) (r:=1+‖x‖) (k:=b)
    (by positivity) (by linarith) (by positivity) (by linarith) hc hck).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (decay_pos _ _).le)
        (mul_nonneg (by positivity) (decay_pos _ _).le))

theorem peakPower (hN : 1 ≤ N) (ha : 0<α) (han : α < N)
    (hc : 0 < c) (hcb : c ≤ (N:ℝ)-α) (hck : c+α<k) {C : ℝ} (hC : 0<C) :
    ∃ L : ℝ, 0<L ∧ ∀ ρ : Profile N, (∀ y, ρ y ≤ C*decay k y) →
    ∀ x, Integrable (fun y => rieszKernel N α (x-y)*ρ y) volume →
      (∫ y, rieszKernel N α (x-y)*ρ y) ≤ L*decay c x := by
  obtain ⟨B,hB,hb⟩ := peakKernel ha han
  let K := rieszNearKernel N α
  let d := k+((N:ℝ)-α)-c
  let f := decay (N:=N) d
  have hk : Integrable K volume :=
    (rieszKernel_integrableOn_ball hN ha han 1).integrable_indicator measurableSet_ball
  have hk0 (x) : 0 ≤ K x := indicator_nonneg (fun x _ => rieszKernel_nonneg ha han x) _
  have hfi : Integrable f volume := decay_integrable hN (by unfold d; linarith)
  let L := C * 2^c * ((∫ y, K y) + B*((∫ y, f y)+(∫ y, f y)))
  refine ⟨max 1 L, lt_max_of_lt_left one_pos, ?_⟩
  intro ρ hr x hi
  let z := 2^c*decay c x
  have hz : 0<z := mul_pos (by positivity) (decay_pos _ _)
  have haux (y : Space N) : K (x-y)*decay k y ≤ z*K (x-y) := by
    rw [mul_comm z]
    by_cases hxy : x-y ∈ Metric.ball (0:Space N) 1
    · have hxy' : ‖x-y‖ < 1 := by simpa [Metric.mem_ball] using hxy
      apply mul_le_mul_of_nonneg_left _ (hk0 _)
      have hr' : 1+‖x‖ ≤ 2*(1+‖y‖) := by linarith [norm_sub_norm_le x y, norm_nonneg y]
      unfold z decay
      refine (rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+‖y‖) (by linarith : -k ≤ -c)).trans ?_
      rw [rpow_neg (by positivity : 0 ≤ 1+‖y‖),rpow_neg (by positivity : 0 ≤ 1+‖x‖),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity),inv_mul_eq_div,
        div_le_iff₀ (by positivity), ← mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity)]
      exact rpow_le_rpow (by positivity) hr' hc.le
    · rw [show K (x-y) = 0 from indicator_of_notMem hxy _,zero_mul,zero_mul]
  have hpoint (y : Space N) : rieszKernel N α (x-y) * ρ y ≤
      C*z*(K (x-y) + B*(f y + f (x-y))) := by
    have hh := peakOrderPair hc.le (by linarith : c ≤ k) hcb x y
    calc
      _ ≤ (K (x-y) + B*decay ((N:ℝ)-α) (x-y))*(C*decay k y) :=
        (mul_le_mul_of_nonneg_left (hr y) (rieszKernel_nonneg ha han _)).trans
          (mul_le_mul_of_nonneg_right (hb _) (mul_nonneg hC.le (decay_pos _ _).le))
      _ = C*(K (x-y)*decay k y+B*(decay ((N:ℝ)-α) (x-y)*decay k y)) := by ring
      _ ≤ C*(z*K (x-y)+B*(z*(f y+f (x-y)))) := mul_le_mul_of_nonneg_left
        (add_le_add (haux y) (mul_le_mul_of_nonneg_left hh hB.le)) hC.le
      _ = _ := by ring
  have hix : Integrable (fun y => K (x-y)) volume := hk.comp_sub_left x
  have hfx : Integrable (fun y => f (x-y)) volume := hfi.comp_sub_left x
  have hsum : Integrable (fun y => f y + f (x-y)) volume := hfi.add hfx
  have hv := integral_mono hi ((hix.add (hsum.const_mul B)).const_mul (C*z)) hpoint
  simp only [Pi.add_apply] at hv
  rw [integral_const_mul, integral_add hix (hsum.const_mul B), integral_const_mul,
    integral_add hfi hfx, integral_sub_left_eq_self K, integral_sub_left_eq_self f] at hv
  exact hv.trans ((le_of_eq (show _ = L*decay c x by unfold z L; ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (decay_pos _ _).le))

end TF45Base
end
end PartPeakPower

section PartPeakSeed
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.Sub45NearNewtonRieszDecay Filter Set Real Metric
open scoped Topology
namespace TF45Base
variable {N : ℕ}

theorem peakRoot {t k C a : ℝ} (ht : 0<t) (ha : 0<a) (x : Space N)
    (h : a^t*(1+‖x‖)^k ≤ C) :
    a ≤ C^(t⁻¹) * decay (k/t) x := by
  have he := (le_div_iff₀ (by positivity : 0 < (1+‖x‖)^k)).mpr h
  have hc : 0<C := lt_of_lt_of_le (by positivity) h
  have hz := rpow_le_rpow (by positivity) he (inv_pos.mpr ht).le
  rw [rpow_rpow_inv ha.le ht.ne',div_rpow hc.le (by positivity), ← rpow_mul (by positivity),
    div_eq_mul_inv, ← rpow_neg (by positivity : 0 ≤ 1+‖x‖), ← div_eq_mul_inv k] at hz
  exact hz

theorem peakSeed (hN : 1 ≤ N) {t B : ℝ} (ht : 1<t) (ht' : t<2) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℝ) (f : Profile N), 1 < m → m ≤ t →
      (∀ x, 0 < f x) → (∀ x y, ‖x‖ ≤ ‖y‖ → f y ≤ f x) →
      Integrable (fun x => f x^m) volume → (∫ x, f x^m) ≤ B → f 0 ≤ B →
      ∀ x, f x ≤ C * decay ((N:ℝ)/t) x := by
  let _ : NeZero N := ⟨by omega⟩
  let v := volume.real (ball (0:Space N) 1)
  have hv : 0<v := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have ht0 : 0<t := by linarith
  let K := max (B^t) (max 1 B * B / v) * (2:ℝ)^(N:ℝ)
  have hK : 0<K := by unfold K; positivity
  refine ⟨K^(t⁻¹), by positivity, ?_⟩
  intro m f hm hmt hp hr hi hF hb x
  have hx := hp x
  have hxB := (hr 0 x (by simp)).trans hb
  apply peakRoot ht0 hx
  rcases le_total ‖x‖ 1 with h|h
  · exact mul_le_mul ((rpow_le_rpow hx.le hxB ht0.le).trans (le_max_left _ _))
      (rpow_le_rpow (by positivity) (by linarith : 1+‖x‖ ≤ 2) (by positivity))
      (by positivity) (by positivity)
  have hcmp : f x ^ t ≤ max 1 B * f x ^ m := by
    have hh : f x ^ (t-m) ≤ max 1 B := by
      rcases le_total (f x) 1 with h'|h'
      · exact (rpow_le_one hx.le h' (by linarith)).trans (le_max_left _ _)
      · exact (rpow_le_self_of_one_le h' (by linarith)).trans (hxB.trans (le_max_right _ _))
    have := mul_le_mul_of_nonneg_right hh (rpow_nonneg hx.le m)
    rwa [← rpow_add hx,sub_add_cancel] at this
  have hmass : ‖x‖^(N:ℝ)*v*f x^m ≤ B := by
    have hI : Integrable ((ball (0:Space N) ‖x‖).indicator (fun _ => f x ^ m)) volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hz := integral_mono hI hi (fun y => by
      by_cases hy : y ∈ ball (0:Space N) ‖x‖
      · rw [indicator_of_mem hy]
        exact rpow_le_rpow hx.le (hr y x (by simpa [mem_ball] using (Metric.mem_ball.mp hy).le)) (by linarith)
      · rw [indicator_of_notMem hy]
        exact rpow_nonneg (hp y).le _)
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at hz
    have vs : volume.real (ball (0:Space N) ‖x‖) = ‖x‖^(N:ℝ)*v := by
      rw [measureReal_def,Measure.addHaar_ball volume _ (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,Real.rpow_natCast]
      rfl
    rw [vs] at hz
    exact hz.trans hF
  have haux : f x^t * ‖x‖^(N:ℝ) ≤ max 1 B * B / v := by
    apply (le_div_iff₀ hv).mpr
    calc
      _ ≤ max 1 B * f x ^ m * ‖x‖^(N:ℝ) * v := by gcongr
      _ = max 1 B * (‖x‖^(N:ℝ)*v*f x^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hx' := rpow_le_rpow (by positivity) (by linarith : 1+‖x‖ ≤ ‖x‖*2) (by positivity : 0 ≤ (N:ℝ))
  rw [mul_rpow (norm_nonneg _) (by norm_num : 0 ≤ (2:ℝ))] at hx'
  refine (mul_le_mul_of_nonneg_left hx' (rpow_nonneg hx.le t)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (haux.trans (le_max_right _ _)) (by positivity)
end TF45Base
end
end PartPeakSeed

section PartPeakDecay
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.Sub45NearNewtonRieszDecay Filter Set Real
open scoped Topology
namespace TF45Base

private lemma cross {N : ℕ} {α t : ℝ} (hN : 0 < (N:ℝ)) (ht : 1<t)
    (ht' : t < 2) (hp : t*(N+α) < 2*(N:ℝ)) (P : ℝ → Prop)
    (hs : P ((N:ℝ)/t))
    (step : ∀ k c : ℝ, 0 < c → c ≤ (N:ℝ)-α → c+α<k → P k → P (c/(t-1))) :
    ∃ d : ℝ, (N:ℝ)<d ∧ P d := by
  let k := (N:ℝ)/t
  have ht0 : 0<t := by linarith
  have hk : 0 < k := div_pos hN ht0
  have hkt : k*t=(N:ℝ) := div_mul_cancel₀ _ ht0.ne'
  have hη : 0<k*(2-t)-α := by
    apply pos_of_mul_pos_left _ ht0.le
    nlinarith [congrArg (fun z => z*t) hkt]
  let η := (k*(2-t)-α)/2
  have he : 0<η := half_pos hη
  let F (j : ℕ) := k+j*η
  obtain ⟨j,hj⟩ := exists_nat_gt (((N:ℝ)-k)/η)
  have hc : (N:ℝ) < F j := by unfold F; linarith [(div_lt_iff₀ he).mp hj]
  by_contra! hno
  apply hno _ hc
  clear hj hc
  induction j with
  | zero => simpa [F] using hs
  | succ j ih =>
    have hf : F j ≤ N := le_of_not_gt (fun h => hno _ h ih)
    have hf' : k ≤ F j := le_add_of_nonneg_right (by positivity)
    let c := (F j + η)*(t-1)
    have hpos : 0<c := mul_pos (by linarith) (by linarith)
    have hgap : c+α<F j := by
      unfold c
      have hη' : 2*η = k*(2-t)-α := by unfold η; ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr ht'.le)]
    have hx := step _ _ hpos (by linarith : c≤(N:ℝ)-α) hgap ih
    have hf2 : F (j+1) = c/(t-1) := by
      unfold c F; rw [mul_div_cancel_right₀ _ (by linarith : t - 1 ≠ 0),Nat.cast_add,Nat.cast_one]; ring
    rwa [hf2]

theorem peakDecay {N : ℕ} {α m₀ : ℝ} {m n : ℕ → ℝ}
    (hN : 1 ≤ N) (ha : 0 < α) (han : α < N) (hm0 : m₀ < 2*(N:ℝ)/(N+α))
    (tm : Tendsto m atTop (𝓝 m₀))
    (h : ∀ i, 1 < m i ∧ m i<n i ∧ n i≤2) (ρ : ℕ → Profile N)
    (hp : ∀ i x, 0 < ρ i x) (hr : ∀ i x y, ‖x‖ ≤ ‖y‖ → ρ i y ≤ ρ i x)
    (hm : ∀ i, Integrable (fun x => ρ i x^m i) volume)
    (hi : ∀ i x, Integrable (fun y => rieszKernel N α (x-y)*ρ i y) volume)
    (he : ∀ i x, (∫ y, rieszKernel N α (x-y)*ρ i y) = ρ i x^(m i-1)+ρ i x^(n i-1))
    (hb : ∃ B : ℝ, 0<B ∧ ∀ᶠ i in atTop, (∫ x,ρ i x^m i) ≤ B ∧ ρ i 0 ≤ B) :
    ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C*(1+‖x‖)^(-d) := by
  have hN' := ha.trans han
  have hd : 0 < (N:ℝ)+α := by positivity
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hm0 ((one_lt_div hd).mpr (by linarith :
    (N:ℝ)+α < 2*N)))
  have ht1 := (le_max_right _ _).trans_lt ht
  have hp' := (lt_div_iff₀ hd).mp ht'
  have ht2 : t < 2 := ht'.trans ((div_lt_iff₀ hd).mpr (by linarith))
  have htm : ∀ᶠ i in atTop, m i < t := tm.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt ht))
  obtain ⟨B,hB,hb'⟩ := hb
  let P (k : ℝ) := ∃ C : ℝ, 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C * decay k x
  suffices hh : ∃ d : ℝ, (N:ℝ)<d ∧ P d by
    obtain ⟨d,hD,C,hC,hc⟩ := hh
    exact ⟨d,C,hD,hC,hc⟩
  apply cross hN' ht1 ht2 hp' P
  · obtain ⟨C,hC,hseed⟩ := peakSeed hN ht1 ht2 hB
    refine ⟨C,hC,?_⟩
    filter_upwards [htm,hb'] with i htmi hb'' using
      hseed _ _ (h i).1 htmi.le (hp i) (hr i) (hm i) hb''.1 hb''.2
  intro k c hc hcn hck hk
  obtain ⟨C,hC,hbC⟩ := hk
  obtain ⟨L,hL,hpot⟩ := peakPower hN ha han hc hcn hck hC
  have ht0 : 0<t-1 := by linarith
  refine ⟨(max 1 B * L)^((t-1)⁻¹),by positivity,?_⟩
  filter_upwards [hbC,htm,hb'] with i hci hmi hbi
  intro x
  have hx := hp i x
  apply peakRoot ht0 hx
  have hV := hpot (ρ i) hci x (hi i x)
  rw [he] at hV
  have hxB := (hr i 0 x (by simp)).trans hbi.2
  have hpow : ρ i x ^ (t-m i) ≤ max 1 B := by
    rcases le_total (ρ i x) 1 with h'|h'
    · exact (rpow_le_one hx.le h' (by linarith)).trans (le_max_left _ _)
    · exact (rpow_le_self_of_one_le h' (by linarith [(h i).1])).trans (hxB.trans (le_max_right _ _))
  have hbV := mul_le_mul hpow ((le_add_of_nonneg_right (by positivity : 0 ≤ ρ i x^(n i-1))).trans hV)
    (rpow_nonneg hx.le _) (by positivity)
  rw [← rpow_add hx, show t-m i+(m i-1)=t-1 by ring,← mul_assoc,decay,
    rpow_neg (by positivity : 0≤1+‖x‖),← div_eq_mul_inv] at hbV
  exact (le_div_iff₀ (by positivity)).mp hbV
end TF45Base
end
end PartPeakDecay
end Prior45BasePeak
