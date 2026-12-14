import Conjectures.Tfc.Tf081.LimitSeq

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF081

def Close (k e t : ℝ) (u : X → ℝ) (g : X → ℝ) : Prop :=
  tuple k e t u ∧ TF082.centered (fun x => u (0+x)) ∧
  eLpNorm (entF e u - g) 2 volume < ENNReal.ofReal t ∧
  Real.log (den k e t (entF e u)) / (k*e^2) < t * loss

theorem Slice.pick {z : ℝ} (r : Slice z) (hup : UpperInput) (sharp : RadialSharp) :
    ∃ j, 0 < r.e j ∧ r.e j < 1/2 ∧ r.e j < r.s j / 256 ∧
      Close (r.k j) (r.e j) (r.s j) (r.u j) r.w.f ∧
      Close (r.k j) (r.e j) (r.s j) (r.v j) r.w.f ∧
      |Real.log (quotient (r.k j) (r.e j) (r.s j) (entF (r.e j) (r.u j))) /
        (r.k j*(r.e j)^2) - S z| < z := by
  have ht := r.pos
  have ht1 : r.t ≤ 1 := by linarith [r.small]
  have h1 := denEventually hup sharp r.pos ht1 r.hk r.he r.hs r.du
  have h2 := denEventually hup sharp r.pos ht1 r.hk r.he r.hs r.dv
  have hu := Tendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos ht)) r.su
  have hv := Tendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos ht)) r.sv
  have hq := Metric.tendsto_nhds.mp r.scale z (by linarith [r.bound])
  obtain ⟨j,hj,ha,hb,hc,hd,hh⟩ := ((r.he.eventually_lt_const
    (show 0 < r.t/512 by positivity)).and (h1.and (h2.and (hu.and (hv.and hq))))).exists
  obtain ⟨_,_,he,he',hs,_,hu',hcu⟩ := r.du j
  obtain ⟨_,_,_,_,_,_,hv',hcv⟩ := r.dv j
  exact ⟨j,he,he',by linarith,⟨hu',hcu,hc.trans_le (ENNReal.ofReal_le_ofReal hs),ha⟩,
    ⟨hv',hcv,hd.trans_le (ENNReal.ofReal_le_ofReal hs),hb⟩,by rwa [Real.dist_eq] at hh⟩

theorem joinStrong {t : ℕ → ℝ} {f g : ℕ → X → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hf : Strong g trialBubble)
    (hb : ∀ n, eLpNorm (f n - g n) 2 volume < ENNReal.ofReal (t n)) :
    Strong f trialBubble := by
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  unfold Strong at hf ⊢
  have h := he.add hf
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  change eLpNorm (f n - trialBubble) 2 volume ≤ _
  rw [← sub_add_sub_cancel (f n) (g n) trialBubble]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hb n).le le_rfl)

theorem bothAE {f g : ℕ → X → ℝ} (hf : Strong f trialBubble) (hg : Strong g trialBubble) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => f (j n) x) atTop (𝓝 (trialBubble x))) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => g (j n) x) atTop (𝓝 (trialBubble x))) := by
  have hm : TendstoInMeasure volume f atTop trialBubble :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hf
  have hn : TendstoInMeasure volume g atTop trialBubble :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hg
  obtain ⟨i,hi,ha⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨j,hj,hb⟩ := (hn.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨i ∘ j,hi.comp hj,?_,hb⟩
  filter_upwards [ha] with x hx
  exact hx.comp hj.tendsto_atTop

set_option maxHeartbeats 900000 in
theorem diag (hup : UpperInput) (h : Failure) :
    ∃ (k t e : ℕ → ℝ) (u v g : ℕ → X → ℝ),
    Tendsto t atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, 1/2 ≤ k n ∧ k n ≤ 2 ∧ 0 < t n ∧ t n ≤ 1/100 ∧ 0 < e n ∧ e n ≤ t n/256 ∧
      Close (k n) (e n) (t n) (u n) (g n) ∧ Close (k n) (e n) (t n) (v n) (g n) ∧
      ¬ normF (k n) (e n) (t n) (u n) =ᵐ[volume] normF (k n) (e n) (t n) (v n)) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (u n) x) atTop (𝓝 (trialBubble x))) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (v n) x) atTop (𝓝 (trialBubble x))) ∧
    Tendsto (fun n => (interact (k n*(e n)^2) (normF (k n) (e n) (t n) (u n))-1)/(k n*(e n)^2))
      atTop (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
  obtain ⟨z,r,hz,hs,hw,sharp⟩ := slices hup h
  choose i hp hu hh hc hd hq using fun n => (r n).pick hup sharp
  let k := fun n => (r n).k (i n)
  let t := fun n => (r n).s (i n)
  let e := fun n => (r n).e (i n)
  let u := fun n => (r n).u (i n)
  let v := fun n => (r n).v (i n)
  let q := fun n => quotient (k n) (e n) (t n) (entF (e n) (u n))
  have hk (n) : 1/2 ≤ k n := ((r n).du (i n)).1
  have hk' (n) : k n ≤ 2 := ((r n).du (i n)).2.1
  have ht' (n) : 0 < t n := (half_pos (r n).pos).trans_le ((r n).du (i n)).2.2.2.2.1
  have ht2 (n) : t n ≤ 2*(r n).t := ((r n).du (i n)).2.2.2.2.2.1
  have ht1 (n) : t n ≤ 1/100 := by linarith [ht2 n,(r n).small]
  have ht : Tendsto t atTop (𝓝 0) := by
    have h4 := hz.const_mul 4
    rw [mul_zero] at h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun n => (ht' n).le) (fun n => by linarith [ht2 n,(r n).bound])
  have he : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun n => (hp n).le)
    (fun n => (hh n).le.trans (div_le_self (ht' n).le (by norm_num)))
  have hu' : Strong (fun n => entF (e n) (u n)) trialBubble :=
    joinStrong ht hw (fun n => (hc n).2.2.1)
  have hv' : Strong (fun n => entF (e n) (v n)) trialBubble :=
    joinStrong ht hw (fun n => (hd n).2.2.1)
  obtain ⟨j,hj,hf,hg⟩ := bothAE hu' hv'
  refine ⟨k ∘ j,t ∘ j,e ∘ j,u ∘ j,v ∘ j,fun n => (r (j n)).w.f,ht.comp hj.tendsto_atTop,
    he.comp hj.tendsto_atTop,fun n => ⟨hk _,hk' _,ht' _,ht1 _,hp _,(hh _).le,hc _,hd _,
      (r (j n)).ne (i (j n))⟩,hf,hg,?_⟩
  have hlo := hs.sub hz
  have hhi := hs.add hz
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hs' : Tendsto (fun n => Real.log (q n)/(k n*(e n)^2)) atTop
      (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
    · intro n
      exact sub_le_comm.mp (by linarith only [(abs_lt.mp (hq n)).1] : S (z n) -
        Real.log (q n)/(k n*(e n)^2) ≤ z n)
    · intro n
      exact (sub_le_iff_le_add'.mp (abs_lt.mp (hq n)).2.le)
  have hp' (n : ℕ) : 0 < q n := density_positive (hk n) (hk' n) (hp n) (hu n) (ht' n) (hc n).1 0
  have hi (n : ℕ) : interact (k n*(e n)^2) (normF (k n) (e n) (t n) (u n)) = q n := by
    have hgu := ground (hk n) (hk' n) (hp n) (hu n) (ht' n) (hc n).1
    rw [(norm_moments (hk n) (hk' n) (hp n) (hu n) (ht' n) hgu).2.2.2]
    unfold q entF
    rw [density_quotient (hk n) (hk' n) (hp n) (hu n) (ht' n) (hc n).1]
    simp
  have hα (n) : 0 < k n*(e n)^2 := mul_pos (by linarith [hk n]) (pow_pos (hp n) _)
  have hα0 : Tendsto (fun n => k n*(e n)^2) atTop (𝓝 0) := by
    have hm := (he.pow 2).const_mul 2
    norm_num at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun n => (hα n).le) (fun n => mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg _))
  refine ((priceLimit hα hα0 hp' hs').comp hj.tendsto_atTop).congr (fun n => ?_)
  simp only [Function.comp_apply,hi]

end TF081
