import Conjectures.Tfc.Tf080.LimitSeq

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF080

def Close (e t : ℝ) (u : X → ℝ) (g : X → ℝ) : Prop :=
  tuple e t u ∧ TF082.centered (fun x => u (0+x)) ∧
  eLpNorm (entF e u - g) 2 volume < ENNReal.ofReal t ∧
  Real.log (den e t (entF e u)) / e^2 < t * loss

theorem Slice.pick {t : ℝ} (r : Slice t) (sharp : RadialSharp) :
    ∃ j, 0 < r.e j ∧ r.e j < 1 ∧ r.e j < t / 64 ∧
      Close (r.e j) t (r.u j) r.w.f ∧ Close (r.e j) t (r.v j) r.w.f ∧
      |Real.log (quotient (r.e j) t (entF (r.e j) (r.u j))) / (r.e j)^2 - S t| < t := by
  have h1 := denEventually sharp r.pos r.small r.he r.du
  have h2 := denEventually sharp r.pos r.small r.he r.dv
  have hu := Tendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr r.pos) r.su
  have hv := Tendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr r.pos) r.sv
  have hq := Metric.tendsto_nhds.mp r.scale t r.pos
  obtain ⟨j,hj,ha,hb,hc,hd,hh⟩ := ((r.he.eventually_lt_const (div_pos r.pos (by norm_num : (0:ℝ)<64))).and
    (h1.and (h2.and (hu.and (hv.and hq))))).exists
  exact ⟨j,(r.du j).1,(r.du j).2.1,hj,
    ⟨(r.du j).2.2.2.2.1,(r.du j).2.2.2.2.2,hc,ha⟩,
    ⟨(r.dv j).2.2.2.2.1,(r.dv j).2.2.2.2.2,hd,hb⟩,by rwa [Real.dist_eq] at hh⟩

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

theorem diag (h : Failure) :
    ∃ (t e : ℕ → ℝ) (u v g : ℕ → X → ℝ),
    Tendsto t atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, 0 < t n ∧ t n ≤ 1 ∧ 0 < e n ∧ e n ≤ t n/64 ∧
      Close (e n) (t n) (u n) (g n) ∧ Close (e n) (t n) (v n) (g n) ∧
      ¬ normF (e n) (t n) (u n) =ᵐ[volume] normF (e n) (t n) (v n)) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (u n) x) atTop (𝓝 (trialBubble x))) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (v n) x) atTop (𝓝 (trialBubble x))) ∧
    Tendsto (fun n => (interact ((e n)^2) (normF (e n) (t n) (u n))-1)/(e n)^2)
      atTop (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
  obtain ⟨t,r,ht,hs,hw,sharp⟩ := slices h
  choose i hp hu hh hc hd hq using fun n => (r n).pick sharp
  let e := fun n => (r n).e (i n)
  let u := fun n => (r n).u (i n)
  let v := fun n => (r n).v (i n)
  let q := fun n => quotient (e n) (t n) (entF (e n) (u n))
  have he : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun n => (hp n).le) (fun n => (hh n).le.trans (div_le_self (r n).pos.le (by norm_num)))
  have hu' : Strong (fun n => entF (e n) (u n)) trialBubble :=
    joinStrong ht hw (fun n => (hc n).2.2.1)
  have hv' : Strong (fun n => entF (e n) (v n)) trialBubble :=
    joinStrong ht hw (fun n => (hd n).2.2.1)
  obtain ⟨j,hj,hf,hg⟩ := bothAE hu' hv'
  refine ⟨t ∘ j,e ∘ j,u ∘ j,v ∘ j,fun n => (r (j n)).w.f,ht.comp hj.tendsto_atTop,
    he.comp hj.tendsto_atTop,fun n => ⟨(r _).pos,(r _).small,hp _,(hh _).le,hc _,hd _,(r _).ne _⟩,
    hf,hg,?_⟩
  have hlo := hs.sub ht
  have hhi := hs.add ht
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hs' : Tendsto (fun n => Real.log (q n)/(e n)^2) atTop
      (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
    · intro n
      exact sub_le_comm.mp (by linarith only [(abs_lt.mp (hq n)).1] : S (t n) -
        Real.log (q n)/(e n)^2 ≤ t n)
    · intro n
      exact (sub_le_iff_le_add'.mp (abs_lt.mp (hq n)).2.le)
  have hp' (n : ℕ) : 0 < q n := profile_positive (r n).pos (r n).du (i n)
  have hi (n : ℕ) : interact ((e n)^2) (normF (e n) (t n) (u n)) = q n := by
    have a := (r n).pos
    rw [(norm_moments (hp n) (hu n) a (ground (hp n) (hu n) a (hc n).1)).2.2.2]
    unfold q entF
    rw [density_quotient (hp n) (hu n) a (hc n).1]
    simp
  refine ((priceLimit hp he hp' hs').comp hj.tendsto_atTop).congr (fun n => ?_)
  simp only [Function.comp_apply,hi]
  rfl

end TF080
