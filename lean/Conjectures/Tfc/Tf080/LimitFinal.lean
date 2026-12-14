import Conjectures.Tfc.Tf080.LimitDiag
import Conjectures.Tfc.Tf080.Gauge
import Conjectures.Tfc.Tf080.Dilate

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF080

private lemma gaugeCost {e t : ℝ} {u g : X → ℝ} (he : 0 < e) (he' : e < 1)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Close e t u g) :
    TF082.centered (entF e u) ∧
    1-area (normF e t u) ≤ 6*loss*t*e^2 ∧
    ∃ a b : ℝ, normF e t u = (fun x => Real.exp a * entF e u (Real.exp b • x)) ∧
      |a| ≤ 6*loss*e ∧ |b| ≤ 6*loss*e := by
  have hd : data t t (fun _ => e) (fun _ => t) (fun _ => u) (fun _ => 0) :=
    fun _ => ⟨he,he',le_rfl,le_rfl,h.1,h.2.1⟩
  obtain ⟨a,b,hg,h₁,h₂,hA⟩ := gauge he he' ht h.1 h.2.1
  obtain ⟨hf,hc,_⟩ := profile_regular ht hd 0
  obtain ⟨hl,hr,hb⟩ := lossSmall he he' ht ht' hf (profile_caps ht hd 0) h.2.2.2
  obtain ⟨ha,hb',hs⟩ := lossEstimate he he' ht ht' hl hr hb h₁ h₂
  exact ⟨hc,by rwa [hA],a,b,hg,ha,hb'⟩

private lemma smallExp {e a : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ n, |a n| ≤ 6*loss*e n) :
    Tendsto (fun n => Real.exp (a n)) atTop (𝓝 1) := by
  have hh := he.const_mul (6*loss)
  rw [mul_zero] at hh
  have h' := hh.neg
  rw [neg_zero] at h'
  have h : Tendsto a atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le h' hh
    (fun n => (abs_le.mp (ha n)).1) (fun n => (abs_le.mp (ha n)).2)
  simpa only [Real.exp_zero] using h.rexp

private lemma oneLimit {e t : ℕ → ℝ} {u g : ℕ → X → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, 0 < t n ∧ t n ≤ 1 ∧ 0 < e n ∧ e n < 1 ∧ Close (e n) (t n) (u n) (g n))
    (h : ∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (u n) x) atTop (𝓝 (trialBubble x))) :
    (∀ n, 1-area (normF (e n) (t n) (u n)) ≤ 6*loss*t n*(e n)^2) ∧
    ∀ᵐ x ∂volume, Tendsto (fun n => normF (e n) (t n) (u n) x) atTop (𝓝 (trialBubble x)) := by
  have hp (n : ℕ) := gaugeCost (hs n).2.2.1 (hs n).2.2.2.1 (hs n).1 (hs n).2.1 (hs n).2.2.2.2
  choose a b hg ha hb using fun n => (hp n).2.2
  refine ⟨fun n => (hp n).2.1,?_⟩
  have h' := ae_dilate (f := fun n => entF (e n) (u n))
    (fun n => (hp n).1) h (smallExp he ha) (smallExp he hb)
  filter_upwards [h'] with x hx
  exact hx.congr fun n => congrFun (hg n).symm x

theorem doubleLimit (h : Failure) :
    ∃ (t e : ℕ → ℝ) (u v : ℕ → X → ℝ),
    Tendsto t atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, 0 < t n ∧ t n ≤ 1/100 ∧ 0 < e n ∧ e n ≤ t n/64 ∧
      tuple (e n) (t n) (u n) ∧ TF082.centered (fun x => u n (0+x)) ∧
      tuple (e n) (t n) (v n) ∧ TF082.centered (fun x => v n (0+x)) ∧
      (¬ normF (e n) (t n) (u n) =ᵐ[volume] normF (e n) (t n) (v n)) ∧
      1-area (normF (e n) (t n) (u n)) ≤ 6*loss*t n*(e n)^2 ∧
      1-area (normF (e n) (t n) (v n)) ≤ 6*loss*t n*(e n)^2) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => normF (e n) (t n) (u n) x) atTop (𝓝 (trialBubble x))) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => normF (e n) (t n) (v n) x) atTop (𝓝 (trialBubble x))) ∧
    Tendsto (fun n => (interact ((e n)^2) (normF (e n) (t n) (u n))-1)/(e n)^2)
      atTop (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
  obtain ⟨t,e,u,v,g,ht,he,hh,ha,hb,hq⟩ := diag h
  have he1 (n : ℕ) : e n < 1 := by linarith only [(hh n).2.1,(hh n).2.2.2.1]
  obtain ⟨hu,hu'⟩ := oneLimit (t := t) (g := g) he (fun n =>
    ⟨(hh n).1,(hh n).2.1,(hh n).2.2.1,he1 n,(hh n).2.2.2.2.1⟩) ha
  obtain ⟨hv,hv'⟩ := oneLimit (t := t) (g := g) he (fun n =>
    ⟨(hh n).1,(hh n).2.1,(hh n).2.2.1,he1 n,(hh n).2.2.2.2.2.1⟩) hb
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/100))
  let i := fun n : ℕ => n+m
  have hi : Tendsto i atTop atTop := (show StrictMono i from fun a b h => Nat.add_lt_add_right h m).tendsto_atTop
  refine ⟨t ∘ i,e ∘ i,u ∘ i,v ∘ i,ht.comp hi,he.comp hi,?_,?_,?_,hq.comp hi⟩
  · intro n
    obtain ⟨a,_,c,d,f,j,k⟩ := hh (i n)
    exact ⟨a,(hm _ (Nat.le_add_left m n)).le,c,d,f.1,f.2.1,j.1,j.2.1,k,hu _,hv _⟩
  · filter_upwards [hu'] with x hx using hx.comp hi
  · filter_upwards [hv'] with x hx using hx.comp hi
end TF080
