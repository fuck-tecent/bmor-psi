import Conjectures.Tfc.Tf081.LimitDiag
import Conjectures.Tfc.Tf081.Gauge
import Conjectures.Tfc.Tf081.Dilate

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF081

private lemma gaugeCost {k e t : ℝ} {u g : X → ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Close k e t u g) :
    TF082.centered (entF e u) ∧
    1-area (normF k e t u) ≤ 12*loss*t*e^2 ∧
    ∃ a b : ℝ, normF k e t u = (fun x => Real.exp a * entF e u (Real.exp b • x)) ∧
      |a| ≤ 12*loss*e ∧ |b| ≤ 12*loss*e := by
  have hd : data t t (fun _ => k) (fun _ => e) (fun _ => t) (fun _ => u) (fun _ => 0) :=
    fun _ => ⟨hk,hk',he,he',le_rfl,le_rfl,h.1,h.2.1⟩
  obtain ⟨a,b,hg,h₁,h₂,hA⟩ := gauge hk hk' he he' ht h.1 h.2.1
  obtain ⟨hf,hc,hn,hp⟩ := profile_regular ht hd 0
  obtain ⟨hl,hr,hb⟩ := lossSmall hk hk' he he' ht ht' hf (caps_of_powers he (by linarith) ht hn hp) h.2.2.2
  obtain ⟨ha,hb',hs⟩ := lossEstimate he (by linarith) ht ht' hl hr hb h₁ h₂
  exact ⟨hc,by rwa [hA],a,b,hg,ha,hb'⟩

private lemma smallExp {e a : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ n, |a n| ≤ 12*loss*e n) :
    Tendsto (fun n => Real.exp (a n)) atTop (𝓝 1) := by
  have hh := he.const_mul (12*loss)
  rw [mul_zero] at hh
  have h' := hh.neg
  rw [neg_zero] at h'
  have h : Tendsto a atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le h' hh
    (fun n => (abs_le.mp (ha n)).1) (fun n => (abs_le.mp (ha n)).2)
  simpa only [Real.exp_zero] using h.rexp

private lemma oneLimit {k e t : ℕ → ℝ} {u g : ℕ → X → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, 1/2 ≤ k n ∧ k n ≤ 2 ∧ 0 < t n ∧ t n ≤ 1/100 ∧ 0 < e n ∧ e n ≤ t n/256 ∧ Close (k n) (e n) (t n) (u n) (g n))
    (h : ∀ᵐ x ∂volume, Tendsto (fun n => entF (e n) (u n) x) atTop (𝓝 (trialBubble x))) :
    (∀ n, 1-area (normF (k n) (e n) (t n) (u n)) ≤ 12*loss*t n*(e n)^2) ∧
    ∀ᵐ x ∂volume, Tendsto (fun n => normF (k n) (e n) (t n) (u n) x) atTop (𝓝 (trialBubble x)) := by
  have hp (n : ℕ) := gaugeCost (hs n).1 (hs n).2.1 (hs n).2.2.2.2.1
    (by linarith only [(hs n).2.2.2.2.2.1,(hs n).2.2.2.1]) (hs n).2.2.1
    (by linarith only [(hs n).2.2.2.1]) (hs n).2.2.2.2.2.2
  choose a b hg ha hb using fun n => (hp n).2.2
  refine ⟨fun n => (hp n).2.1,?_⟩
  have h' := ae_dilate (f := fun n => entF (e n) (u n))
    (fun n => (hp n).1) h (smallExp he ha) (smallExp he hb)
  filter_upwards [h'] with x hx
  exact hx.congr fun n => congrFun (hg n).symm x

theorem doubleLimit (hup : UpperInput) (h : Failure) :
    ∃ (k t e : ℕ → ℝ) (u v : ℕ → X → ℝ),
    Tendsto t atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, 1/2 ≤ k n ∧ k n ≤ 2 ∧ 0 < t n ∧ t n ≤ 1/100 ∧ 0 < e n ∧ e n ≤ t n/256 ∧
      tuple (k n) (e n) (t n) (u n) ∧ TF082.centered (fun x => u n (0+x)) ∧
      tuple (k n) (e n) (t n) (v n) ∧ TF082.centered (fun x => v n (0+x)) ∧
      (¬ normF (k n) (e n) (t n) (u n) =ᵐ[volume] normF (k n) (e n) (t n) (v n)) ∧
      1-area (normF (k n) (e n) (t n) (u n)) ≤ 12*loss*t n*(e n)^2 ∧
      1-area (normF (k n) (e n) (t n) (v n)) ≤ 12*loss*t n*(e n)^2) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => normF (k n) (e n) (t n) (u n) x) atTop (𝓝 (trialBubble x))) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => normF (k n) (e n) (t n) (v n) x) atTop (𝓝 (trialBubble x))) ∧
    Tendsto (fun n => (interact (k n*(e n)^2) (normF (k n) (e n) (t n) (u n))-1)/(k n*(e n)^2))
      atTop (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) := by
  obtain ⟨k,t,e,u,v,g,ht,he,hh,ha,hb,hq⟩ := diag hup h
  obtain ⟨hu,hu'⟩ := oneLimit (k := k) (t := t) (g := g) he (fun n => by
    obtain ⟨a,b,c,d,m,j,f,_,_⟩ := hh n
    exact ⟨a,b,c,d,m,j,f⟩) ha
  obtain ⟨hv,hv'⟩ := oneLimit (k := k) (t := t) (g := g) he (fun n => by
    obtain ⟨a,b,c,d,m,j,_,f,_⟩ := hh n
    exact ⟨a,b,c,d,m,j,f⟩) hb
  refine ⟨k,t,e,u,v,ht,he,?_,hu',hv',hq⟩
  intro n
  obtain ⟨a,b,c,d,m,j,f,g',hne⟩ := hh n
  exact ⟨a,b,c,d,m,j,f.1,f.2.1,g'.1,g'.2.1,hne,hu n,hv n⟩

end TF081
