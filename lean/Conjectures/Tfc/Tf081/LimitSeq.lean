import Conjectures.Tfc.Tf081.Failure
import Conjectures.Tfc.Tf081.LimitLoss

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF081

def entF (e : ℝ) (u : X → ℝ) := density (2/(2-e)) u 0

structure Slice (z : ℝ) where
  t : ℝ
  r : ℝ
  k : ℕ → ℝ
  e : ℕ → ℝ
  s : ℕ → ℝ
  u : ℕ → X → ℝ
  v : ℕ → X → ℝ
  w : TF085.Winner z
  pos : 0 < t
  small : t ≤ 1/200
  bound : t ≤ 2*z
  hk : Tendsto k atTop (𝓝 r)
  hs : Tendsto s atTop (𝓝 t)
  he : Tendsto e atTop (𝓝 0)
  du : data (t/2) (2*t) k e s u (fun _ => 0)
  dv : data (t/2) (2*t) k e s v (fun _ => 0)
  ne : ∀ n, ¬ normF (k n) (e n) (s n) (u n) =ᵐ[volume] normF (k n) (e n) (s n) (v n)
  su : Strong (fun n => entF (e n) (u n)) w.f
  sv : Strong (fun n => entF (e n) (v n)) w.f
  valS : S z = F z w.f
  scale : Tendsto (scaled k e s u (fun _ => 0)) atTop (𝓝 (S z))

set_option maxHeartbeats 800000 in
theorem slices (hup : UpperInput) (h : Failure) : ∃ (z : ℕ → ℝ) (p : ∀ n, Slice (z n)),
    Tendsto z atTop (𝓝 0) ∧ Tendsto (fun n => S (z n)) atTop
      (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) ∧
    Strong (fun n => (p n).w.f) trialBubble ∧ RadialSharp := by
  obtain ⟨b,hb,huniq⟩ := TF085.unique
  choose t r k e s u v ht ht' hr hr' hk hs he du dv ne using fun n : ℕ =>
    h (min (min (b/2) (1/200)) ((1/((n:ℝ)+1))/2)) (by positivity)
  let z := fun n => t n / r n
  have hr0 (n : ℕ) : 0 < r n := by linarith [hr n]
  have hz (n : ℕ) : 0 < z n := div_pos (ht n) (hr0 n)
  have hz' (n : ℕ) : z n ≤ 2*t n := by
    apply (div_le_iff₀ (hr0 n)).2
    nlinarith [ht n,hr n]
  have ht1 (n : ℕ) : t n ≤ 1/200 := (lt_min_iff.mp (lt_min_iff.mp (ht' n)).1).2.le
  have hz1 (n : ℕ) : z n ≤ 1 := by linarith [hz' n,ht1 n]
  have hl : Tendsto z atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hz n).le)
    (fun n => by linarith only [hz' n,(lt_min_iff.mp (ht' n)).2])
  have ha (n : ℕ) : Nonempty (Slice (z n)) := by
    have ha := half_pos (ht n)
    obtain ⟨hq,i,f,hi,hf,hval⟩ := limitFixed hup ha (hk n) (he n) (hs n) (du n) id strictMono_id
    obtain ⟨_,j,g,hj,hg,_⟩ := limitFixed hup ha (hk n) (he n) (hs n) (dv n) i hi
    have heq := huniq (z n) (hz n)
      (by linarith [hz' n,(lt_min_iff.mp (lt_min_iff.mp (ht' n)).1).1]) g f
    have hj' := (hi.comp hj).tendsto_atTop
    have hbnd : t n ≤ 2*z n := by
      unfold z
      rw [← mul_div_assoc,le_div_iff₀ (hr0 n)]
      nlinarith [ht n,hr' n]
    refine ⟨⟨t n,r n,k n ∘ i ∘ j,e n ∘ i ∘ j,s n ∘ i ∘ j,u n ∘ i ∘ j,v n ∘ i ∘ j,
      f,ht n,ht1 n,hbnd,(hk n).comp hj',(hs n).comp hj',(he n).comp hj',
      fun m => du n (i (j m)), fun m => dv n (i (j m)),fun m => ne n (i (j m)),
      Tendsto.comp hf hj.tendsto_atTop,?_,hval,hq.comp hj'⟩⟩
    refine Tendsto.congr (f₁ := fun m => eLpNorm (fun x => profile (e n) (v n) (fun _ => 0)
      (i (j m)) x - g.f x) 2 volume) (fun m => eLpNorm_congr_ae ?_) hg
    exact heq.mono fun x hx => congrArg (fun w => entF (e n (i (j m))) (v n (i (j m))) x - w) hx
  let p := fun n => Classical.choice (ha n)
  have hu (n : ℕ) := And.intro (hz n) (hz1 n)
  obtain ⟨hS,l,hL,hL'⟩ := winnerLimit hu hl (fun n => (p n).w) (fun n => (p n).valS)
  exact ⟨z ∘ l,fun n => p (l n),hl.comp hL.tendsto_atTop,hS.comp hL.tendsto_atTop,hL',
    TF085.pairSharp hu hl (fun n => (p n).w.valid) (fun n => (p n).w.max)
      (fun n => ⟨(p n).w.r,(p n).w.rep⟩)⟩
end TF081
