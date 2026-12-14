import Conjectures.Tfc.Tf080.LimitLoss
import Conjectures.Tfc.Tf080.NormBase

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF080

def Failure : Prop := ∀ T : ℝ, 0 < T →
  ∃ (t : ℝ) (e : ℕ → ℝ) (u v : ℕ → X → ℝ),
  0 < t ∧ t < T ∧ Tendsto e atTop (𝓝 0) ∧ data t t e (fun _ => t) u (fun _ => 0) ∧
  data t t e (fun _ => t) v (fun _ => 0) ∧
  ∀ n, ¬ normF (e n) t (u n) =ᵐ[volume] normF (e n) t (v n)

def entF (e : ℝ) (u : X → ℝ) := density (2/(2-e)) u 0

structure Slice (t : ℝ) where
  e : ℕ → ℝ
  u : ℕ → X → ℝ
  v : ℕ → X → ℝ
  w : TF085.Winner t
  pos : 0 < t
  small : t ≤ 1
  he : Tendsto e atTop (𝓝 0)
  du : data t t e (fun _ => t) u (fun _ => 0)
  dv : data t t e (fun _ => t) v (fun _ => 0)
  ne : ∀ n, ¬ normF (e n) t (u n) =ᵐ[volume] normF (e n) t (v n)
  su : Strong (fun n => entF (e n) (u n)) w.f
  sv : Strong (fun n => entF (e n) (v n)) w.f
  valS : S t = F t w.f
  scale : Tendsto (fun n => Real.log (quotient (e n) t (entF (e n) (u n))) / (e n)^2)
    atTop (𝓝 (S t))

theorem slices (h : Failure) : ∃ (t : ℕ → ℝ) (r : ∀ n, Slice (t n)),
    Tendsto t atTop (𝓝 0) ∧ Tendsto (fun n => S (t n)) atTop
      (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) ∧
    Strong (fun n => (r n).w.f) trialBubble ∧ RadialSharp := by
  obtain ⟨b,hb,huniq⟩ := TF085.unique
  choose t e u v ht ht' he du dv ne using fun n : ℕ =>
    h (min b (1/((n:ℝ)+1))) (by positivity)
  have ht1 (n : ℕ) : t n ≤ 1 :=
    ((lt_min_iff.mp (ht' n)).2.le.trans (div_le_self zero_le_one (by simp)))
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ht n).le)
    (fun n => (lt_min_iff.mp (ht' n)).2.le)
  have ha (n : ℕ) : Nonempty (Slice (t n)) := by
    obtain ⟨hq,i,f,hi,hf,hval⟩ := limitFixed (ht n) (he n) (du n) id strictMono_id
    obtain ⟨_,j,g,hj,hg,_⟩ := limitFixed (ht n) (he n) (dv n) i hi
    have heq := huniq _ (ht n) (lt_min_iff.mp (ht' n)).1 g f
    have hk := (hi.comp hj).tendsto_atTop
    refine ⟨⟨e n ∘ i ∘ j,u n ∘ i ∘ j,v n ∘ i ∘ j,f,ht n,ht1 n,(he n).comp hk,
      fun m => du n (i (j m)), fun m => dv n (i (j m)),fun m => ne n (i (j m)),
      Tendsto.comp hf hj.tendsto_atTop,?_,hval,hq.comp hk⟩⟩
    refine Tendsto.congr (f₁ := fun m => eLpNorm (fun x => profile (e n) (v n) (fun _ => 0)
      (i (j m)) x - g.f x) 2 volume) (fun m => eLpNorm_congr_ae ?_) hg
    exact heq.mono fun x hx => congrArg (fun z => entF (e n (i (j m))) (v n (i (j m))) x - z) hx
  let r := fun n => Classical.choice (ha n)
  have hu (n : ℕ) := And.intro (ht n) (ht1 n)
  obtain ⟨hs,k,hk,hk'⟩ := winnerLimit hu hl (fun n => (r n).w) (fun n => (r n).valS)
  exact ⟨t ∘ k,fun n => r (k n),hl.comp hk.tendsto_atTop,hs.comp hk.tendsto_atTop,hk',
    TF085.pairSharp hu hl (fun n => (r n).w.valid) (fun n => (r n).w.max)
      (fun n => ⟨(r n).w.r,(r n).w.rep⟩)⟩
end TF080
