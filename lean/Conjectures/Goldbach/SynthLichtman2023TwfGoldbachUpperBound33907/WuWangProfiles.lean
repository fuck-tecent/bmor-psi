import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangWeights
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangSpectral

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveS2SecondCutoffBaseLower/Profiles.lean at acd786e73c02e7cfeba4e7cda998230a839c7413.
Rebased on the common S1 lemmas for the switched and unswitched sums.
The repeated modules of the other Wang packages are avoided, and the
wider spectral ranges have their own namespaces.
-/

section

/-! Lower sieve adaptation of WangS3.Geometry (bgeo.Basic, bgeo.Repair).
Write Q,W,T,U for the four masses. With m=0, ordinary Packed asks for
  Q ≤ ν − .000135, U+T/2 ≤ .08305, W+T/2 ≤ max(0,.49997−ν).
The greedy step succeeds for previous mass p and new digit x whenever
p + 2.5x ≤ .582885. Only the other cases at odd lengths need attention.
The S3 lemma repair_with_slack takes an ordinary packing of that previous
initial segment, p+2x ≤ .5825, x ≤ .0786 and a bundle of mass b satisfying
  b ≤ .0019 + 6(.5825−p−2x), p+x+2.5b ≤ .582885.
It packs the whole row with a possible extension of the U+T/2 cap to
.12400 if W+T+U ≤ .582635−ν and U+T/2+2(p+x+b)−1+1.5(ν−Q) ≤ .24882.
The following comparison reserves .00001 for the small-prime weight. -/
noncomputable section
namespace WangS2.Repair
open WangS3.Geometry
open WangS1.Split (acc term term_eq term_fin term_out acc_succ acc_zero
  mass_append mass_cons mass_nil)
open Goldbach.Dyadic2k.HighModulus (hbSplit)

theorem flexible_wide {ν : ℝ} {β : Type*} {v : β → ℝ} {xs : List β}
    (hv : ∀ j, 0 ≤ v j) (hν : ν ≤ 1/2)
    (hs : WangS1.Split.mass v xs ≤ 58249/100000)
    (hf : Flexible v xs 0 ν) : Bins.Packed Bins.wideGate v xs ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hu⟩ := hf
  have hsum : WangS1.Split.mass v xs = WangS1.Split.mass v q +
      (WangS1.Split.mass v w + (WangS1.Split.mass v t + WangS1.Split.mass v u)) := by
    have h : WangS1.Split.mass v xs = WangS1.Split.mass v (q ++ (w ++ (t ++ u))) :=
      (hp.map v).sum_eq
    simpa only [mass_append] using h
  have hspan : 58305/100000 - ν ≤ WangS7.span ν := by
    unfold WangS7.span WangS7.limit hbSplit
    split <;> linarith
  have hpos (l : List β) : 0 ≤ WangS1.Split.mass v l := by
    induction l with
    | nil => simp
    | cons j l ih => rw [mass_cons]; exact add_nonneg (hv j) ih
  refine ⟨q,w,t,u,by simpa only [List.append_assoc] using hp,?_,?_,?_,?_,?_⟩
  · unfold hbSplit
    split <;> linarith only [hq]
  · rcases hu with h | ⟨_,h,_⟩
    · rcases le_max_iff.mp hc with hc | hc <;> linarith only [h,hν,hc,hspan]
    linarith only [h,hspan]
  · rcases le_max_iff.mp hc with hc | hc
    · exact Or.inr ⟨by linarith only [hc,hpos t,hpos w],by linarith only [hc,hpos t,hpos w]⟩
    exact Or.inl (by linarith only [hc])
  · rcases hu with h | ⟨h,_,he⟩
    · exact Or.inl h
    exact Or.inr ⟨h,by linarith only [he,hsum]⟩
  linarith only [hs,hsum]


end WangS2.Repair
end
end
