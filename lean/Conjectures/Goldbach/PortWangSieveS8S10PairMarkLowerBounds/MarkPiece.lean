import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkProfile
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkSupport

/-! A high-modulus marked box, with the admissibility test attached to the cell.
Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkCombine
(goldbach-proofs, Apache-2.0). -/
open Finset
open WangS1.Split (Bounded Length cost)
namespace PM.Mark

theorem piece {c : Cell} {r k D J : ℕ} {s t ν : ℝ} {A B P : Finset ℕ} {seed : ArithmeticFunction ℂ}
    (f : Data c k D s t A B P) (hd : CanPack c) (hk : (r+4)*100000 ≤ k)
    (hJ : r+3 ≤ J) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ Wang2.Sort.boxes c.pass false k D r P)
    (hf : 0.495 ≤ s + t + ∑ i, Wang2.Sort.tagWeight k (j i)) :
    BB.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * BB.Mark.count A B P j D (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,hsq,hc⟩ := BB.Mark.fourier f.f j
    (fun p hp => (f.left p hp).1) (fun p hp => (f.right p hp).1) f.ab f.ap f.bp
  obtain ⟨l,b,d,he,hz⟩ := profile f hd hk hν hν' hj hf
  exact (BB.Pack.box_expansion w g hk hJ he hz hs hl (support f (by omega) j)
    hg hsq hc).transfer hw (fun _ => rfl)

end PM.Mark
