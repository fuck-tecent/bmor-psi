import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CanPack
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkCombine

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkCombine, Apache-2.0.
Account for the change of normalization of the two mark exponents
between the stopping test and the dyadic factorization. -/

open Finset
open WangS1.Split (mass acc)
noncomputable section
open BB.Mark (labels)
namespace PM.Mark
variable {c : Cell}

variable {r : ℕ} {s t ν δ : ℝ}

open private BB.Mark.total BB.Mark.labels_le from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkCombine

theorem limits_adjust (hd : CanPack c) (x : Fin r → ℝ) (hδ : 0 ≤ δ) (hmδ : δ ≤ 0.00001)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : c.s ≤ s) (hS : s ≤ c.S + 0.000001) (ht : c.t ≤ t) (hT : t ≤ c.T + 0.000001)
    (hst : s ≤ t)
    (hp : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ 0.09001)
    (hm : Antitone x)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc x (List.finRange r) i.val + 3 * x i ≤ c.R)
    (hg : ∀ i : Fin r, Even (i.val + 1) → c.pass ((Iic i).val.map x))
    (htotal : 0.495 ≤ s + t + ∑ i, x i) :
    let v := labels (s-δ) (t-δ) x
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      BB.Pack.Limits ν (mass v l) (mass v w) (mass v d) := by
  let u := labels s t x
  have hz : u 0 = s := by simp [u,labels]
  have ho : u 1 = t := by
    have h1 : (0 : Fin (r+1)).succ = 1 := by ext; simp
    rw [← h1]
    simp [u,labels]
  have hu : (fun j : Fin r => u j.succ.succ) = x := by funext; simp [u,labels]
  obtain ⟨l,w,d,hperm,hl,hr,hd,hx⟩ := hd u ν hlo hhi
    (by rwa [hz]) (by rwa [hz]) (by rwa [ho]) (by rwa [ho]) (by rwa [hz,ho]) (by simpa [u,labels] using hp)
    (by simpa [u,labels] using hc) (by rwa [hu])
    (by simpa [hu,u,labels] using hcube)
    (by rwa [hu]) (by rwa [show u = labels s t x from rfl,BB.Mark.total])
  intro v
  have h1 : mass v l ≤ mass u l := BB.Mark.labels_le hδ x l
  have h2 : mass v w ≤ mass u w := BB.Mark.labels_le hδ x w
  have h3 : mass v d ≤ mass u d := BB.Mark.labels_le hδ x d
  have h4 : mass u (List.finRange (r+2)) = mass v (List.finRange (r+2)) + 2 * δ := by
    rw [show u = labels s t x from rfl,show v = labels (s-δ) (t-δ) x from rfl,BB.Mark.total,BB.Mark.total]
    ring
  rw [Alloc.perm_mass hperm u,Alloc.perm_mass hperm v] at h4
  simp only [WangS1.Split.mass_append] at h4
  exact ⟨l,w,d,hperm,⟨by linarith,by linarith,by linarith,by linarith⟩⟩

end PM.Mark
end
