import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.AllocFin

/-! Common exponent interface for cells using the double transform. -/

namespace PM
open WangS1.Split

def CanPack (c : Cell) : Prop :=
  ∀ {r : ℕ} (v : Fin (r+2) → ℝ) (ν : ℝ)
    (_hlo : 0.024 ≤ ν) (_hhi : ν ≤ 0.4045)
    (_hs : c.s ≤ v 0) (_hS : v 0 ≤ c.S + 0.000001)
    (_ht : c.t ≤ v 1) (_hT : v 1 ≤ c.T + 0.000001) (_hst : v 0 ≤ v 1)
    (_hp : ∀ i : Fin r, 0 ≤ v i.succ.succ)
    (_hcap : ∀ i : Fin r, v i.succ.succ ≤ 0.09001)
    (_hm : Antitone fun i : Fin r => v i.succ.succ)
    (_hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i.val + 3 * v i.succ.succ ≤
        c.R)
    (_hg : ∀ i : Fin r, Even (i.val + 1) →
      c.pass ((Finset.Iic i).val.map (fun j => v j.succ.succ)))
    (_htotal : 0.495 ≤ mass v (List.finRange (r+2))),
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24691

theorem CanPack.of_double {c : Cell} (hc : c.Valid) (hd : c.Double) : CanPack c :=
  fun {_} => Alloc.allocate_fin hc hd

end PM
