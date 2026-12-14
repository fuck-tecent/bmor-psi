import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.ACExtraAlloc
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.ACSpec
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CanPack

/-! Finite label indexing for the adaptive AC allocation.
Adapted from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/AllocFin.lean. -/

namespace PM.Extra
open WangS1.Split

theorem allocate_fin {r : ℕ} {c : Cell} (hc : c.Valid) (hd : c.Extra) (v : Fin (r+2) → ℝ) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : c.s ≤ v 0) (hS : v 0 ≤ c.S + 0.000001)
    (ht : c.t ≤ v 1) (hT : v 1 ≤ c.T + 0.000001) (_hst : v 0 ≤ v 1)
    (hp : ∀ i : Fin r, 0 ≤ v i.succ.succ)
    (hcap : ∀ i : Fin r, v i.succ.succ ≤ 0.09001)
    (hm : Antitone fun i : Fin r => v i.succ.succ)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i.val + 3 * v i.succ.succ ≤
        c.R)
    (_hg : ∀ i : Fin r, Even (i.val + 1) →
      c.pass ((Finset.Iic i).val.map (fun j => v j.succ.succ)))
    (htotal : 0.495 ≤ mass v (List.finRange (r+2))) :
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24691 := by
  let xs := (List.finRange r).map (fun i : Fin r => i.succ.succ)
  have he : List.finRange (r+2) = 0 :: 1 :: xs := by
    rw [List.finRange_succ, List.finRange_succ,List.map_cons,List.map_map]
    have h1 : (0 : Fin (r+1)).succ = 1 := by ext; simp
    rw [h1]
    rfl
  have hx : xs.length = r := by simp [xs]
  have heq (i : ℕ) (hi : i < r) :
      term v xs i = v (⟨i,hi⟩ : Fin r).succ.succ := by
    rw [term_eq (by omega)]
    simp [xs]
  have hpos (i : ℕ) : 0 ≤ term v xs i := by
    by_cases hi : i < r
    · rw [heq i hi]
      exact hp _
    rw [term_nil (by omega)]
  rw [he] at htotal ⊢
  have hu : c.R ≤ c.H - v 0 - v 1 := by unfold Cell.R; linarith
  have hg₀ := hc.dpos
  unfold Cell.d at hg₀
  refine allocate_sharp (H:=c.H) v 0 1 xs ν hlo hhi
    ⟨hc.hlo,hc.hhi,by linarith [hc.slo],by linarith [hc.shi],
      by linarith [hd.lo],by linarith [hc.thi],by linarith,by linarith [hd.slope],
      by linarith [hd.head],?_,hpos,?_,?_,?_⟩ htotal
  · rcases hd.split with h|⟨h₃,h₇⟩
    · left; linarith
    · right; constructor <;> linarith
  · intro i
    by_cases hi : i < r
    · rw [heq i hi]
      exact hcap _
    rw [term_nil (by omega)]
    norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [heq j hj, heq i (by omega)]
      exact hm hij
    rw [term_nil (show xs.length ≤ j by omega)]
    exact hpos _
  · intro i hi hpar
    have hi' : i < r := by omega
    have he' : acc v xs i =
        acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i := by
      simp [xs, acc, mass,Function.comp_def]
    rw [he',heq i hi']
    exact (hcube ⟨i,hi'⟩ hpar).trans hu
theorem canPack {c : Cell} (hc : c.Valid) (hd : c.Extra) : CanPack c :=
  fun {_} => allocate_fin hc hd

end PM.Extra
