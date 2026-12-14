import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Alloc
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Cell

/-! Finite indexing adapted from PortWangSieveSbbSameBandPairLowerPremise,
by the Goldbach-Proofs contributors (Apache-2.0). The first two coordinates are the marked primes. The remaining
coordinates carry the decreasing sieve labels. -/

namespace PM.Alloc
open WangS1.Split

theorem allocate_fin {r : ℕ} {c : Cell} (hc : c.Valid) (hd : c.Double) (v : Fin (r+2) → ℝ) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : c.s ≤ v 0) (hS : v 0 ≤ c.S + 0.000001)
    (ht : c.t ≤ v 1) (hT : v 1 ≤ c.T + 0.000001) (hst : v 0 ≤ v 1)
    (hp : ∀ i : Fin r, 0 ≤ v i.succ.succ)
    (hcap : ∀ i : Fin r, v i.succ.succ ≤ 0.09001)
    (hm : Antitone fun i : Fin r => v i.succ.succ)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i.val + 3 * v i.succ.succ ≤
        c.R)
    (hg : ∀ i : Fin r, Even (i.val + 1) →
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
      by linarith [hc.st,hc.slo],hst,?_,by linarith,?_,hpos,?_,?_,?_,?_⟩ htotal
  · rcases hd.split with h|h
    · linarith [hc.hhi]
    · linarith [h.2]
  · intro h
    have hu' := hd.small (ht.trans_lt h)
    unfold reserve
    linarith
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
  · intro ht₀ hr hib
    let a : Fin r := ⟨0,by omega⟩
    let b : Fin r := ⟨1,by omega⟩
    have hab : a < b := by exact (show 0 < (1 : ℕ) by decide)
    have hf : Finset.Iic b = {a,b} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      simp only [a,b]
      omega
    rw [heq 0 (by omega),heq 1 (by omega)]
    have hbad := hg b (show Even (1+1:ℕ) by decide) _ _ (hm hab.le) (by
      rw [hf,Finset.insert_val_of_notMem (by simpa using hab.ne)]
      simp [a,b])
    rw [heq 1 (by omega)] at hib
    change 0.2469 < v 0 + 1.5 * v b.succ.succ at hib
    change reserve c.H - v 0 ≤ c.H - v 0 - v 1 - v a.succ.succ - 3 * v b.succ.succ
    have hpass : c.h - c.s ≤ c.R - v a.succ.succ - 3 * v b.succ.succ :=
      le_of_not_gt fun h => hbad ⟨ht.trans_lt ht₀,by linarith,h⟩
    change reserve c.H - c.s ≤ _ at hpass
    linarith only [hpass,hs,hu]

end PM.Alloc
