import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarPackParts
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarStep
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFinish
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLift

/- BrickAuxStarPack -/
section

/-! Packing odd sieve tests. Each stage accepts two factors. For a wide
gap both insertions use the same payment rule. For a narrow gap the
tested odd segment may be redistributed together with its next factor.
A zero is used only temporarily when that next factor is absent. -/

open Finset
namespace EXBrick.Star

private def Placed (ν : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ State ν l.sum w.sum d.sum

private def Closed (ν : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ BB.Pack.Limits ν l.sum w.sum d.sum

variable {ν : ℝ} {r i : ℕ} {v : Fin r → ℝ} {l w d : Multiset ℝ}

private theorem pair (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802)
    {x y : ℝ} (hs : State ν l.sum w.sum d.sum) (hd : d.sum < 0.19)
    (hy : 0 ≤ y) (hy' : y ≤ x)
    (hc : (l+w+d).sum + 3*x ≤ 0.5949)
    (hm : ∀ a ∈ x ::ₘ (l+w+d), x ≤ a)
    (ht : pass (x ::ₘ (l+w+d))) :
    Placed ν (y ::ₘ x ::ₘ (l+w+d)) := by
  by_cases h : 0.5949 - (x ::ₘ (l+w+d)).sum - 2*x < 1.5*x - 0.05691
  · exact ht x (Multiset.mem_cons_self _ _) hm h ν hν hν' y hy hy'
  rw [Multiset.sum_cons,Multiset.sum_add,Multiset.sum_add] at h
  rw [Multiset.sum_add,Multiset.sum_add] at hc
  obtain ⟨L,W,D,he,hs',hp⟩ := step hs (Or.inl (by linarith)) (hy.trans hy')
    (by linarith) (by linarith)
  have hu := congrArg Multiset.sum he
  simp only [Multiset.sum_cons,Multiset.sum_add] at hu
  rw [he]
  obtain ⟨l',w',d',he',hs'',_⟩ := step hs' hp hy (by linarith) (by linarith)
  exact ⟨l',w',d',he',hs''⟩

private theorem advance (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802)
    (p : Wang2.Sort.Profile v 0.5949 true)
    (ht : ∀ j : Fin r, Odd (j.val+1) → pass ((Iic j).val.map v))
    (hi : i < r) (ho : Odd (i+1))
    (he : part v i = l+w+d) (hs : State ν l.sum w.sum d.sum) (hd : d.sum < 0.19) :
    Placed ν (part v (i+2)) := by
  let j : Fin r := ⟨i,hi⟩
  have hstep (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ v j) :
      Placed ν (y ::ₘ part v (i+1)) := by
    rw [part_next v hi,he]
    apply pair hν hν' hs hd hy hy'
    · rw [← he]
      exact part_cube p hi ho
    · rw [← he,← part_next v hi,part_Iic v hi]
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact p.mono (mem_Iic.mp hb)
    · rw [← he,← part_next v hi,part_Iic v hi]
      exact ht j ho
  by_cases h : i+1 < r
  · rw [part_next v h]
    exact hstep _ (p.pos _) (p.mono (show j ≤ (⟨i+1,h⟩ : Fin r) from Nat.le_succ i))
  · obtain ⟨L,W,D,he',hs'⟩ := hstep 0 le_rfl (p.pos j)
    rw [part_all v (show r ≤ i+2 by omega),← part_all v (show r ≤ i+1 by omega)]
    exact erase_zero he' hs'

private theorem close (p : Wang2.Sort.Profile v 0.5949 true)
    (hi : i < r) (ho : Odd (i+1)) (ht : 0.495 ≤ (univ.val.map v).sum)
    (he : part v i = l+w+d) (hs : State ν l.sum w.sum d.sum) (hd : 0.19 ≤ d.sum) :
    Closed ν (univ.val.map v) := by
  obtain ⟨xs,hx,hr,hn,hb⟩ := part_tail p hi
  have hc := part_cube p hi ho
  rw [he] at hx
  rw [hx,Multiset.sum_add,Multiset.sum_add,Multiset.sum_add,Multiset.sum_coe] at ht
  rw [he,Multiset.sum_add,Multiset.sum_add] at hc hr
  obtain ⟨L,W,hp,hl⟩ := hs.finish hd (hr.mono (by linarith)) hn
    (fun a ha => by linarith [hb a ha]) ht
  refine ⟨l+↑L,w+↑W,d,?_,?_⟩
  · rw [hx,Multiset.coe_eq_coe.mpr hp,← Multiset.coe_add]
    ac_rfl
  · simpa only [Multiset.sum_add,Multiset.sum_coe] using hl

private theorem terminal {s : Multiset ℝ} (ht : 0.495 ≤ s.sum) (h : Placed ν s) :
    Closed ν s := by
  obtain ⟨l,w,d,rfl,hs⟩ := h
  rw [Multiset.sum_add,Multiset.sum_add] at ht
  exact ⟨l,w,d,rfl,hs.terminal ht⟩

private theorem march (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802)
    (p : Wang2.Sort.Profile v 0.5949 true)
    (ht : ∀ j : Fin r, Odd (j.val+1) → pass ((Iic j).val.map v))
    (hm : 0.495 ≤ (univ.val.map v).sum) (n : ℕ) :
    Closed ν (univ.val.map v) ∨ Placed ν (part v (2*n)) := by
  induction n with
  | zero =>
    right
    refine ⟨0,0,0,by simp [part,WangS1.Split.initial],?_⟩
    rw [Multiset.sum_zero]
    exact ⟨by linarith,by linarith,by linarith,Or.inl (by norm_num)⟩
  | succ n ih =>
    rcases ih with h|h
    · exact Or.inl h
    by_cases hi : 2*n < r
    · obtain ⟨l,w,d,he,hs⟩ := h
      have ho : Odd (2*n+1) := ⟨n,rfl⟩
      by_cases hd : 0.19 ≤ d.sum
      · exact Or.inl (close p hi ho hm he hs hd)
      · rw [Nat.mul_succ]
        exact Or.inr (advance hν hν' p ht hi ho he hs (lt_of_not_ge hd))
    · rw [part_all v (le_of_not_gt hi)] at h
      exact Or.inl (terminal hm h)

theorem can_pack (ν : ℝ) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802) :
    EXBrick.Sort.CanPack pass 0.5949 ν := by
  intro r v p ht hmass
  have hm : 0.495 ≤ (univ.val.map v).sum := by
    rw [part_end,Multiset.sum_coe]
    exact hmass
  have hclosed : Closed ν (univ.val.map v) := by
    rcases march hν hν' p ht hm r with h|h
    · exact h
    · rw [part_all v (show r ≤ 2*r by omega)] at h
      exact terminal hm h
  obtain ⟨l,w,d,he,hs⟩ := hclosed
  exact lift_limits v he hs

end EXBrick.Star

end
