import Mathlib
import Conjectures.CaccettaHaggkvist.CycleExtraction

-- Integer form of the out-neighborhood induction of Caccetta and Häggkvist
-- (1978), also presented in Kelly's thesis, Theorem 4.14.
-- https://web.mat.bham.ac.uk/D.Osthus/kelly_thesis.pdf
-- The deficit d keeps the induction free of square roots.
set_option maxHeartbeats 1400000 in

theorem Conjectures.CaccettaHaggkvist.GoldenRatioTriangleBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (∀ A r, Prem A r → Fintype.card V * Fintype.card V + r * r ≤ 3 * r * Fintype.card V → Cycle A 2 ∨ Cycle A 3)) := by
  classical
  intro V _ _ Rel Out Cycle Prem A r p threshold
  by_contra nope
  have loop := p.2.1
  have anti {u v : V} (h : A u v) (q : A v u) : False := by
    obtain ⟨m, hm, hn, _, c⟩ :=
      (Conjectures.CaccettaHaggkvist.CycleExtraction 2 V A loop).2 u v 1 h
        ⟨fun i => if i = 0 then v else u, rfl, rfl, by
          intro i hi
          obtain rfl : i = 0 := by omega
          exact q⟩
    obtain rfl : m = 2 := by omega
    exact nope (Or.inl c)
  have tri {u v z : V} (a : A u v) (b : A v z) (c : A z u) : False := by
    obtain ⟨m, hm, hn, _, cycle⟩ :=
      (Conjectures.CaccettaHaggkvist.CycleExtraction 3 V A loop).2 u v 2 a
        ⟨fun i => if i = 0 then v else if i = 1 then z else u, rfl, rfl, by
          intro i hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
          · exact b
          · exact c⟩
    rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
    · exact nope (.inl cycle)
    · exact nope (.inr cycle)
  let O (S : Finset V) (x : V) := S.filter (A x)
  let I (S : Finset V) (x : V) := S.filter (fun y => A y x)
  have main (S : Finset V) : S.Nonempty → ∀ t : ℕ, (∀ x ∈ S, t ≤ (O S x).card) →
      3 * t * S.card < S.card * S.card + t*t := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro ne t deg
      obtain ⟨v,vs,vdeg⟩ : ∃ v ∈ S, t ≤ (I S v).card := by
        by_contra! h
        have dup : ∑ v ∈ S, (I S v).card = ∑ v ∈ S, (O S v).card := by
          simp only [I, O, Finset.card_filter]
          exact Finset.sum_comm
        exact (Finset.sum_lt_sum_of_nonempty ne fun i hi => (h i hi).trans_le (deg i hi)).ne dup
      by_cases zer : t = 0
      · subst t
        simpa using Nat.mul_pos (Finset.card_pos.mpr ne) (Finset.card_pos.mpr ne)
      let B := O S v
      have tb : t ≤ B.card := deg _ vs
      have bne := Finset.card_pos.mp ((Nat.pos_of_ne_zero zer).trans_le tb)
      have miss : v ∉ B := fun h => loop v (Finset.mem_filter.mp h).2
      have lt : B ⊂ S := ⟨Finset.filter_subset _ _, fun h => miss (h vs)⟩
      obtain ⟨u,ub,hmin⟩ := Finset.exists_min_image B (fun u => (O B u).card) bne
      have localBound := ih B lt bne (O B u).card hmin
      have vu := (Finset.mem_filter.mp ub).2
      have us := (Finset.mem_filter.mp ub).1
      have dis : Disjoint (B ∪ O S u) (I S v) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hi
        have xv := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_union.mp hx with hx|hx
        · exact anti (Finset.mem_filter.mp hx).2 xv
        · exact tri vu (Finset.mem_filter.mp hx).2 xv
      have overlap : B ∩ O S u = O B u := by
        ext x
        simp [B,O]
        tauto
      have tot := Finset.card_le_card (show (B ∪ O S u) ∪ I S v ⊆ S from
        Finset.union_subset (Finset.union_subset lt.1 (Finset.filter_subset _ _))
          (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint dis] at tot
      have measure := Finset.card_union_add_card_inter B (O S u)
      rw [overlap] at measure
      let d := B.card - (O B u).card
      have hd : d + (O B u).card = B.card :=
        Nat.sub_add_cancel (Finset.card_le_card (Finset.filter_subset _ _))
      have budget : 2*t+d ≤ S.card := by have := deg u us; omega
      have lower : t*t < d*d + d*t := by
        have mid : B.card*B.card < d*d + d*B.card := by
          rw [← hd] at localBound ⊢
          nlinarith only [localBound]
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le tb
        have hd' : d ≤ t + z := by omega
        rw [hz] at mid
        nlinarith only [mid, Nat.mul_le_mul_left z hd', Nat.zero_le (t*z)]
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le budget
      rw [hz]
      nlinarith only [lower, Nat.zero_le (t*z), Nat.zero_le (d*z), Nat.zero_le (z*z)]
  exact threshold.not_gt (by
    simpa only [Finset.card_univ] using main Finset.univ Finset.univ_nonempty r (fun i _ => p.2.2 i))
