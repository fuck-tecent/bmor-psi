import Mathlib
import Conjectures.CaccettaHaggkvist.CeilingCounterexample
import Conjectures.CaccettaHaggkvist.CycleExtraction

-- A minimal closed set gives the sink.  For the numerical branches use the
-- community ceiling obstruction and the extraction of a cycle from a return walk.

theorem Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A r, Prem A r →
      (∃ S : Finset V, S.Nonempty ∧
        (∀ u ∈ S, ∀ v, A u v → v ∈ S) ∧
        (∀ u ∈ S, ∀ v ∈ S, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v)) ∧
      (r = 1 → Target A 1) ∧
      (Fintype.card V ≤ 2 * r → Cycle A 2))) := by
  classical
  intro V _ _ Rel Out Walk Cycle Prem Target A r p
  let W := Walk A
  have refl (x : V) : W 0 x x := ⟨fun _ => x, rfl, rfl, by simp⟩
  have step {x y z : V} {m : ℕ} (w : W m x y) (a : A y z) : W (m+1) x z := by
    obtain ⟨f, h0, hm, ht⟩ := w
    refine ⟨fun i => if i ≤ m then f i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases l : i < m
    · simp only [ite_eq_left l.le, ite_eq_left (Nat.succ_le_iff.mpr l)]
      exact ht i l
    · obtain rfl : i = m := by omega
      simp [hm, a]
  refine ⟨?_, ?_, ?_⟩
  · let closed := fun S : Finset V =>
      S.Nonempty ∧ ∀ u ∈ S, ∀ v, A u v → v ∈ S
    let family := Finset.univ.filter closed
    have un : (Finset.univ : Finset V) ∈ family :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty,
        fun _ _ _ _ => Finset.mem_univ _⟩
    obtain ⟨S,hS,small⟩ := Finset.exists_min_image family Finset.card ⟨_,un⟩
    obtain ⟨ne,cl⟩ := (Finset.mem_filter.mp hS).2
    refine ⟨S,ne,cl,?_⟩
    intro u hu v hv
    let R := S.filter (fun y => ∃ n, W n u y)
    have sub := Finset.filter_subset (fun y => ∃ n, W n u y) S
    have mem : R ∈ family := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u,Finset.mem_filter.mpr ⟨hu,0,refl u⟩⟩,?_⟩
      intro x hx y a
      obtain ⟨h,n,w⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨cl _ h _ a,n+1,step w a⟩
    have rv : v ∈ R := by rw [show R = S from Finset.eq_of_subset_of_card_le sub (small R mem)]; exact hv
    obtain ⟨n,w⟩ := (Finset.mem_filter.mp rv).2
    by_cases he : n = 0
    · subst n
      obtain ⟨f,e,e',_⟩ := w
      exact Or.inl (e.symm.trans e')
    exact Or.inr ⟨n,Nat.pos_of_ne_zero he,w⟩
  · rintro rfl
    by_contra fail
    obtain ⟨_,_,av,_⟩ := Conjectures.CaccettaHaggkvist.CeilingCounterexample
      (Fintype.card V) V A 1 p (by simp) fail
    choose g hg using fun x => Finset.card_pos.mp ((show 0 < 1 by decide).trans_le (p.2.2 x))
    let x := Classical.arbitrary V
    let f := fun i : ℕ => g^[i] x
    have e (i : ℕ) : A (f i) (f (i+1)) := by
      rw [show f (i+1) = g (f i) from Function.iterate_succ_apply' g i x]
      exact (Finset.mem_filter.mp (hg (f i))).2
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun a : Fin (Fintype.card V + 1) => f a.val) (by simp)
    have bad (a b : Fin (Fintype.card V + 1)) (l : a < b) (same : f a.val = f b.val) :
        False := by
      apply av (f a.val) (b.val - a.val) (by omega) (by omega)
      refine ⟨fun m => f (a.val + m), rfl, ?_, fun u _ => e (a.val + u)⟩
      change f (a.val + (b.val - a.val)) = _
      rw [Nat.add_sub_of_le (show a.val ≤ b.val by omega),same]
    exact (lt_or_gt_of_ne ne).elim (fun l => bad i j l eq) (fun l => bad j i l eq.symm)
  · intro le
    let In := fun x : V => Finset.univ.filter (fun y => A y x)
    obtain ⟨v,hv⟩ : ∃ v, r ≤ (In v).card := by
      by_contra! h
      have dup : ∑ v, (In v).card = ∑ v, (Out A v).card := by
        simp only [In, Out, Finset.card_filter]
        exact Finset.sum_comm
      exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ =>
        (h i).trans_le (p.2.2 i))).ne dup
    by_contra fail
    have dis : Disjoint (Out A v) (In v) := by
      refine Finset.disjoint_left.mpr ?_
      intro u ho hi
      obtain ⟨m,h2,hm,_,c⟩ := (Conjectures.CaccettaHaggkvist.CycleExtraction
        2 V A p.2.1).2 v u 1 (Finset.mem_filter.mp ho).2
          (step (refl u) (Finset.mem_filter.mp hi).2)
      obtain rfl : m = 2 := by omega
      exact fail c
    have miss : v ∉ Out A v ∪ In v := by simp [Out, In, p.2.1 v]
    have h := Finset.card_le_univ (insert v (Out A v ∪ In v))
    rw [Finset.card_insert_of_notMem miss, Finset.card_union_of_disjoint dis] at h
    have := p.2.2 v
    omega
