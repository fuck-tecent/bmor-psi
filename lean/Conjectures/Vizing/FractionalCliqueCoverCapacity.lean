import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.Vizing.FractionalCliqueCoverCapacity : by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (g a n : ℕ)
    (C : Fin n → Finset V),
    let covers : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} F S => ∀ v : A, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minimum : {A : Type} → SimpleGraph A → ℕ → Prop :=
      fun {A} F a => IsLeast {k : ℕ | ∃ S : Finset A, S.card = k ∧ covers F S} a
    let caught : Finset V → Finset V → Prop :=
      fun X S => (∃ z ∈ X, z ∈ S) ∨ (∀ z ∈ S, ∃ u ∈ X, u = z ∨ G.Adj u z)
    let w : Finset V → ℕ := fun S => (Finset.univ.filter (fun i => C i = S)).card
    minimum G g → 0 < a →
    (∀ i, (C i).Nonempty ∧ (∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj x y)) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ C i)).card = a) →
    a*g ≤ n ∧ w ∅ = 0 ∧ (∑ S, w S) = n ∧
    (∀ X : Finset V, (∑ S ∈ Finset.univ.filter (caught X), w S) ≤
      (n - a*g + a) * X.card) ∧
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minimum H h → covers (G.boxProd H) D → n*h ≤ (n - a*g + a)*D.card) := by
  classical
  intro V _ _ G g a n C covers minimum caught w hg ha hc haC
  let missed (X : Finset V) := Finset.univ.filter (fun i => ¬ caught X (C i))
  let hits (X : Finset V) := Finset.univ.filter (fun i => caught X (C i))
  have extend : ∀ U : Finset (Fin n), ∀ X : Finset V, U = missed X →
      a*g ≤ U.card + a*X.card := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro X hU
      by_cases h : covers G X
      · have hx : g ≤ X.card := hg.2 ⟨X, rfl, h⟩
        exact Nat.le_trans (Nat.mul_le_mul_left a hx) (Nat.le_add_left _ _)
      change ¬ ∀ z : V, ∃ u ∈ X, u = z ∨ G.Adj u z at h
      obtain ⟨z, hz⟩ := not_forall.mp h
      let B := Finset.univ.filter (fun i => z ∈ C i)
      have hB : B.card = a := haC z
      have hsub : missed (insert z X) ∪ B ⊆ U := by
        rw [hU]
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hi with hmiss | hbi
        · intro hhit
          apply (Finset.mem_filter.mp hmiss).2
          rcases hhit with ⟨v, hv, hvc⟩ | hall
          · exact Or.inl ⟨v, Finset.mem_insert_of_mem hv, hvc⟩
          · refine Or.inr ?_
            intro v hv
            obtain ⟨u, hu, huv⟩ := hall v hv
            exact ⟨u, Finset.mem_insert_of_mem hu, huv⟩
        · have hzC := (Finset.mem_filter.mp hbi).2
          rintro (⟨u, hu, hui⟩ | hall)
          · apply hz
            refine ⟨u, hu, ?_⟩
            by_cases heq : u = z
            · exact Or.inl heq
            · exact Or.inr ((hc i).2 u hui z hzC heq)
          · exact hz (hall z hzC)
      have hd : Disjoint (missed (insert z X)) B := by
        refine Finset.disjoint_left.mpr ?_
        intro i hmi hbi
        exact (Finset.mem_filter.mp hmi).2
          (Or.inl ⟨z, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hbi).2⟩)
      have hs := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, hB] at hs
      have hlt : missed (insert z X) ⊂ U := by
        refine ⟨fun i hi => hsub (Finset.mem_union_left _ hi), fun hh => ?_⟩
        have := Finset.card_le_card hh
        omega
      have hnext := ih _ hlt (insert z X) rfl
      have hmul := Nat.mul_le_mul_left a (Finset.card_insert_le z X)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have hbase : a*g ≤ n := by
    have h := extend (missed ∅) ∅ rfl
    have hb := Finset.card_le_univ (missed ∅)
    rw [Fintype.card_fin] at hb
    simpa only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] using
      (Nat.le_trans h (Nat.add_le_add_right hb _))
  have cap (X : Finset V) : (hits X).card ≤ (n - a*g + a) * X.card := by
    by_cases hx : X = ∅
    · subst X
      have he : hits ∅ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨z, hz⟩ := (hc i).1
        rcases (Finset.mem_filter.mp hi).2 with ⟨u, hu, _⟩ | hall
        · exact Finset.notMem_empty _ hu
        · obtain ⟨u, hu, _⟩ := hall z hz
          exact Finset.notMem_empty _ hu
      simp [he]
    have hh : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hx)
    have hm := Nat.le_mul_of_pos_right (n - a*g) hh
    have hs : (hits X).card + (missed X).card ≤ n := by
      have hd : Disjoint (hits X) (missed X) := Finset.disjoint_left.mpr
        (fun _ hi hj => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
      rw [← Finset.card_union_of_disjoint hd]
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (hits X ∪ missed X))
    have he := extend (missed X) X rfl
    rw [Nat.add_mul]
    omega
  have weights (A : Finset (Finset V)) :
      (∑ S ∈ A, w S) = (Finset.univ.filter (fun i => C i ∈ A)).card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ A C
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (hc i).1.ne_empty (Finset.mem_filter.mp hi).2
  · rw [weights]
    simp
  · intro X
    rw [weights]
    simpa [hits] using cap X
  intro W _ H h D hh hD
  let row (y : W) := (D.filter (fun p => p.2 = y)).image Prod.fst
  have hrow (x : V) (y : W) (hxy : (x,y) ∈ D) : x ∈ row y :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨hxy, rfl⟩, rfl⟩
  let good (i : Fin n) := Finset.univ.filter (fun y => caught (row y) (C i))
  have proj (i : Fin n) : h ≤ (good i).card := by
    refine hh.2 ⟨good i, rfl, ?_⟩
    intro y
    by_cases hy : caught (row y) (C i)
    · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, Or.inl rfl⟩
    have hfail : ¬ ∀ z ∈ C i, ∃ u ∈ row y, u = z ∨ G.Adj u z :=
      fun hall => hy (Or.inr hall)
    obtain ⟨z, hz⟩ := not_forall.mp hfail
    have hzi : z ∈ C i := by
      by_contra hn
      exact hz (fun hzi => False.elim (hn hzi))
    obtain ⟨⟨x,t⟩, hxt, hadj⟩ := hD (z,y)
    change (x,t) = (z,y) ∨ (G.Adj x z ∧ t = y) ∨ (H.Adj t y ∧ x = z) at hadj
    rcases hadj with heq | ⟨had, hty⟩ | ⟨had, hxz⟩
    · obtain ⟨hxz, hty⟩ := Prod.mk.inj heq
      exact False.elim (hz (fun _ => ⟨x, hrow x y (hty ▸ hxt), Or.inl hxz⟩))
    · exact False.elim (hz (fun _ => ⟨x, hrow x y (hty ▸ hxt), Or.inr had⟩))
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr had⟩
      exact Or.inl ⟨x, hrow x t hxt, hxz.symm ▸ hzi⟩
  let score (i : Fin n) (y : W) : ℕ := if caught (row y) (C i) then 1 else 0
  have hcol (i : Fin n) : (∑ y, score i y) = (good i).card := by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun y => caught (row y) (C i)) Finset.univ)
  have hline (y : W) : (∑ i, score i y) = (hits (row y)).card := by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun i => caught (row y) (C i)) Finset.univ)
  calc
    n*h = ∑ _i : Fin n, h := by simp
    _ ≤ ∑ i : Fin n, ∑ y : W, score i y := by
      exact Finset.sum_le_sum (fun i _ => (hcol i).symm ▸ proj i)
    _ = ∑ y : W, ∑ i : Fin n, score i y := Finset.sum_comm
    _ ≤ ∑ y : W, (n - a*g + a) * (D.filter (fun p => p.2 = y)).card := by
      apply Finset.sum_le_sum
      intro y _
      rw [hline]
      exact Nat.le_trans (cap (row y)) (Nat.mul_le_mul_left _ Finset.card_image_le)
    _ = (n - a*g + a)*D.card := by
      rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter D Finset.univ Prod.snd]
      simp
