import Mathlib

open scoped BigOperators

namespace IndegCyclicProof

private lemma cycle_of_no_sink {V : Type} [Fintype V] (A : V → V → Prop)
    (hir : ∀ x, ¬ A x x) (hanti : ∀ u v, A u v → ¬ A v u)
    (htri : ∀ a b c, A a b → A b c → ¬ A c a)
    (U : Finset V) (hUne : U.Nonempty)
    (hsucc : ∀ x ∈ U, ∃ y ∈ U, A x y) :
    ∃ m, 4 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧
      (∀ i, f i ∈ U) ∧
      ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  classical
  let next : U → U := fun x =>
    ⟨Classical.choose (hsucc x.1 x.2), (Classical.choose_spec (hsucc x.1 x.2)).1⟩
  have hnext : ∀ x : U, A x.1 (next x).1 := fun x =>
    (Classical.choose_spec (hsucc x.1 x.2)).2
  rcases hUne with ⟨x0, hx0⟩
  let x0U : U := ⟨x0, hx0⟩
  have hne : ∃ m n : ℕ, m ≠ n ∧ next^[m] x0U = next^[n] x0U :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n] x0U)
  rcases hne with ⟨i, j, hij, heq⟩
  have hper : ∃ y : U, ∃ q : ℕ, 0 < q ∧ next^[q] y = y := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨next^[i] x0U, j - i, by omega, ?_⟩
      have hsub : i + (j - i) = j := by omega
      calc next^[j - i] (next^[i] x0U) = next^[(j - i) + i] x0U := by
              rw [Function.iterate_add_apply]
        _ = next^[j] x0U := by rw [add_comm, hsub]
        _ = next^[i] x0U := heq.symm
    · refine ⟨next^[j] x0U, i - j, by omega, ?_⟩
      have hsub : j + (i - j) = i := by omega
      calc next^[i - j] (next^[j] x0U) = next^[(i - j) + j] x0U := by
              rw [Function.iterate_add_apply]
        _ = next^[i] x0U := by rw [add_comm, hsub]
        _ = next^[j] x0U := heq
  rcases hper with ⟨y, q, hqpos, hqeq⟩
  let p := Function.minimalPeriod next y
  have hp_mem : y ∈ Function.periodicPts next := Function.mk_mem_periodicPts hqpos hqeq
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hp_mem
  have hp_iter : next^[p] y = y := by
    simpa [p] using (Function.iterate_minimalPeriod (f := next) (x := y))
  have hp_ne1 : p ≠ 1 := by
    intro h
    have h1 : next y = y := by
      have := hp_iter
      rw [h, Function.iterate_one] at this
      exact this
    have hA := hnext y
    rw [h1] at hA
    exact hir y.1 hA
  have hp_ne2 : p ≠ 2 := by
    intro h
    have h2 : next (next y) = y := by
      have hraw : next^[2] y = y := by simpa [h] using hp_iter
      simpa [Function.iterate_succ_apply', Function.iterate_succ_apply] using hraw
    have hA1 := hnext y
    have hA2 := hnext (next y)
    rw [h2] at hA2
    exact hanti y.1 (next y).1 hA1 hA2
  have hp_ne3 : p ≠ 3 := by
    intro h
    have h3 : next (next (next y)) = y := by
      have hraw : next^[3] y = y := by simpa [h] using hp_iter
      simpa [Function.iterate_succ_apply', Function.iterate_succ_apply] using hraw
    have hA0 := hnext y
    have hA1 := hnext (next y)
    have hA2 := hnext (next (next y))
    rw [h3] at hA2
    exact htri y.1 (next y).1 (next (next y)).1 hA0 hA1 hA2
  have hp_ge4 : 4 ≤ p := by omega
  let f : Fin p → V := fun i => (next^[i.val] y).1
  refine ⟨p, hp_ge4, f, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : next^[i.val] y = next^[j.val] y := Subtype.ext hij
    have hnat : i.val = j.val :=
      Function.iterate_injOn_Iio_minimalPeriod (f := next) (x := y) i.isLt j.isLt hsub
    exact Fin.ext hnat
  · intro i
    exact (next^[i.val] y).2
  · intro i
    have hstep : next (next^[i.val] y) = next^[(i.val + 1) % p] y := by
      rw [← Function.iterate_succ_apply' next i.val y]
      change next^[i.val + 1] y = next^[(i.val + 1) % p] y
      exact (Function.iterate_mod_minimalPeriod_eq (f := next) (x := y) (n := i.val + 1)).symm
    have hx := hnext (next^[i.val] y)
    rw [hstep] at hx
    exact hx

theorem main : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let In : Rel → V → Finset V := fun A v => Finset.univ.filter (fun u => A u v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let CyclicOut : Rel → V → Prop := fun A v =>
      ∃ m, 4 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → Fintype.card V ≤ 3 * r →
      (∀ v, r ≤ (In A v).card → CyclicOut A v) ∧ (∃ v0, r ≤ (In A v0).card ∧ CyclicOut A v0)) := by
  classical
  intro V hV hNV
  intro Rel Out In Cycle Prem CyclicOut
  intro A r hPrem hC2 hC3 hcardLe
  rcases hPrem with ⟨hrpos, hir, houtdeg⟩
  have hAnti : ∀ u v : V, A u v → ¬ A v u := by
    intro u v huv hvu
    have huvne : u ≠ v := fun h => hir u (h ▸ huv)
    apply hC2
    refine ⟨fun i : Fin 2 => if i = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij huvne
      · exact absurd hij.symm huvne
    · intro i
      fin_cases i <;> simp [huv, hvu]
  have hNoTri : ∀ a b c : V, A a b → A b c → ¬ A c a := by
    intro a b c hab hbc hca
    have habne : a ≠ b := fun h => hir a (h ▸ hab)
    have hbcne : b ≠ c := fun h => hir b (h ▸ hbc)
    have hacne : a ≠ c := fun h => hAnti a b hab (h ▸ hbc)
    apply hC3
    refine ⟨fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij habne
      · exact absurd hij hacne
      · exact absurd hij.symm habne
      · exact absurd hij hbcne
      · exact absurd hij.symm hacne
      · exact absurd hij.symm hbcne
    · intro i
      fin_cases i <;> simp [hab, hbc, hca]
  have hfirst : ∀ v : V, r ≤ (In A v).card → CyclicOut A v := by
    intro v hvIn
    by_contra hnot
    let U : Finset V := Out A v
    have hUcard : r ≤ U.card := houtdeg v
    have hUne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have : U.card = 0 := by simp [h]
      omega
    obtain ⟨s, hsU, hssink⟩ : ∃ s ∈ U, ∀ t ∈ U, ¬ A s t := by
      by_contra hno
      push_neg at hno
      rcases cycle_of_no_sink A hir hAnti hNoTri U hUne hno with
        ⟨m, hm4, f, hfinj, hfU, hfcyc⟩
      apply hnot
      refine ⟨m, hm4, f, hfinj, ?_, hfcyc⟩
      intro i
      exact (Finset.mem_filter.mp (hfU i)).2
    have hsv : A v s := (Finset.mem_filter.mp hsU).2
    let P : Finset V := In A v
    let W : Finset V := Out A s
    have hPcard : r ≤ P.card := hvIn
    have hWcard : r ≤ W.card := houtdeg s
    have hv_not_U : v ∉ U := fun hv => hir v (Finset.mem_filter.mp hv).2
    have hv_not_P : v ∉ P := fun hv => hir v (Finset.mem_filter.mp hv).2
    have hv_not_W : v ∉ W := fun hv =>
      (hAnti v s hsv) (Finset.mem_filter.mp hv).2
    have hUP : Disjoint U P := by
      rw [Finset.disjoint_left]
      intro x hxU hxP
      exact (hAnti v x (Finset.mem_filter.mp hxU).2) (Finset.mem_filter.mp hxP).2
    have hUW : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro x hxU hxW
      exact hssink x hxU (Finset.mem_filter.mp hxW).2
    have hPW : Disjoint P W := by
      rw [Finset.disjoint_left]
      intro x hxP hxW
      exact (hNoTri v s x hsv (Finset.mem_filter.mp hxW).2) (Finset.mem_filter.mp hxP).2
    have hvU : Disjoint ({v} : Finset V) U := by
      rw [Finset.disjoint_left]
      intro x hxS hxU
      have hxv : x = v := Finset.mem_singleton.mp hxS
      exact hv_not_U (hxv ▸ hxU)
    let T : Finset V := ({v} ∪ U) ∪ (P ∪ W)
    have hdisj_left : Disjoint ({v} ∪ U) (P ∪ W) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with hxv | hxU
      · rw [Finset.mem_singleton.mp hxv] at hx2
        rcases Finset.mem_union.mp hx2 with hxP | hxW
        · exact hv_not_P hxP
        · exact hv_not_W hxW
      · rcases Finset.mem_union.mp hx2 with hxP | hxW
        · exact (Finset.disjoint_left.mp hUP) hxU hxP
        · exact (Finset.disjoint_left.mp hUW) hxU hxW
    have hTcard : T.card = 1 + U.card + P.card + W.card := by
      have h1 : T.card = ({v} ∪ U).card + (P ∪ W).card := by
        simpa [T] using Finset.card_union_of_disjoint hdisj_left
      have h2 : ({v} ∪ U).card = 1 + U.card := by
        rw [Finset.card_union_of_disjoint hvU, Finset.card_singleton]
      have h3 : (P ∪ W).card = P.card + W.card := Finset.card_union_of_disjoint hPW
      omega
    have hTsub : T ⊆ Finset.univ := Finset.subset_univ T
    have hle := Finset.card_le_card hTsub
    rw [Finset.card_univ] at hle
    omega
  have hex : ∃ v0 : V, r ≤ (In A v0).card := by
    by_contra hno
    push_neg at hno
    have hInsum : ∀ v : V, (In A v).card = ∑ u : V, if A u v then (1 : ℕ) else 0 := by
      intro v
      dsimp [In]
      rw [Finset.card_filter]
    have hOutsum : ∀ u : V, (Out A u).card = ∑ v : V, if A u v then (1 : ℕ) else 0 := by
      intro u
      dsimp [Out]
      rw [Finset.card_filter]
    have hsumEq : ∑ v : V, (In A v).card = ∑ u : V, (Out A u).card := by
      calc ∑ v : V, (In A v).card = ∑ v : V, ∑ u : V, if A u v then (1 : ℕ) else 0 := by
              simp_rw [hInsum]
        _ = ∑ u : V, ∑ v : V, if A u v then (1 : ℕ) else 0 := Finset.sum_comm
        _ = ∑ u : V, (Out A u).card := by simp_rw [hOutsum]
    have hOutLower : (Fintype.card V) * r ≤ ∑ u : V, (Out A u).card := by
      calc (Fintype.card V) * r = ∑ _u : V, r := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u : V, (Out A u).card := Finset.sum_le_sum (fun u _ => houtdeg u)
    have hInUpper : ∑ v : V, (In A v).card ≤ (Fintype.card V) * (r - 1) := by
      have hle : ∀ v : V, (In A v).card ≤ r - 1 := by
        intro v; have := hno v; omega
      calc ∑ v : V, (In A v).card ≤ ∑ _v : V, (r - 1) :=
              Finset.sum_le_sum (fun v _ => hle v)
        _ = (Fintype.card V) * (r - 1) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hnpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hNV
    have hsumGe : (Fintype.card V) * r ≤ ∑ v : V, (In A v).card := by
      rw [hsumEq]
      exact hOutLower
    have hlt : (Fintype.card V) * (r - 1) < (Fintype.card V) * r :=
      Nat.mul_lt_mul_of_pos_left (by omega) hnpos
    omega
  rcases hex with ⟨v0, hv0⟩
  exact ⟨hfirst, ⟨v0, hv0, hfirst v0 hv0⟩⟩

end IndegCyclicProof

theorem Conjectures.CaccettaHaggkvist.IndegreeCyclicOutNeighborhood : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let In : Rel → V → Finset V := fun A v => Finset.univ.filter (fun u => A u v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let CyclicOut : Rel → V → Prop := fun A v =>
      ∃ m, 4 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → Fintype.card V ≤ 3 * r →
      (∀ v, r ≤ (In A v).card → CyclicOut A v) ∧ (∃ v0, r ≤ (In A v0).card ∧ CyclicOut A v0)) := by
  classical
  exact IndegCyclicProof.main
