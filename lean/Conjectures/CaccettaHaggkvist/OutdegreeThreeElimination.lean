import Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination

namespace TripleRows
open Finset Shen
open scoped Classical
variable {V : Type} {S : Finset V} {R : V → Finset V} {L : ℕ}

lemma twoBall (h : Nice S R L) (od : ∀ v ∈ S, 3 ≤ (R v).card) (hl : 3 ≤ L)
    (x : V) (hx : x ∈ S) : 7 ≤ (ball S R x 2).card := by
  obtain ⟨T, sub, ct⟩ := exists_subset_card_eq (od x hx)
  have ts : T ⊆ S := sub.trans (h.2.2.1 x hx)
  have sink : ∃ y ∈ T, ¬ (R y ∩ T).Nonempty := by
    by_contra! all
    have := (h.subset ts (card_pos.mp (by omega)) all).growth
    omega
  obtain ⟨y, hy, none⟩ := sink
  have dis : Disjoint T (R y) :=
    disjoint_left.mpr (fun _ a b => none ⟨_,mem_inter.mpr ⟨b,a⟩⟩)
  have a : Near R 1 x y := ⟨1,le_rfl,edge (sub hy)⟩
  have apart : x ∉ T ∪ R y := by
    intro e
    rcases mem_union.mp e with ux|ux
    · exact h.2.2.2 x hx 1 (by decide) (by omega) (edge (sub ux))
    · exact h.2.2.2 x hx 2 (by decide) (by omega) ((edge (sub hy)).join (edge ux))
  have ub : insert x (T ∪ R y) ⊆ ball S R x 2 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ballX _ hx _
    rcases mem_union.mp hz with hz | hz
    · exact mem_filter.mpr ⟨ts hz,1,by decide,edge (sub hz)⟩
    · exact mem_filter.mpr ⟨h.2.2.1 y (ts hy) hz,a.step hz⟩
  have b := card_le_card ub
  rw [card_insert_of_notMem apart,card_union_of_disjoint dis,ct] at b
  have := od y (ts hy)
  omega

lemma count (h : Nice S R L) (od : ∀ v ∈ S, 3 ≤ (R v).card)
    (p k : ℕ) (hp : p+1 ≤ L) (hb : ∀ x ∈ S, k ≤ (ball S R x p).card) :
    k + 3 ≤ S.card := by
  have low := sum_le_sum (s := S) (fun x hx =>
    Nat.add_le_add (hb x hx) (show 4 ≤ (ball S R x 1).card by
      obtain ⟨h0,h1⟩ := headBall h hx (by omega)
      rw [numShell S R x 0,h1,h0]
      have := od x hx
      omega))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R 1] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx hp)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

end TripleRows

open Finset Shen TripleRows

theorem Conjectures.CaccettaHaggkvist.OutdegreeThreeElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r =>
      ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    ∀ A, Prem A 3 → Target A 3) := by
  classical
  intro V inst ne
  dsimp only
  intro A prem
  by_cases big : 10 ≤ Fintype.card V
  · exact Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination V A 3 prem (by omega)
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V + 3 - 1) / 3
  obtain ⟨_,nl,od⟩ := prem
  have free : ∀ x, x ∉ R x := fun x hx => nl x (mem_filter.mp hx).2
  have out : ∀ v ∈ (univ : Finset V), 3 ≤ (R v).card := fun v _ => od v
  have g : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_contra no
    have h : Nice univ R L := by
      refine ⟨univ_nonempty,fun v hv => card_pos.mp ((show 0 < 3 by decide).trans_le (out v hv)),
        fun _ _ => subset_univ _,?_⟩
      exact fun x _ d hd dl w => no ⟨d,hd,dl,x,w⟩
    obtain ⟨x,hx⟩ := h.1
    have l2 : 2 ≤ L := by
      have a := card_le_card (subset_univ (insert x (R x)))
      rw [card_univ,card_insert_of_notMem (free x)] at a
      have := out x hx
      dsimp [L]
      omega
    have base := count h out 1 4 l2 (by
      intro v hv
      obtain ⟨h0,h1⟩ := headBall h hv (by omega)
      rw [numShell _ _ v 0,h1,h0]
      have := out v hv
      omega)
    rw [card_univ] at base
    have l3 : 3 ≤ L := by dsimp [L]; omega
    have step := count h out 2 7 l3 (twoBall h out l3)
    rw [card_univ] at step
    omega
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R g free
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩
