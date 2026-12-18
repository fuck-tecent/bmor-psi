import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.Defs

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz

inductive Built : Finset ℕ → ℕ → Prop
  | base : Built {1} 0
  | step {S : Finset ℕ} {k a b : ℕ} :
      Built S k → a ∈ S → b ∈ S → Built (insert (a + b) S) (k + 1)

namespace Built

theorem one_mem {S : Finset ℕ} {k : ℕ} (h : Built S k) : 1 ∈ S := by
  induction h with
  | base => simp
  | step _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem pos {S : Finset ℕ} {k : ℕ} (h : Built S k) : ∀ x ∈ S, 0 < x := by
  induction h with
  | base => simp
  | step _ ha _ ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have := ih _ ha; omega
    · exact ih x hx

theorem closed {S : Finset ℕ} {k : ℕ} (h : Built S k) :
    ∀ x ∈ S, x ≠ 1 → ∃ y ∈ S, ∃ z ∈ S, x = y + z := by
  induction h with
  | base => simp
  | @step S k a b _ ha hb ih =>
    intro x hx hx1
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, rfl⟩
    · obtain ⟨y, hy, z, hz, e⟩ := ih x hx hx1
      exact ⟨y, Finset.mem_insert_of_mem hy, z, Finset.mem_insert_of_mem hz, e⟩

theorem card_le {S : Finset ℕ} {k : ℕ} (h : Built S k) : S.card ≤ k + 1 := by
  induction h with
  | base => simp
  | step _ _ _ ih => exact (Finset.card_insert_le _ _).trans (by omega)

end Built

theorem exists_chain_of_finset (S : Finset ℕ) (h1 : 1 ∈ S)
    (hpos : ∀ x ∈ S, 0 < x) (hcl : ∀ x ∈ S, x ≠ 1 → ∃ y ∈ S, ∃ z ∈ S, x = y + z)
    {N : ℕ} (hN : N ∈ S) :
    ∃ L : List ℕ, IsAdditionChain L ∧ L.getLast? = some N ∧ 1 ≤ L.length ∧
      L.length ≤ S.card := by
  classical
  set U := S.filter (· ≤ N) with hU
  have hN1 : 1 ≤ N := hpos N hN
  have h1U : 1 ∈ U := Finset.mem_filter.mpr ⟨h1, hN1⟩
  have hNU : N ∈ U := Finset.mem_filter.mpr ⟨hN, le_rfl⟩
  set L := U.sort (· ≤ ·) with hL
  have hmem : ∀ x, x ∈ L ↔ x ∈ U := fun x => Finset.mem_sort _
  have hlt : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort U (· ≤ ·)).and (Finset.sort_nodup U (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hUpos : ∀ x ∈ U, 1 ≤ x := fun x hx => hpos x (Finset.mem_filter.mp hx).1
  have hUle : ∀ x ∈ U, x ≤ N := fun x hx => (Finset.mem_filter.mp hx).2
  have hhead : L.head? = some 1 := by
    cases hLc : L with
    | nil =>
      have := (hmem 1).mpr h1U
      rw [hLc] at this; simp at this
    | cons x t =>
      have hx : x ∈ U := (hmem x).mp (by rw [hLc]; exact List.mem_cons_self)
      have h1L : 1 ∈ x :: t := by rw [← hLc]; exact (hmem 1).mpr h1U
      rw [hLc] at hlt
      rcases List.mem_cons.mp h1L with h | h
      · simp [h]
      · have := (List.pairwise_cons.mp hlt).1 1 h
        have := hUpos x hx
        omega
  have hlast : L.getLast? = some N := by
    rw [← List.head?_reverse]
    have hrev : L.reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hlt
    cases hLc : L.reverse with
    | nil =>
      have := (hmem N).mpr hNU
      rw [← List.mem_reverse, hLc] at this; simp at this
    | cons x t =>
      have hx : x ∈ U := (hmem x).mp (by rw [← List.mem_reverse, hLc]; exact List.mem_cons_self)
      have hNL : N ∈ x :: t := by rw [← hLc, List.mem_reverse]; exact (hmem N).mpr hNU
      rw [hLc] at hrev
      rcases List.mem_cons.mp hNL with h | h
      · simp [h]
      · have := (List.pairwise_cons.mp hrev).1 N h
        have := hUle x hx
        omega
  have hchain : IsAdditionChain L := by
    refine ⟨hhead, hlt, ?_⟩
    intro x hx hx1
    have hxU := (hmem x).mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hcl x (Finset.mem_filter.mp hxU).1 hx1
    have hy0 := hpos y hy
    have hz0 := hpos z hz
    have hle := hUle _ hxU
    refine ⟨y, (hmem y).mpr (Finset.mem_filter.mpr ⟨hy, by omega⟩),
      z, (hmem z).mpr (Finset.mem_filter.mpr ⟨hz, by omega⟩), rfl⟩
  have hlen : L.length = U.card := Finset.length_sort _
  have hUcard : 1 ≤ U.card := Finset.card_pos.mpr ⟨1, h1U⟩
  have hUS : U.card ≤ S.card := Finset.card_filter_le _ _
  exact ⟨L, hchain, hlast, by omega, by omega⟩

theorem additionChainLength_le_of_finset (S : Finset ℕ) (h1 : 1 ∈ S)
    (hpos : ∀ x ∈ S, 0 < x) (hcl : ∀ x ∈ S, x ≠ 1 → ∃ y ∈ S, ∃ z ∈ S, x = y + z)
    {N : ℕ} (hN : N ∈ S) : additionChainLength N ≤ S.card - 1 := by
  obtain ⟨L, hL, hlast, h1L, hLS⟩ := exists_chain_of_finset S h1 hpos hcl hN
  have : additionChainLength N ≤ L.length - 1 := Nat.sInf_le ⟨L, hL, hlast, by omega⟩
  omega

def Rd (k : ℕ) (A : Finset ℕ) : Prop := ∃ S, Built S k ∧ A ⊆ S

namespace Rd

theorem one : Rd 0 {1} := ⟨{1}, Built.base, subset_rfl⟩

theorem mono {k : ℕ} {A B : Finset ℕ} (h : Rd k A) (hBA : B ⊆ A) : Rd k B := by
  obtain ⟨S, hS, hAS⟩ := h
  exact ⟨S, hS, hBA.trans hAS⟩

theorem add {k a b : ℕ} {A : Finset ℕ} (h : Rd k A) (ha : a ∈ A) (hb : b ∈ A) :
    Rd (k + 1) (insert (a + b) A) := by
  obtain ⟨S, hS, hAS⟩ := h
  exact ⟨_, Built.step hS (hAS ha) (hAS hb), Finset.insert_subset_insert _ hAS⟩

theorem succ {k : ℕ} {A : Finset ℕ} (h : Rd k A) : Rd (k + 1) A := by
  obtain ⟨S, hS, hAS⟩ := h
  exact ⟨_, Built.step hS hS.one_mem hS.one_mem, hAS.trans (Finset.subset_insert _ _)⟩

theorem le {k k' : ℕ} {A : Finset ℕ} (h : Rd k A) (hk : k ≤ k') : Rd k' A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih => exact (ih (by omega)).succ

theorem length_le {k N : ℕ} (h : Rd k {N}) : additionChainLength N ≤ k := by
  obtain ⟨S, hS, hNS⟩ := h
  have := additionChainLength_le_of_finset S hS.one_mem hS.pos hS.closed
    (Finset.singleton_subset_iff.mp hNS)
  have := hS.card_le
  omega

theorem pow2 {k x : ℕ} {A : Finset ℕ} (h : Rd k A) (hx : x ∈ A) (t : ℕ) :
    Rd (k + t) (insert (x * 2 ^ t) A) := by
  induction t with
  | zero => simpa [Finset.insert_eq_of_mem hx] using h
  | succ t ih =>
    have := ih.add (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine (this.mono ?_)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [show x * 2 ^ (t + 1) = x * 2 ^ t + x * 2 ^ t by ring]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)

theorem pow2_all {k x : ℕ} {A : Finset ℕ} (h : Rd k A) (hx : x ∈ A) (t : ℕ) :
    Rd (k + t) (A ∪ (Finset.range (t + 1)).image (fun i => x * 2 ^ i)) := by
  induction t with
  | zero =>
    refine h.mono ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hy
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have : i = 0 := by simpa using hi
      subst this; simpa using hx
  | succ t ih =>
    have hmem : x * 2 ^ t ∈ A ∪ (Finset.range (t + 1)).image (fun i => x * 2 ^ i) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, by simp, rfl⟩)
    have := ih.add hmem hmem
    refine this.mono ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hi | rfl
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
      · rw [show x * 2 ^ (t + 1) = x * 2 ^ t + x * 2 ^ t by ring]
        exact Finset.mem_insert_self _ _

theorem sum {ι : Type*} {k : ℕ} {A : Finset ℕ} (h : Rd k A) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ A) :
    Rd (k + (s.card - 1)) (insert (∑ i ∈ s, f i) A) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa [Finset.insert_eq_of_mem (hf i (Finset.mem_singleton_self i))] using h
  | cons i s hi hs ih =>
    have ih' := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    have hfi : f i ∈ insert (∑ j ∈ s, f j) A :=
      Finset.mem_insert_of_mem (hf i (Finset.mem_cons_self _ _))
    have := ih'.add hfi (Finset.mem_insert_self _ _)
    have hcard : (Finset.cons i s hi).card - 1 = (s.card - 1) + 1 := by
      rw [Finset.card_cons]; have := hs.card_pos; omega
    rw [hcard, ← add_assoc, Finset.sum_cons]
    refine this.mono ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)

theorem batch {ι : Type*} [DecidableEq ι] {k : ℕ} {A : Finset ℕ} (h : Rd k A) (I : Finset ι)
    (g cost : ι → ℕ)
    (hg : ∀ i ∈ I, ∀ (k' : ℕ) (B : Finset ℕ), A ⊆ B → Rd k' B → Rd (k' + cost i) (insert (g i) B)) :
    Rd (k + ∑ i ∈ I, cost i) (A ∪ I.image g) := by
  induction I using Finset.induction_on with
  | empty => simpa using h
  | @insert i I hi ih =>
    have ih' := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have := hg i (Finset.mem_insert_self _ _) _ _ Finset.subset_union_left ih'
    rw [Finset.sum_insert hi, show k + (cost i + ∑ j ∈ I, cost j) = (k + ∑ j ∈ I, cost j) + cost i
      by ring]
    refine this.mono ?_
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))

theorem horner {ι : Type*} [DecidableEq ι] (s : Finset ι) (y e : ι → ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ) (x E0 : ℕ), Rd k A → x ∈ A → (∀ i ∈ s, y i ∈ A) →
      (∀ i ∈ s, e i ≤ E0) →
      Rd (k + E0 + s.card) (insert (x * 2 ^ E0 + ∑ i ∈ s, y i * 2 ^ e i) A) := by
  induction s using Finset.induction_on_max_value e with
  | empty =>
    intro k A x E0 h hx _ _
    simpa using h.pow2 hx E0
  | insert a s ha hmax ih =>
    intro k A x E0 h hx hy he
    have hea : e a ≤ E0 := he a (Finset.mem_insert_self _ _)
    set x' := x * 2 ^ (E0 - e a) + y a with hx'
    have h1 := h.pow2 hx (E0 - e a)
    have h2 := h1.add (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (hy a (Finset.mem_insert_self _ _)))
    have h3 : Rd (k + (E0 - e a) + 1) (insert x' A) := by
      refine h2.mono ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    have h4 := ih (k + (E0 - e a) + 1) (insert x' A) x' (e a) h3 (Finset.mem_insert_self _ _)
      (fun i hi => Finset.mem_insert_of_mem (hy i (Finset.mem_insert_of_mem hi))) hmax
    have hval : x' * 2 ^ e a + ∑ i ∈ s, y i * 2 ^ e i
        = x * 2 ^ E0 + ∑ i ∈ insert a s, y i * 2 ^ e i := by
      rw [Finset.sum_insert ha, hx', add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hea]
      ring
    have hcost : k + (E0 - e a) + 1 + e a + s.card = k + E0 + (insert a s).card := by
      rw [Finset.card_insert_of_notMem ha]; omega
    rw [← hval, ← hcost]
    refine h4.mono ?_
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)

end Rd

theorem exists_rd (N : ℕ) (hN : 0 < N) : ∃ k, Rd k {N} := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · have hM : 0 < M := by omega
      obtain ⟨k, hk⟩ := ih M (by omega) hM
      exact ⟨k + 1, (hk.add (Finset.mem_singleton_self M) (Finset.mem_singleton_self M)).mono
        (by intro z hz; rw [Finset.mem_singleton.mp hz, two_mul]; exact Finset.mem_insert_self _ _)⟩
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact ⟨0, Rd.one⟩
      · obtain ⟨k, hk⟩ := ih M (by omega) hM
        have h1 : Rd k {M, 1} := by
          obtain ⟨S, hS, hMS⟩ := hk
          exact ⟨S, hS, Finset.insert_subset (Finset.singleton_subset_iff.mp hMS)
            (Finset.singleton_subset_iff.mpr hS.one_mem)⟩
        have h2 := h1.add (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have h3 := h2.add (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
        exact ⟨k + 1 + 1, h3.mono (by
          intro z hz; rw [Finset.mem_singleton.mp hz, two_mul]; exact Finset.mem_insert_self _ _)⟩

theorem additionChainSteps_nonempty' (N : ℕ) (hN : 0 < N) :
    ∃ r, ∃ ch : List ℕ, IsAdditionChain ch ∧ ch.getLast? = some N ∧ ch.length = r + 1 := by
  obtain ⟨k, S, hS, hNS⟩ := exists_rd N hN
  obtain ⟨L, hL, hlast, h1L, -⟩ := exists_chain_of_finset S hS.one_mem hS.pos hS.closed
    (Finset.singleton_subset_iff.mp hNS)
  exact ⟨L.length - 1, L, hL, hlast, by omega⟩

theorem exists_chain_length_eq (N : ℕ) (hN : 0 < N) :
    ∃ ch : List ℕ, IsAdditionChain ch ∧ ch.getLast? = some N ∧
      ch.length = additionChainLength N + 1 := by
  have hne := additionChainSteps_nonempty' N hN
  exact Nat.sInf_mem (s := { r | ∃ ch : List ℕ, IsAdditionChain ch ∧ ch.getLast? = some N ∧
      ch.length = r + 1 }) hne

end Scholz
