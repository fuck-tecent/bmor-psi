import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow

/- Specialize the triangle count from the seven-window proof:
   every common out-neighborhood now has at most three vertices,
   so its sink gives the strict inequality on every edge. -/
namespace DegreeFour
open Finset Shen
open scoped Classical
open Shen.Six (back)
open Shen.Three (small interchange triangleSum)
variable {V : Type} {S : Finset V} {R : V → Finset V} {x y : V}

lemma edgeBound (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 4)
    (sm : S.card ≤ 12) (hx : x ∈ S) (xy : y ∈ R x) :
    4 + (back S R x).card + (back S R y).card + (R y ∩ R x).card ≤
      12 + (back S R x ∩ back S R y).card ∧
    ((R y ∩ R x).card ≤ 3 →
      4 + (back S R x).card + (back S R y).card + (R y ∩ R x).card <
      12 + (back S R x ∩ back S R y).card) := by
  let B := back S R x ∪ back S R y
  let D := R y ∩ R x
  have hy := h.2.2.1 _ hx xy
  have xs := h.2.2.1 x hx
  have ys := h.2.2.1 y hy
  have ds : D ⊆ S := inter_subset_left.trans ys
  have bs : B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have dy : y ∉ R y := fun a => h.2.2.2 y hy 1 (by decide) (by decide) (edge a)
  have ny : y ∉ B := by
    intro a
    rcases mem_union.mp a with t|t
    · exact h.2.2.2 x hx 2 (by decide) (by decide) ((edge xy).join (edge (mem_filter.mp t).2))
    exact dy (mem_filter.mp t).2
  have db : Disjoint (R y) B := by
    apply disjoint_left.mpr
    intro v vy vb
    rcases mem_union.mp vb with t|t
    · exact h.2.2.2 x hx 3 (by decide) (by decide)
        (((edge xy).join (edge vy)).join (edge (mem_filter.mp t).2))
    exact h.2.2.2 y hy 2 (by decide) (by decide)
      ((edge vy).join (edge (mem_filter.mp t).2))
  have mix : B.card + (back S R x ∩ back S R y).card =
      (back S R x).card + (back S R y).card := card_union_add_card_inter _ _
  have count : ∀ W : Finset V, W ⊆ S → y ∉ W → Disjoint W B →
      (R y ∪ W).card + B.card + 1 ≤ S.card := by
    intro W ws yw wb
    have sub := insert_subset hy (union_subset (union_subset ys ws) bs)
    have t := card_le_card sub
    have no : y ∉ (R y ∪ W) ∪ B := by simp [dy,yw,ny]
    rw [card_insert_of_notMem no,card_union_of_disjoint (disjoint_union_left.mpr ⟨db,wb⟩)] at t
    exact t
  have deg := sp y hy
  by_cases ne : D.Nonempty
  · have dc : D.card ≤ 6 := by
      have su : D ⊆ (R x).erase y :=
        fun u hu => mem_erase.mpr ⟨by rintro rfl;exact dy (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
      have t := card_le_card su
      rw [card_erase_of_mem xy,sp x hx] at t;omega
    obtain ⟨w,wd,le,dz⟩ := small h ds ne dc
    obtain ⟨yw,xw⟩ := mem_inter.mp wd
    have ws := ds wd
    have wb : Disjoint (R w) B := by
      apply disjoint_left.mpr
      intro v vw vb
      rcases mem_union.mp vb with t|t
      · exact h.2.2.2 x hx 3 (by decide) (by decide)
          (((edge xw).join (edge vw)).join (edge (mem_filter.mp t).2))
      exact h.2.2.2 y hy 3 (by decide) (by decide)
        (((edge yw).join (edge vw)).join (edge (mem_filter.mp t).2))
    have yn : y ∉ R w := fun a => h.2.2.2 y hy 2 (by decide) (by decide) ((edge yw).join (edge a))
    have b := count _ (h.2.2.1 _ ws) yn wb
    have sub : D ∪ R w ⊆ R y ∪ R w := union_subset_union inter_subset_left Subset.rfl
    have l := card_le_card sub
    have g := card_union_add_card_inter D (R w)
    rw [sp w ws,inter_comm D (R w)] at g
    unfold D at *
    omega
  have b := count _ ys dy db
  rw [union_idempotent] at b
  have e : D.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  unfold D at e
  omega


lemma quadratic (d : ℕ) : 8*d ≤ d*d + 16 := by
  by_cases h : 4 ≤ d
  · have l := Nat.mul_le_mul_right (d-4) h
    have a := Nat.mul_le_mul_left d h
    rw [Nat.mul_sub,Nat.mul_sub] at l;omega
  have l := Nat.mul_le_mul_right (4-d) (show d ≤ 4 by omega)
  have a := Nat.mul_le_mul_left d (show d ≤ 4 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at l;omega

lemma regular (h : Nice S R 3) (sp : ∀ v ∈ S, (R v).card = 4) :
    4*3 < S.card := by
  by_contra no
  have sm : S.card ≤ 12 := by omega
  have b : ∀ x ∈ S,
      (∑ y ∈ R x, (4 + (back S R x).card + (back S R y).card + (R y ∩ R x).card))
      < ∑ y ∈ R x, (12 + (back S R x ∩ back S R y).card) := by
    intro x hx
    obtain ⟨y,hy⟩ := h.2.1 x hx
    have m : (R y ∩ R x).card ≤ 3 := by
      have su : R y ∩ R x ⊆ (R x).erase y := by
        intro u hu
        refine mem_erase.mpr ⟨?_,(mem_inter.mp hu).2⟩
        rintro rfl
        exact h.2.2.2 _ (h.2.2.1 _ hx hy) 1 (by decide) (by decide) (edge (mem_inter.mp hu).1)
      have t := card_le_card su
      rw [card_erase_of_mem hy,sp x hx] at t
      omega
    exact sum_lt_sum (fun _ a => (edgeBound h sp sm hx a).1)
      ⟨y,hy,(edgeBound h sp sm hx hy).2 m⟩
  obtain ⟨u,hu⟩ := h.1
  have global := sum_lt_sum (fun a t => (b a t).le) ⟨u,hu,b u hu⟩
  have tt : (∑ x ∈ S, (back S R x).card) = S.card * 4 := by
    have u := interchange h (fun _ _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at u
    rw [← u,sum_congr rfl sp,sum_const,Nat.nsmul_eq_mul]
  have fin : (∑ x ∈ S, ∑ y ∈ R x, (back S R y).card) =
      ∑ y ∈ S, (back S R y).card * (back S R y).card := by
    rw [interchange h (fun _ y => (back S R y).card)]
    simp only [sum_const,Nat.nsmul_eq_mul]
  have sq := sum_le_sum (s:=S) (fun x _ => quadratic (back S R x).card)
  rw [← mul_sum,tt,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at sq
  have const : ∀ f : V → ℕ, (∑ x ∈ S, ∑ _ ∈ R x, f x) = 4 * ∑ x ∈ S, f x := by
    intro f
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const,Nat.nsmul_eq_mul,sp x hx]
  simp only [sum_add_distrib] at global
  rw [triangleSum h,fin,const (fun _ => 4),const (fun _ => 12),const (fun x => (back S R x).card),
      tt,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at global
  omega

lemma four (h : Nice S R 3) (sp : ∀ v ∈ S, 4 ≤ (R v).card) :
    4*3 < S.card := by
  have choose : ∀ v, ∃ A ⊆ R v, v ∈ S → A.card = 4 := by
    intro v
    by_cases vs : v ∈ S
    · obtain ⟨A,as',ac⟩ := exists_subset_card_eq (sp v vs)
      exact ⟨A,as',fun _ => ac⟩
    exact ⟨∅,empty_subset _,fun e => False.elim (vs e)⟩
  let T := fun v => Classical.choose (choose v)
  have sub : ∀ v, T v ⊆ R v := fun v => (Classical.choose_spec (choose v)).1
  have deg : ∀ v ∈ S, (T v).card = 4 := fun v => (Classical.choose_spec (choose v)).2
  have good : Nice S T 3 := by
    refine ⟨h.1,fun v hv => card_pos.mp (by rw [deg v hv];omega),
      fun v hv => (sub _).trans (h.2.2.1 _ hv),?_⟩
    intro v hv i p q w
    exact h.2.2.2 v hv i p q (w.map id (fun a _ r => sub a r))
  exact regular good deg


end DegreeFour

open Shen Finset

theorem Conjectures.CaccettaHaggkvist.OutdegreeFourElimination : (by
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
    ∀ A, Prem A 4 → Target A 4) := by
  classical
  intro V inst ne
  dsimp only
  intro A prem
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V + 4 - 1) / 4
  obtain ⟨_,nl,od⟩ := prem
  have free : ∀ x, x ∉ R x := fun x hx => nl x (mem_filter.mp hx).2
  have out : ∀ v ∈ (univ : Finset V), 4 ≤ (R v).card := fun v _ => od v
  have g : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    have hu : (univ : Finset V).card ≤ 4 * L := by rw [card_univ];dsimp [L];omega
    by_cases large : 6 ≤ L
    · exact shortWalk univ R univ_nonempty (fun _ _ => subset_univ _) out (by decide) large hu
    by_contra no
    have h : Nice univ R L := by
      refine ⟨univ_nonempty,fun v hv => card_pos.mp ((show 0 < 4 by decide).trans_le (out v hv)),
        fun _ _ => subset_univ _,?_⟩
      exact fun x _ d hd dl w => no ⟨d,hd,dl,x,w⟩
    obtain ⟨x,hx⟩ := h.1
    have l2 : 2 ≤ L := by
      have a := card_le_card (subset_univ (insert x (R x)))
      rw [card_insert_of_notMem (free x)] at a
      have := out x hx
      omega
    have base : 4*2 < (univ : Finset V).card := by
      have low := sum_le_sum (s := univ) (fun v hv =>
        (show 5 ≤ (ball univ R v 1).card by
          obtain ⟨h0,h1⟩ := headBall h hv (by omega)
          rw [numShell _ _ v 0,h1,h0]
          have := out v hv
          omega))
      have high := sum_le_sum (s := univ) (fun v hv => cross (p:=1) (q:=1) h hv l2)
      rw [sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul] at high
      rw [sum_const,Nat.nsmul_eq_mul] at low
      have ml := (Nat.add_le_add low low).trans high
      rw [← Nat.mul_add] at ml
      have := Nat.le_of_mul_le_mul_left ml (card_pos.mpr h.1)
      omega
    apply Nat.not_lt_of_ge hu
    rcases show L = 3 ∨ L = 4 ∨ L = 5 by omega with e|e|e
    · rw [e] at h ⊢; exact DegreeFour.four h out
    · rw [e] at h ⊢; exact Shen.Four.four h out
    · rw [e] at h ⊢; exact Shen.Five.four h out
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R g free
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩
