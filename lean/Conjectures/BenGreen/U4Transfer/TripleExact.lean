import Mathlib

open Finset
open scoped Pointwise
noncomputable section
namespace Conjectures.BenGreen.U4Transfer.TripleExact

abbrev VSpace (p n : ℕ) := Fin n → ZMod p
abbrev MatSpace (p n : ℕ) := VSpace p n →ₗ[ZMod p] VSpace p n
def dotV {p n : ℕ} (x y : VSpace p n) : ZMod p := ∑ i : Fin n, x i * y i
def isSymMat {p n : ℕ} (M : MatSpace p n) : Prop := ∀ x y, dotV (M x) y = dotV x (M y)

variable {p n m : ℕ} [Fact p.Prime]

def rk (M : MatSpace p n) := Module.finrank (ZMod p) (LinearMap.range M)

abbrev Four (G : Type) := G × G × G × G

open Classical in
def quads {G : Type} [AddCommGroup G] (B : Finset G) (P : G → G → G → G → Prop) :=
  (B ×ˢ B ×ˢ B ×ˢ B).filter fun ⟨a,b,c,d⟩ => a+d = b+c ∧ P a b c d

def TripleExactOn {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (S : Finset G) (f : G → H) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ g ∈ S,
    a+b+c = d+e+g → f a+f b+f c = f d+f e+f g

private lemma constSum {I : Type} (s : Finset I) (x : ℝ) :
    (∑ _ ∈ s, x) = s.card * x := by simp

private lemma pick {I : Type} (s : Finset I) (hs : s.Nonempty) (f : I → ℝ)
    (t : ℝ) (h : s.card * t ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, t ≤ f i := by
  by_contra! hn
  rw [← constSum] at h
  exact (sum_lt_sum_of_nonempty hs hn).not_ge h

private lemma part {I : Type} (s : Finset I) (P : I → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) + (s.filter fun i => ¬P i).card = s.card := by
  exact_mod_cast card_filter_add_card_filter_not (s := s) P

/- Graph BSG. Edges carry popular differences. A dense row with few bad pairs
leaves a subset whose every difference has many representations in E - E. -/
section Graph
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def reps (A : Finset G) (d : G) :=
  (A ×ˢ A).filter fun q => q.1 - q.2 = d

private def pop (A : Finset G) (u : ℝ) :=
  univ.filter fun d => u ≤ ((reps A d).card : ℝ)

omit [Fintype G] in
private lemma repSum (A D : Finset G) :
    (∑ d ∈ D, ((reps A d).card : ℝ)) =
    (((A ×ˢ A).filter fun q => q.1 - q.2 ∈ D).card : ℝ) := by
  unfold reps
  exact_mod_cast sum_card_fiberwise_eq_card_filter (A ×ˢ A) D (fun q => q.1 - q.2)

omit [Fintype G] in
private lemma repLe (A : Finset G) (d : G) : (reps A d).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro q h
    exact (mem_product.mp (mem_filter.mp h).1).1
  · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz e
    change x = z at e
    subst z
    have h : x-y = x-w := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    simp [sub_right_injective h]

private lemma popBound (A D : Finset G) (u : ℝ) (h : D ⊆ pop A u) :
    D.card * u ≤ (A.card : ℝ)^2 := by
  rw [← constSum]
  refine (sum_le_sum (g := fun d => ((reps A d).card : ℝ))
    (fun d hd => (mem_filter.mp (h hd)).2)).trans ?_
  rw [repSum, sq]
  exact_mod_cast (card_filter_le (A ×ˢ A) (fun q => q.1 - q.2 ∈ D)).trans_eq
    (card_product _ _)

private def row (A D : Finset G) (z : G) := A.filter fun x => x-z ∈ D

set_option maxHeartbeats 500000 in
private lemma manyEdges (A : Finset G) (N d : ℝ)
    (hN : 0 < N) (ha : A.card ≤ N)
    (he : 2*d*N^3 ≤ ∑ x : G, ((reps A x).card : ℝ)^2) :
    d*N^2 ≤ ∑ z ∈ A, ((row A (pop A (d*N)) z).card : ℝ) := by
  let D := pop A (d*N)
  have hsum : (∑ x : G, ((reps A x).card : ℝ)) = (A.card : ℝ)^2 := by
    rw [repSum]
    simp [sq]
  have hrow : (∑ x ∈ D, ((reps A x).card : ℝ)) =
      ∑ z ∈ A, ((row A D z).card : ℝ) := by
    rw [repSum]
    simp only [row, card_filter, sum_product, Nat.cast_sum]
    rw [sum_comm]
  have hd : 0 < d ∨ d ≤ 0 := lt_or_ge 0 d
  rcases hd with hd|hd
  · have aux : 2*d*N^3 ≤ ∑ x : G, (d*N*((reps A x).card : ℝ) +
        if x ∈ D then N*((reps A x).card : ℝ) else 0) := by
      apply he.trans
      apply sum_le_sum
      intro x _
      have hl : ((reps A x).card : ℝ) ≤ N :=
        (Nat.cast_le.mpr (repLe A x)).trans ha
      split
      · nlinarith [mul_nonneg (show 0 ≤ d*N by positivity)
          (Nat.cast_nonneg (α := ℝ) (reps A x).card)]
      · next h =>
          have ht : ((reps A x).card : ℝ) < d*N :=
            lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
          nlinarith
    rw [sum_add_distrib, ← mul_sum, hsum, ← sum_filter, filter_mem_eq_inter,
      univ_inter, ← mul_sum, hrow] at aux
    have hl : d*N*(A.card : ℝ)^2 ≤ d*N*N^2 := by gcongr
    apply le_of_mul_le_mul_left _ hN
    change N * _ ≤ N * (∑ z ∈ A, ((row A D z).card : ℝ))
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)).trans (by positivity)

private def bad (S E : Finset G) (x : G) := S.filter fun y => x-y ∉ E

private lemma badSum (A D : Finset G) (u : ℝ) (hu : 0 ≤ u) :
    (∑ z ∈ A, ∑ x ∈ row A D z, ((bad (row A D z) (pop D u) x).card : ℝ))
      ≤ (A.card : ℝ)^2 * u := by
  let E := pop D u
  let C := fun x y => A.filter fun z => x-z ∈ D ∧ y-z ∈ D ∧ x-y ∉ E
  have hc (x y : G) : ((C x y).card : ℝ) ≤ u := by
    by_cases h : x-y ∈ E
    · simpa [C,h] using hu
    have ht : ((reps D (x-y)).card : ℝ) < u :=
      lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
    refine le_trans (Nat.cast_le.mpr ?_) ht.le
    apply card_le_card_of_injOn (fun z => (x-z,y-z))
    · intro z hz
      obtain ⟨hx,hy,_⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, by dsimp; abel⟩
    · intro a _ b _ he
      exact sub_right_injective (show x-a = x-b from congrArg Prod.fst he)
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A, ((C x y).card : ℝ) := by
      simp only [C, E, bad, row, filter_filter, card_filter, Nat.cast_sum, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      by_cases h : x-y ∈ D <;> simp [h]
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, u := sum_le_sum fun x _ => sum_le_sum fun y _ => hc x y
    _ = _ := by simp [sq, mul_assoc]

private lemma denseRow (A D : Finset G) (N d : ℝ) (hN : 0 < N) (hd : 0 < d)
    (ha : A.card ≤ N) (he : d*N^2 ≤ ∑ z ∈ A, ((row A D z).card : ℝ)) :
    ∃ S ⊆ A, d*N/2 ≤ S.card ∧
      16 * (∑ x ∈ S, ((bad S (pop D (d^2*N/32)) x).card : ℝ)) ≤ (S.card : ℝ)^2 := by
  let u := d^2*N/32
  let b := fun z => ∑ x ∈ row A D z, ((bad (row A D z) (pop D u) x).card : ℝ)
  let f := fun z => ((row A D z).card : ℝ)^2 - 16*b z
  have hb : (∑ z ∈ A, b z) ≤ N^2*u := (badSum A D u (by unfold u; positivity)).trans
    (by unfold u; gcongr)
  have h1 : A.card * (d*N)^2 ≤ N * (d*N)^2 := by gcongr
  have hf : A.card * ((d*N/2)^2) ≤ ∑ z ∈ A, f z := by
    calc
      _ ≤ ∑ z ∈ A, (2*d*N*((row A D z).card : ℝ) - (d*N)^2 - 16*b z) := by
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, constSum, ← mul_sum]
        unfold u at hb
        linarith [show 0 ≤ d^2*N^3 by positivity, mul_le_mul_of_nonneg_left he (show 0 ≤ 2*d*N by positivity)]
      _ ≤ _ := by
        apply sum_le_sum
        intro z _
        unfold f
        nlinarith [sq_nonneg (((row A D z).card : ℝ) - d*N)]
  have hne : A.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at he
    exact (by positivity : 0 < d*N^2).not_ge he
  obtain ⟨z,hz,hf'⟩ := pick A hne f _ hf
  have hb' : 0 ≤ b z := by unfold b; positivity
  unfold f at hf'
  refine ⟨row A D z, filter_subset _ _, ?_, ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) (row A D z).card]
  · change 16*b z ≤ _
    linarith [sq_nonneg (d*N/2)]

private lemma shrink (S E : Finset G)
    (hb : 16 * (∑ x ∈ S, ((bad S E x).card : ℝ)) ≤ (S.card : ℝ)^2)
    (hs : 0 < (S.card : ℝ)) :
    ∃ T ⊆ S, (S.card : ℝ)/2 ≤ T.card ∧ T-T ⊆ pop E (S.card/2 : ℝ) := by
  let P := fun x => 4 * ((bad S E x).card : ℝ) ≤ S.card
  let T := S.filter P
  let U := S.filter fun x => ¬ P x
  have hu : (U.card : ℝ) * S.card ≤ 4 * (∑ x ∈ S, ((bad S E x).card : ℝ)) := by
    rw [← constSum, mul_sum]
    refine (sum_le_sum (s := U) (g := fun x => 4 * ((bad S E x).card : ℝ))
      (fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  refine ⟨T, filter_subset _ _, ?_, ?_⟩
  · have hp : (T.card : ℝ) + U.card = S.card := part S P
    apply le_of_mul_le_mul_right _ hs
    linarith [sq_nonneg (S.card : ℝ), congrArg (· * (S.card : ℝ)) hp]
  · intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    have hx' : 4 * ((bad S E x).card : ℝ) ≤ S.card := (mem_filter.mp hx).2
    have hy' : 4 * ((bad S E y).card : ℝ) ≤ S.card := (mem_filter.mp hy).2
    let W := S \ (bad S E x ∪ bad S E y)
    have hw : (S.card : ℝ) ≤ (W.card : ℝ) + ((bad S E x).card + (bad S E y).card : ℝ) := by
      have h : S ⊆ W ∪ (bad S E x ∪ bad S E y) := by unfold W; grind
      exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    apply mem_filter.mpr
    refine ⟨mem_univ _, le_trans (b := (W.card : ℝ)) (by linarith) (Nat.cast_le.mpr ?_)⟩
    apply card_le_card_of_injOn (fun z => (x-z,y-z))
    · intro z hz
      simp [W, bad] at hz
      exact mem_filter.mpr ⟨mem_product.mpr (by dsimp; tauto), by dsimp; abel⟩
    · intro a _ b _ he
      exact sub_right_injective (show x-a = x-b from congrArg Prod.fst he)

private lemma bsg (A : Finset G) (N d : ℝ) (hN : 0 < N) (hd : 0 < d)
    (ha : A.card ≤ N) (he : 2*d*N^3 ≤ ∑ x : G, ((reps A x).card : ℝ)^2) :
    ∃ T ⊆ A, d*N/4 ≤ T.card ∧ ((T-T).card : ℝ) / T.card ≤ 16384 / d^10 := by
  let D := pop A (d*N)
  let E := pop D (d^2*N/32)
  obtain ⟨S,hS,hs,hb⟩ := denseRow A D N d hN hd ha (manyEdges A N d hN ha he)
  obtain ⟨T,hT,ht,ht'⟩ := shrink S E hb (by linarith [show 0 < d*N by positivity])
  have hT' : d*N/4 ≤ T.card := by linarith
  have ht0 : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hT'
  have hd' : D.card * d ≤ N := by
    apply le_of_mul_le_mul_right _ hN
    have aux : (A.card : ℝ)^2 ≤ N^2 := by gcongr
    linarith [popBound A D (d*N) (Subset.refl _)]
  have he' : E.card * d^4 ≤ 32*N := by
    apply le_of_mul_le_mul_right _ hN
    have h := popBound D E (d^2*N/32) (Subset.refl _)
    have aux : ((D.card : ℝ) * d)^2 ≤ N^2 := by gcongr
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg d)]
  have hsub : (T-T).card * (d*N/4) ≤ (E.card : ℝ)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : d*N/4 ≤ S.card/2)
      (Nat.cast_nonneg _)) (popBound E _ _ ht')
  refine ⟨T,hT.trans hS,hT',?_⟩
  rw [div_le_div_iff₀ ht0 (by positivity)]
  apply le_of_mul_le_mul_right _ hN
  have aux : ((E.card : ℝ) * d^4)^2 ≤ (32*N)^2 := by gcongr
  have hfinal : (T-T).card * d^9 ≤ 4096*N := by
    apply le_of_mul_le_mul_right _ hN
    linarith [mul_le_mul_of_nonneg_right hsub (show 0 ≤ d^8 by positivity)]
  linarith [mul_le_mul_of_nonneg_right hfinal (show 0 ≤ d*N by positivity),
    mul_le_mul_of_nonneg_right hT' hN.le]

end Graph

private lemma vcard : Fintype.card (VSpace p n) = p^n := by
  simp [VSpace, ZMod.card]

private lemma dotAdd (x y z : VSpace p n) :
    dotV (x+y) z = dotV x z + dotV y z := by
  simp [dotV, add_mul, sum_add_distrib]

private lemma dotNeg (x y : VSpace p n) : dotV (-x) y = -dotV x y := by
  simp [dotV, sum_neg_distrib]

private lemma dotSub (x y z : VSpace p n) :
    dotV (x-y) z = dotV x z - dotV y z := by
  simp [sub_eq_add_neg, dotAdd, dotNeg]

omit [Fact p.Prime] in
private lemma dotComm (x y : VSpace p n) : dotV x y = dotV y x := by
  simp [dotV, mul_comm]

private lemma hyperplane (x : VSpace p n) (hx : x ≠ 0) :
    p * (univ.filter fun z => dotV x z = 0).card ≤ Fintype.card (VSpace p n) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let v : ZMod p → VSpace p n := fun c => Pi.single i c
  have hv (c : ZMod p) : dotV x (v c) = x i * c := by
    simp [dotV, v, Pi.single_apply]
  nth_rw 1 [← ZMod.card p]
  rw [← card_univ, ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun q => q.2 + v q.1) (by intros a _; exact mem_univ _)
  rintro ⟨a,y⟩ hy ⟨b,z⟩ hz he
  have h1 : dotV x y = 0 := (mem_filter.mp (mem_product.mp hy).2).2
  have h2 : dotV x z = 0 := (mem_filter.mp (mem_product.mp hz).2).2
  change y + v a = z + v b at he
  have h := congrArg (dotV x) he
  rw [dotComm x, dotAdd, dotComm y, dotComm (v a), h1, hv, dotComm x (z + _),
    dotAdd, dotComm z, dotComm (v b), h2, hv, zero_add, zero_add] at h
  have hab := mul_left_cancel₀ hi h
  subst b
  exact Prod.ext rfl (add_right_cancel he)

private lemma cutBad (D : Finset (VSpace p m)) (h0 : 0 ∉ D) :
    ∃ z, p * (D.filter fun x => dotV x z = 0).card ≤ D.card := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun z _ => h z)
  rw [sum_const, smul_eq_mul, ← mul_sum] at hlt
  simp only [card_filter] at hlt
  rw [sum_comm, mul_sum] at hlt
  have hle := sum_le_sum (s := D) (fun x hx => hyperplane x (by rintro rfl; contradiction))
  simp only [card_filter, sum_const, smul_eq_mul] at hle
  rw [card_univ, mul_comm (Fintype.card _)] at hlt
  exact hlt.not_ge hle

private lemma cutFiber (S : Finset (VSpace p n)) (f : VSpace p n → ZMod p) :
    ∃ a, S.card ≤ p * (S.filter fun x => f x = a).card := by
  obtain ⟨a,ha,hm⟩ := exists_max_image univ
    (fun a => (S.filter fun x => f x = a).card) univ_nonempty
  refine ⟨a, ?_⟩
  have h := sum_le_sum hm
  rw [sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul, card_univ, ZMod.card] at h
  simpa using h

private def covers (f : VSpace p n → VSpace p m) (S : Finset (VSpace p n))
    (D : Finset (VSpace p m)) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ g ∈ S,
    a+b+c = d+e+g → f a+f b+f c ≠ f d+f e+f g →
      f a+f b+f c - (f d+f e+f g) ∈ D

/- One random linear functional per step. Its kernel removes all but at most
one p-th of the remaining vertical differences. Keep a largest affine fiber. -/
private lemma removeVertical (hp : 5 ≤ p) (f : VSpace p n → VSpace p m)
    (S : Finset (VSpace p n)) (D : Finset (VSpace p m)) (h0 : 0 ∉ D)
    (hc : covers f S D) :
    ∃ U ⊆ S, S.card ≤ p * max 1 D.card * U.card ∧ TripleExactOn U f := by
  by_cases h : D.card = 0
  · refine ⟨S, Subset.rfl, Nat.le_mul_of_pos_left _ (by positivity), ?_⟩
    intro a ha b hb c hc' d hd e he g hg hq
    by_contra hn
    exact (card_pos.mpr ⟨_,hc a ha b hb c hc' d hd e he g hg hq hn⟩).ne' h
  obtain ⟨z,hz⟩ := cutBad D h0
  obtain ⟨k,hk⟩ := cutFiber S (fun x => dotV (f x) z)
  let T := S.filter fun x => dotV (f x) z = k
  let E := D.filter fun x => dotV x z = 0
  have hE : E.card < D.card := by
    change p * E.card ≤ D.card at hz
    have := (Nat.mul_le_mul_right E.card hp).trans hz
    omega
  have ht : covers f T E := by
    intro a ha b hb c hc' d hd e he g hg hq hn
    simp only [T, mem_filter] at ha hb hc' hd he hg
    refine mem_filter.mpr ⟨hc a ha.1 b hb.1 c hc'.1 d hd.1 e he.1 g hg.1 hq hn, ?_⟩
    simp [dotSub, dotAdd, ha.2, hb.2, hc'.2, hd.2, he.2, hg.2]
  obtain ⟨U,hU,hu,hf⟩ := removeVertical hp f T E
    (fun he => h0 (mem_filter.mp he).1) ht
  by_cases hem : E.card = 0
  · refine ⟨T, filter_subset _ _, hk.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
      (by omega : 0 < max 1 D.card))), ?_⟩
    intro a ha b hb c hc' d hd e he g hg hq
    by_contra hn
    exact (card_pos.mpr ⟨_,ht a ha b hb c hc' d hd e he g hg hq hn⟩).ne' hem
  refine ⟨U,hU.trans (filter_subset _ _),hk.trans ?_,hf⟩
  rw [max_eq_right (by omega : 1 ≤ E.card)] at hu
  rw [mul_assoc]
  exact Nat.mul_le_mul_left p (hu.trans
    (Nat.mul_le_mul_right _ (hz.trans (le_max_right _ _))))
termination_by D.card

private lemma graphEnergy {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (B : Finset G) (f : G → H) :
    ((quads B (fun a b c d => f a + f d = f b + f c)).card : ℝ) ≤
    ∑ x : G × H, ((reps (B.image fun a => (a,f a)) x).card : ℝ)^2 := by
  let Q := quads B (fun a b c d => f a + f d = f b + f c)
  let F := fun x => (x,f x)
  let A := B.image F
  let L := fun q : Four G => F q.1 - F q.2.1
  have hq : Q.card ≤ ∑ x : G × H, (reps A x).card ^ 2 := by
    calc
      _ = ∑ x : G × H, (Q.filter fun q => L q = x).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        rw [sq, ← card_product]
        apply card_le_card_of_injOn
          (fun q => ((F q.1,F q.2.1),(F q.2.2.1,F q.2.2.2)))
        · rintro ⟨a,b,c,d⟩ h
          simp only [mem_coe, Q, quads, mem_filter, mem_product, L] at h
          obtain ⟨⟨⟨ha,hb,hc,hd⟩,h1,h2⟩,hx⟩ := h
          have hh : F c - F d = F a - F b := by
            apply Prod.ext <;> simp only [F, Prod.fst_sub, Prod.snd_sub] <;>
              rw [sub_eq_sub_iff_add_eq_add, add_comm] <;> symm <;> assumption
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_image_of_mem F ha,mem_image_of_mem F hb⟩,hx⟩,
            mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem F hc,mem_image_of_mem F hd⟩,
              hh.trans hx⟩⟩
        · rintro ⟨a,b,c,d⟩ _ ⟨e,g,i,j⟩ _ he
          simp only [F, Prod.mk.injEq] at he ⊢
          tauto
  exact_mod_cast hq

/- Translate each vertical element of 3T - 3T by each point of the graph T.
The first coordinate recovers the graph point, giving an injection into 4T - 3T. -/
private lemma verticalSize (f : VSpace p n → VSpace p m)
    (S : Finset (VSpace p n)) (hs : S.Nonempty)
    (T : Finset (VSpace p n × VSpace p m)) (ht : T = S.image fun x => (x,f x)) :
    ∃ D : Finset (VSpace p m), 0 ∉ D ∧ covers f S D ∧
      (max 1 D.card : ℕ) ≤ (((T-T).card : ℝ) / T.card)^7 := by
  let V := univ.filter fun y : VSpace p m => ((0,y) : VSpace p n × VSpace p m) ∈
    (3 : ℕ) • T - (3 : ℕ) • T
  have hF (x) (hx : x ∈ S) : (x,f x) ∈ T := ht.symm ▸ mem_image_of_mem _ hx
  have ht3 (a b c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
      (a+b+c,f a+f b+f c) ∈ (3 : ℕ) • T := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul]
    exact add_mem_add (add_mem_add (hF a ha) (hF b hb)) (hF c hc)
  obtain ⟨x,hx⟩ := hs
  have hv : 0 ∈ V := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa only [sub_self, Prod.mk_zero_zero] using sub_mem_sub (ht3 x x x hx hx hx) (ht3 x x x hx hx hx)⟩
  refine ⟨V.erase 0, notMem_erase _ _, ?_, ?_⟩
  · intro a ha b hb c hc d hd e he g hg hq hn
    refine mem_erase.mpr ⟨sub_ne_zero.mpr hn, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h := sub_mem_sub (ht3 a b c ha hb hc) (ht3 d e g hd he hg)
    rwa [Prod.mk_sub_mk, hq, sub_self] at h
  have hi : V.card * T.card ≤ ((4 : ℕ) • T - (3 : ℕ) • T).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun q => (0,q.1) + q.2)
    · rintro ⟨v,a,b⟩ h
      obtain ⟨hv',ha⟩ := mem_product.mp h
      obtain ⟨y,hy,z,hz,he⟩ := mem_sub.mp (mem_filter.mp hv').2
      rw [show (4 : ℕ) = 3 + 1 by rfl, succ_nsmul]
      change (0,v) + (a,b) ∈ _
      rw [← he, sub_add_eq_add_sub]
      exact sub_mem_sub (add_mem_add hy ha) hz
    · rintro ⟨u,a,b⟩ h ⟨v,c,d⟩ k e
      have h1 := (mem_product.mp h).2
      have h2 := (mem_product.mp k).2
      rw [ht] at h1 h2
      simp at h1 h2
      simp at e
      grind
  have ht0 : T.Nonempty := ⟨_,hF x hx⟩
  have hr := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ht0 T 4 3)
  push_cast at hr
  have hl : max 1 (V.erase 0).card ≤ V.card :=
    max_le (card_pos.mpr ⟨0,hv⟩) (card_le_card (erase_subset _ _))
  apply le_trans (Nat.cast_le.mpr hl)
  apply le_of_mul_le_mul_right _ (show 0 < (T.card : ℝ) by exact_mod_cast card_pos.mpr ht0)
  exact le_trans (by exact_mod_cast hi) hr

private lemma numerical (P N ε U : ℝ) (hp : 5 ≤ P) (hn : 0 < N)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (h : ε/2*N/4 ≤ P * (16384 / (ε/2)^10)^7 * U) :
    P ^ (-(300 : ℝ)) * ε^85 * N ≤ U := by
  have hp0 : 0 < P := by linarith
  rw [Real.rpow_neg hp0.le, show (300 : ℝ) = ↑(300 : ℕ) by norm_num, Real.rpow_natCast]
  apply le_of_mul_le_mul_left _ (show 0 < P * (16384 / (ε/2)^10)^7 by positivity)
  refine le_trans ?_ h
  have hp' : (2 : ℝ)^171 ≤ P^299 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 171 ≤ 299)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ P) _)
  have he' : ε^14 ≤ 1 := pow_le_one₀ he.le he1
  calc
    _ = ε/2*N/4 * ((2:ℝ)^171 * ε^14 / P^299) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      ((mul_le_of_le_one_right (by positivity) he').trans hp'))

theorem triple_exact_from_quadruples (hp : 5 ≤ p) (B : Finset (VSpace p n))
    (φ : VSpace p n → VSpace p m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : ε * ((p : ℝ)^n)^3 ≤
      ((quads B (fun a b c d => φ a + φ d = φ b + φ c)).card : ℝ)) :
    ∃ B' ⊆ B, (p : ℝ)^(-(300 : ℝ)) * ε^(85 : ℕ) * (p : ℝ)^n ≤ B'.card ∧
      TripleExactOn B' φ := by
  let F := fun x => (x,φ x)
  let A := B.image F
  have hN : 0 < (p : ℝ)^n := by positivity
  have ha : (A.card : ℝ) ≤ (p : ℝ)^n := by
    exact_mod_cast card_image_le.trans ((card_le_univ B).trans_eq vcard)
  obtain ⟨T,hT,hl,hu⟩ := bsg A _ (ε/2) hN (by positivity) ha
    (by rw [show 2*(ε/2) = ε by ring]; exact hq.trans (graphEnergy B φ))
  let S := B.filter fun x => F x ∈ T
  have ht : T = S.image F := by
    ext q
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hT h)
      exact mem_image_of_mem F (mem_filter.mpr ⟨ha,h⟩)
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
  have hs : (ε/2)*(p : ℝ)^n/4 ≤ S.card :=
    hl.trans (Nat.cast_le.mpr (ht ▸ card_image_le))
  have hs0 : S.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hs))
  obtain ⟨D,h0,hc,hd⟩ := verticalSize φ S hs0 T ht
  obtain ⟨U,hU,hsize,hf⟩ := removeVertical hp φ S D h0 hc
  refine ⟨U,hU.trans (filter_subset _ _), numerical _ _ _ _
    (by exact_mod_cast hp) hN hε hε1 ?_,hf⟩
  refine hs.trans ((Nat.cast_le.mpr hsize).trans ?_)
  rw [Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hd.trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu 7))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

section Average
variable {I J : Type} [Fintype I] [Fintype J]

private def av (f : I → ℝ) := (∑ i, f i) / Fintype.card I
open Classical in
private def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] private lemma bitYes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] private lemma bitNo {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
private lemma bitNN (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
private lemma bitLe (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num
private lemma bitMono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bitYes hp, bitYes (h hp)]
  · rw [bitNo hp]; exact bitNN _

private lemma bitAnd (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> by_cases k : Q <;> simp [bit,h,k]

private lemma avBit (P : I → Prop) [DecidablePred P] :
    av (fun x => bit (P x)) = ((univ.filter P).card : ℝ) / Fintype.card I := by
  unfold av bit
  congr 1
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

private lemma avMono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

private lemma avNN {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

private lemma avConst [Nonempty I] (c : ℝ) : av (fun _ : I => c) = c := by
  rw [av,constSum,card_univ,mul_div_cancel_left₀ _ (by positivity)]

private lemma avAdd (f g : I → ℝ) :
    av (fun i => f i + g i) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]

private lemma avMul (a : ℝ) (f : I → ℝ) :
    av (fun i => a * f i) = a * av f := by
  simp only [av,← mul_sum,mul_div_assoc]

private lemma avSwap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

private lemma avProd (f : I → J → ℝ) :
    av (fun q : I × J => f q.1 q.2) = av (fun i => av (f i)) := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma avPi [DecidableEq I] (f : I → J → ℝ) :
    av (fun z : I → J => ∏ i, f i (z i)) = ∏ i, av (f i) := by
  simp only [av,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

private lemma selectAv [Nonempty I] (f : I → ℝ) :
    ∃ i, av f ≤ f i := by
  obtain ⟨i,_,h⟩ := pick univ univ_nonempty f (av f)
    (by rw [av,card_univ,mul_div_cancel₀ _ (by positivity)])
  exact ⟨i,h⟩

private lemma avPow [Nonempty I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    (av f)^k ≤ av fun i => (f i)^k := by
  have h := (convexOn_pow k).map_sum_le (t := (univ : Finset I))
    (w := fun _ => (Fintype.card I : ℝ)⁻¹) (p := f)
    (by intros; positivity) (by simp [Fintype.card_ne_zero]) (fun i _ => hf i)
  simp only [smul_eq_mul,← mul_sum] at h
  simpa only [av,div_eq_inv_mul] using h

end Average

section Fourier
variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

private def weight (f : Y → ℝ) (χ : AddChar Y ℂ) :=
  Complex.normSq (∑ y, (f y : ℂ) * χ y)

/- Fourier inversion for an unnormalized autocorrelation. Each weight is a norm square. -/
private lemma expansion (f : Y → ℝ) (h : Y) :
    (∑ χ : AddChar Y ℂ, (weight f χ : ℂ) * χ h) =
    (Fintype.card Y : ℂ) * ∑ y, (f y : ℂ) * f (y+h) := by
  classical
  calc
    _ = ∑ χ : AddChar Y ℂ, ∑ x : Y, ∑ y : Y,
        (f x : ℂ) * f y * χ (x+h-y) := by
      apply sum_congr rfl
      intro χ _
      rw [weight, ← Complex.mul_conj, map_sum, sum_mul, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro y _
      rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
      simp [mul_comm,mul_assoc]

private lemma fourierLower (f : Y → ℝ) (L : X →+ Y) :
    (av f)^2 ≤ av (fun t => av fun y => f y * f (y + L t)) := by
  classical
  let W := fun χ : AddChar Y ℂ =>
    if χ.compAddMonoidHom L = 0 then weight f χ * (Fintype.card X : ℝ) else 0
  have hw : (∑ χ, W χ) =
      (Fintype.card Y : ℝ) * ∑ t : X, ∑ y, f y * f (y+L t) := by
    apply Complex.ofReal_inj.mp
    push_cast
    rw [mul_sum]
    calc
      _ = ∑ χ : AddChar Y ℂ, ∑ t : X, (weight f χ : ℂ) * χ (L t) := by
        apply sum_congr rfl
        intro χ _
        rw [← mul_sum]
        have e : (∑ t, χ (L t)) =
            if χ.compAddMonoidHom L = 0 then (Fintype.card X : ℂ) else 0 :=
          AddChar.sum_eq_ite (χ.compAddMonoidHom L)
        rw [e]
        unfold W
        split <;> simp
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun t _ => expansion f (L t)
  have h0 : W 0 = (∑ y, f y)^2 * Fintype.card X := by
    have e : (0 : AddChar Y ℂ).compAddMonoidHom L = 0 := by ext; simp
    simp [W,e,weight,← Complex.ofReal_sum,Complex.normSq_ofReal,sq]
  have h := single_le_sum (f := W) (fun i _ => by
    unfold W weight
    split
    · exact mul_nonneg (Complex.normSq_nonneg _) (by positivity)
    · exact le_rfl) (mem_univ 0)
  rw [hw,h0] at h
  simp only [av,← sum_div]
  field_simp
  linarith

end Fourier

abbrev Config (G : Type) := G × G × G

def forms {G : Type} [AddCommGroup G] (q : Config G) : Fin 13 → G :=
  let a := q.1
  let b := q.2.1
  let t := q.2.2
  let c := -a-b
  ![a,b,c,-a,-b,-c,t,t+a,t-a,t+b,t-b,t+c,t-c]

def permPair {G : Type} [AddCommGroup G] (a b x y : G) : Prop :=
  let c := -a-b
  (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨ (x=a ∧ y=c) ∨
  (x=c ∧ y=a) ∨ (x=b ∧ y=c) ∨ (x=c ∧ y=b)

def configPair {G : Type} [AddCommGroup G] (q : Config G) (u v : G) : Prop :=
  ∃ x y, permPair q.1 q.2.1 x y ∧
    ((u=x ∧ v=y) ∨ (u=x ∧ v=q.2.2) ∨ (u=y ∧ v=q.2.2-y) ∨
      (u=x+y ∧ v=q.2.2-y))

section Directions
variable {G : Type} [AddCommGroup G]

private def formHom : Config G →+ (Fin 13 → G) where
  toFun := forms
  map_zero' := by ext i; fin_cases i <;> simp [forms]
  map_add' := by
    intro q r
    ext i
    fin_cases i <;> simp [forms] <;> abel

private lemma located (q : Config G) (u v : G) (h : configPair q u v) :
    (∃ i, forms q i = u) ∧ (∃ i, forms q i = v) ∧ (∃ i, forms q i = u+v) := by
  rcases q with ⟨a,b,t⟩
  let c := -a-b
  let P := fun x => ∃ i, forms (a,b,t) i = x
  have ha : P a ∧ P (-a) ∧ P (t+a) ∧ P (t-a) :=
    ⟨⟨0,rfl⟩,⟨3,rfl⟩,⟨7,rfl⟩,⟨8,rfl⟩⟩
  have hb : P b ∧ P (-b) ∧ P (t+b) ∧ P (t-b) :=
    ⟨⟨1,rfl⟩,⟨4,rfl⟩,⟨9,rfl⟩,⟨10,rfl⟩⟩
  have hc : P c ∧ P (-c) ∧ P (t+c) ∧ P (t-c) :=
    ⟨⟨2,rfl⟩,⟨5,rfl⟩,⟨11,rfl⟩,⟨12,rfl⟩⟩
  have ht : P t := ⟨6,rfl⟩
  obtain ⟨x,y,hxy,hp⟩ := h
  have he : P x ∧ P y ∧ P (x+y) ∧ P (t+x) ∧ P (t-y) := by
    have hab : P (a+b) := by rw [show a+b = -c by unfold c; abel]; exact hc.2.1
    have hac : P (a+c) := by rw [show a+c = -b by unfold c; abel]; exact hb.2.1
    have hbc : P (b+c) := by rw [show b+c = -a by unfold c; abel]; exact ha.2.1
    change (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨ (x=a ∧ y=c) ∨
      (x=c ∧ y=a) ∨ (x=b ∧ y=c) ∨ (x=c ∧ y=b) at hxy
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy]
    · exact ⟨ha.1,hb.1,hab,ha.2.2.1,hb.2.2.2⟩
    · exact ⟨hb.1,ha.1,add_comm a b ▸ hab,hb.2.2.1,ha.2.2.2⟩
    · exact ⟨ha.1,hc.1,hac,ha.2.2.1,hc.2.2.2⟩
    · exact ⟨hc.1,ha.1,add_comm a c ▸ hac,hc.2.2.1,ha.2.2.2⟩
    · exact ⟨hb.1,hc.1,hbc,hb.2.2.1,hc.2.2.2⟩
    · exact ⟨hc.1,hb.1,add_comm b c ▸ hbc,hc.2.2.1,hb.2.2.2⟩
  change P u ∧ P v ∧ P (u+v)
  dsimp only at hp
  rcases hp with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
  · exact ⟨he.1,he.2.1,he.2.2.1⟩
  · rw [add_comm x t]; exact ⟨he.1,ht,he.2.2.2.1⟩
  · rw [show y+(t-y) = t by abel]; exact ⟨he.2.1,he.2.2.2.2,ht⟩
  · rw [show x+y+(t-y) = t+x by abel]; exact ⟨he.2.2.1,he.2.2.2.2,he.2.2.2.1⟩

variable [Fintype G] [DecidableEq G]

def ends (S : Finset G) (h z : G) := z ∈ S ∧ z+h ∈ S
private def dens (S : Finset G) := (S.card : ℝ) / Fintype.card G
private def rho (S : Finset G) (h : G) := av (fun z => bit (ends S h z))

omit [DecidableEq G] in
private lemma rhoNeg (S : Finset G) (h : G) : rho S (-h) = rho S h := by
  unfold rho av
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight (-h))
  intro x
  simp [ends,and_comm]

omit [DecidableEq G] in
private lemma rhoNN (S : Finset G) (h : G) : 0 ≤ rho S h :=
  avNN fun _ => bitNN _

omit [DecidableEq G] in
private lemma rhoLe (S : Finset G) (h : G) : rho S h ≤ 1 :=
  (avMono (g := fun _ => 1) (fun _ => bitLe _)).trans_eq (avConst _)

/- Use the character group of the whole product space. Orthogonality keeps
the trivial character even for repeated or zero directions. Square via Jensen. -/
private lemma rhoProduct (S : Finset G) :
    dens S ^ 52 ≤ av fun q : Config G => ∏ i, rho S (forms q i)^2 := by
  let F := fun z : Fin 13 → G => ∏ i, bit (z i ∈ S)
  let R := fun q : Config G => ∏ i, rho S (forms q i)
  have hf : av F = (dens S)^13 := by
    rw [show av F = ∏ _i : Fin 13, av (fun x => bit (x ∈ S)) from
      avPi (fun (_ : Fin 13) x => bit (x ∈ S))]
    simp [avBit,dens,div_pow]
  have he (q : Config G) :
      av (fun y => F y * F (y + formHom q)) = R q := by
    unfold F R
    simp only [← prod_mul_distrib,Pi.add_apply]
    exact (avPi (fun i z => bit (z ∈ S) * bit (z + forms q i ∈ S))).trans
      (by simp only [rho,ends,bitAnd])
  have h := fourierLower F (formHom (G := G))
  simp_rw [hf,he] at h
  have hh := (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (avPow R (fun q => prod_nonneg fun i _ => rhoNN S _) 2)
  simpa only [R,← pow_mul,prod_pow] using hh

end Directions

section Representatives
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def repDir (h : G) :=
  let e := Fintype.equivFin G
  if e h ≤ e (-h) then h else -h

omit [DecidableEq G] in
private lemma repCases (h : G) : repDir h = h ∨ repDir h = -h := by
  unfold repDir
  dsimp
  split <;> simp

private lemma repNeg (h : G) : repDir (-h) = repDir h := by
  simp only [repDir, neg_neg]
  split <;> split
  · next h1 h2 => exact (Fintype.equivFin G).injective (le_antisymm h1 h2)
  · rfl
  · rfl
  · omega

def anchor (z : G → G) (h : G) :=
  if h = repDir h then z (repDir h) else z (repDir h) + repDir h

private lemma oriented (S : Finset G) (z : G → G) (h : G)
    (he : ends S (repDir h) (z (repDir h))) : ends S h (anchor z h) := by
  unfold anchor
  split
  · next hh => rw [← hh] at he ⊢; assumption
  · next hh =>
      have e := (repCases h).resolve_left (Ne.symm hh)
      exact ⟨he.2, by rw [add_assoc,show repDir h + h = 0 by rw [e,neg_add_cancel],add_zero]; exact he.1⟩

def endpoints (S : Finset G) (q : Config G) (z : G → G) (u : Fin 13 → G) :=
  ∀ i, ends S (repDir (forms q i)) (z (repDir (forms q i))) ∧
    ends S (forms q i) (u i)

private lemma allBit {I : Type} [Fintype I] (P : I → Prop) :
    bit (∀ i, P i) = ∏ i, bit (P i) := by
  classical
  by_cases h : ∀ i, P i
  · rw [bitYes h, prod_eq_one (fun i _ => bitYes (h i))]
  · rw [bitNo h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (bitNo hi)).symm

/- Each representative gets one sample, even when several positions use it.
Sampling at zero as well imposes an extra endpoint test and the matrix stays zero. -/
private lemma shared (S : Finset G) (d : Fin 13 → G) :
    (∏ i, rho S (d i)) ≤ av fun z : G → G =>
      bit (∀ i, ends S (repDir (d i)) (z (repDir (d i)))) := by
  let r := fun i => repDir (d i)
  let f := fun h z => bit (∀ i, r i = h → ends S h z)
  have eq (z : G → G) :
      bit (∀ i, ends S (repDir (d i)) (z (repDir (d i)))) = ∏ h, f h (z h) := by
    unfold f
    rw [← allBit]
    congr 1
    exact propext ⟨fun h a i hi => hi ▸ h i, fun h i => h (r i) i rfl⟩
  simp_rw [eq]
  rw [avPi, ← prod_fiberwise_of_maps_to (t := univ) (g := r) (fun _ _ => mem_univ _)]
  apply prod_le_prod₀
  · exact fun _ _ => prod_nonneg fun _ _ => rhoNN _ _
  intro a _
  by_cases h : ∃ i, r i = a
  · obtain ⟨i,hi⟩ := h
    have h1 : (∏ j ∈ univ.filter (fun j => r j = a), rho S (d j)) ≤
        ∏ j ∈ ({i} : Finset (Fin 13)), rho S (d j) :=
      prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr (mem_filter.mpr
        ⟨mem_univ _,hi⟩)) (fun _ _ => rhoNN _ _) (fun _ _ _ => rhoLe _ _)
    rw [prod_singleton] at h1
    have h2 : rho S (d i) = rho S a := by
      rw [← hi]
      unfold r
      rcases repCases (d i) with h|h
      · rw [h]
      · rw [h,rhoNeg]
    refine h1.trans (h2.le.trans ?_)
    exact avMono fun z => bitMono fun he _ _ => he
  · push Not at h
    have hf : f a = fun _ => 1 := by
      funext z
      exact bitYes fun i hi => (h i hi).elim
    rw [hf,avConst]
    exact prod_le_one₀ (fun _ _ => rhoNN _ _) (fun _ _ => rhoLe _ _)

private lemma endpointLower (S : Finset G) :
    dens S ^ 52 ≤ av fun q : Config G => av fun z : G → G =>
      av fun u : Fin 13 → G => bit (endpoints S q z u) := by
  refine (rhoProduct S).trans (avMono fun q => ?_)
  let d := forms q
  let A := fun z : G → G => ∀ i, ends S (repDir (d i)) (z (repDir (d i)))
  have he (z : G → G) : (av fun u => bit (endpoints S q z u)) =
      (∏ i, rho S (d i)) * bit (A z) := by
    have h (u : Fin 13 → G) : endpoints S q z u ↔
        A z ∧ ∀ i, ends S (d i) (u i) := forall_and
    have hx (u : Fin 13 → G) := allBit (fun i => ends S (d i) (u i))
    simp_rw [h,bitAnd,hx]
    rw [avMul,mul_comm]
    congr 1
    exact avPi (fun i x => bit (ends S (d i) x))
  simp_rw [he]
  rw [avMul,prod_pow,sq]
  exact mul_le_mul_of_nonneg_left (shared S d) (prod_nonneg fun _ _ => rhoNN _ _)

end Representatives

section Matrices

def totalMatrix (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (h : VSpace p n) : MatSpace p n :=
  let a := anchor z h
  if a ∈ B ∧ a+h ∈ B then M a - M (a+h) else 0

private lemma anchorNeg (hp : 5 ≤ p) (z : VSpace p n → VSpace p n) (h : VSpace p n) :
    anchor z (-h) = anchor z h + h := by
  by_cases he : -h = h
  · have h2 : (2 : ZMod p) ≠ 0 := by
      change (↑(2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hz : h = 0 := by
      apply (smul_eq_zero.mp (show (2 : ZMod p) • h = 0 by
        rw [two_smul]; exact (congrArg (· + h) he.symm).trans (neg_add_cancel _))).resolve_left h2
    simp [hz]
  unfold anchor
  rw [repNeg]
  rcases repCases h with hr|hr
  · rw [hr,ite_eq_right he,ite_eq_left rfl]
  · rw [hr,ite_eq_left rfl,ite_eq_right (Ne.symm he),add_assoc,neg_add_cancel,add_zero]

private lemma totalOdd (hp : 5 ≤ p) (B : Finset (VSpace p n))
    (M : VSpace p n → MatSpace p n) (z : VSpace p n → VSpace p n) (h : VSpace p n) :
    totalMatrix B M z (-h) = -totalMatrix B M z h := by
  simp only [totalMatrix,anchorNeg hp,add_neg_cancel_right]
  split_ifs <;> simp_all

private lemma totalSym (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (hM : ∀ h ∈ B, isSymMat (M h)) (z : VSpace p n → VSpace p n) (h : VSpace p n) :
    isSymMat (totalMatrix B M z h) := by
  intro x y
  simp only [totalMatrix]
  split
  · next he =>
      rw [LinearMap.sub_apply,LinearMap.sub_apply,dotSub,hM _ he.1,hM _ he.2]
      rw [dotComm x (_ - _), dotSub, dotComm _ x, dotComm _ x]
  · simp [dotV]

def defect (M : VSpace p n → MatSpace p n) (x y : VSpace p n) :=
  M x + M y - M (x+y)

def discrepancy (M M0 : VSpace p n → MatSpace p n) (h u : VSpace p n) :=
  M u - M (u+h) - M0 h

def goodSample (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (q : Config (VSpace p n))
    (u : Fin 13 → VSpace p n) (w : VSpace p n) :=
  endpoints B q z u ∧
  (∀ x y, configPair q x y → defect (totalMatrix B M z) x y w = 0) ∧
  ∀ i, discrepancy M (totalMatrix B M z) (forms q i) (u i) w = 0

private lemma endpointGood (B S : Finset (VSpace p n)) (hs : S ⊆ B)
    (M : VSpace p n → MatSpace p n) (w : VSpace p n)
    (ht : TripleExactOn S (fun h => M h w)) (q : Config (VSpace p n))
    (z : VSpace p n → VSpace p n) (u : Fin 13 → VSpace p n)
    (he : endpoints S q z u) : goodSample B M z q u w := by
  have ha (h : VSpace p n) (hh : ∃ i, forms q i = h) : ends S h (anchor z h) := by
    obtain ⟨i,rfl⟩ := hh
    exact oriented S z _ (he i).1
  have hm (h : VSpace p n) (hh : ∃ i, forms q i = h) :
      totalMatrix B M z h w = M (anchor z h) w - M (anchor z h + h) w := by
    have e := ha h hh
    simp only [totalMatrix,ite_eq_left (And.intro (hs e.1) (hs e.2)),LinearMap.sub_apply]
  refine ⟨fun i => ⟨⟨hs (he i).1.1,hs (he i).1.2⟩,hs (he i).2.1,hs (he i).2.2⟩,?_,?_⟩
  · intro x y hp
    obtain ⟨hx,hy,hxy⟩ := located q x y hp
    have h1 := ha x hx
    have h2 := ha y hy
    have h3 := ha (x+y) hxy
    have e := ht _ h1.1 _ h2.1 _ h3.2 _ h1.2 _ h2.2 _ h3.1 (by abel)
    rw [defect, LinearMap.sub_apply,LinearMap.add_apply,hm x hx,hm y hy,hm _ hxy]
    exact Eq.trans (by abel) (sub_eq_zero.mpr e)
  · intro i
    have h1 := ha (forms q i) ⟨i,rfl⟩
    have h2 := (he i).2
    have e := ht _ h2.1 _ h1.2 _ h1.1 _ h2.2 _ h1.1 _ h1.1 (by abel)
    rw [discrepancy,LinearMap.sub_apply,LinearMap.sub_apply,hm _ ⟨i,rfl⟩]
    exact Eq.trans (by abel) (sub_eq_zero.mpr e)

end Matrices

theorem memQuads {G : Type} [AddCommGroup G] {S : Finset G}
    {P : G → G → G → G → Prop} {q : Four G} :
    q ∈ quads S P ↔ q ∈ S ×ˢ S ×ˢ S ×ˢ S ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1 ∧
      P q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a,b,c,d⟩
  simp only [quads,mem_filter]

private lemma kernelAv (L : MatSpace p n) :
    (av fun w => bit (L w = 0)) = ((p : ℝ)^rk L)⁻¹ := by
  classical
  rw [avBit]
  have he : (univ.filter fun w => L w = 0).card = Fintype.card (LinearMap.ker L) := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [he,Module.card_eq_pow_finrank (K := ZMod p),
    Module.card_eq_pow_finrank (K := ZMod p) (V := VSpace p n),ZMod.card,← L.finrank_range_add_finrank_ker,
    pow_add]
  push_cast
  have hp0 := (Fact.out : p.Prime).pos
  unfold rk
  field_simp

private lemma avSum {X I : Type} [Fintype X] (S : Finset I) (f : I → X → ℝ) :
    av (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, av (f i) := by
  simp only [av,← sum_div]
  rw [sum_comm]

private lemma quadBound (B : Finset (VSpace p n))
    (P : VSpace p n → VSpace p n → VSpace p n → VSpace p n → Prop) :
    ((quads B P).card : ℝ) ≤ ((p : ℝ)^n)^3 := by
  have h : (quads B P).card ≤ (univ : Finset (Config (VSpace p n))).card := by
    apply card_le_card_of_injOn (fun q => (q.1,q.2.1,q.2.2.1)) (by intro q _; exact mem_univ _)
    rintro ⟨a,b,c,d⟩ hd ⟨a',b',c',d'⟩ hd' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have h1 : a+d = b+c := (memQuads.mp hd).2.1
    have h2 : a+d' = b+c := (memQuads.mp hd').2.1
    rw [add_left_cancel (h1.trans h2.symm)]
  rw [card_univ,show Fintype.card (Config (VSpace p n)) = (p^n)^3 by
    simp only [Config,Fintype.card_prod,vcard]; ring] at h
  exact_mod_cast h

private def exactRate (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (w : VSpace p n) :=
  ((quads B (fun a b c d => M a w + M d w = M b w + M c w)).card : ℝ) /
    ((p : ℝ)^n)^3

private lemma rateNN (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (w : VSpace p n) : 0 ≤ exactRate B M w := by unfold exactRate; positivity

private lemma rateLower (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (r : ℕ) (η : ℝ)
    (hq : η * ((p : ℝ)^n)^3 ≤
      ((quads B (fun a b c d => rk (M a + M d - M b - M c) ≤ r)).card : ℝ)) :
    η * ((p : ℝ)^r)⁻¹ ≤ av (exactRate B M) := by
  classical
  have hp0 := (Fact.out : p.Prime).pos
  let Q := quads B (fun a b c d => rk (M a + M d - M b - M c) ≤ r)
  let L := fun q : Four (VSpace p n) => M q.1 + M q.2.2.2 - M q.2.1 - M q.2.2.1
  let N := ((p : ℝ)^n)^3
  have hn : 0 < N := by unfold N; positivity
  have hu (w : VSpace p n) :
      (∑ q ∈ Q, bit (L q w = 0)) / N ≤ exactRate B M w := by
    apply div_le_div_of_nonneg_right _ hn.le
    have hh : (∑ q ∈ Q, bit (L q w = 0)) = ((Q.filter fun q => L q w = 0).card : ℝ) := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro i _
      unfold bit
      split <;> simp_all
    rw [hh]
    apply Nat.cast_le.mpr
    apply card_le_card
    rintro ⟨a,b,c,d⟩ h
    obtain ⟨hq',he⟩ := mem_filter.mp h
    obtain ⟨hb,h1,_⟩ := memQuads.mp hq'
    refine memQuads.mpr ⟨hb,h1,?_⟩
    simp only [L, LinearMap.sub_apply,LinearMap.add_apply,sub_eq_zero] at he
    exact sub_eq_iff_eq_add'.mp he
  apply le_trans _ (avMono hu)
  simp only [div_eq_inv_mul (b := N)]
  rw [avMul,avSum Q (fun q w => bit (L q w = 0))]
  have hh : Q.card * ((p : ℝ)^r)⁻¹ ≤ ∑ q ∈ Q, av (fun w => bit (L q w = 0)) := by
    rw [← constSum]
    apply sum_le_sum
    intro q hq'
    rw [kernelAv]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (show rk (L q) ≤ r from
        (memQuads.mp hq').2.2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le))
  rw [← div_eq_inv_mul,le_div_iff₀ hn,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

def scaleR (p r : ℕ) (η : ℝ) :=
  1 + (r : ℝ) + Real.log (1 / η) / Real.log (p : ℝ)

omit [Fact p.Prime] in
private lemma budget (hp : 5 ≤ p) (r : ℕ) (η : ℝ) (hη : 0 < η) (h1 : η ≤ 1) :
    3 * (p : ℝ)^(-(20002 * scaleR p r η)) ≤
    ((p : ℝ)^(-(300 : ℝ)) * (η * ((p : ℝ)^r)⁻¹)^85)^52 := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  let l := Real.logb (p : ℝ) (1/η)
  have hl : 0 ≤ l := Real.logb_nonneg hp1 ((le_div_iff₀ hη).mpr (by simpa))
  have hh : η * ((p : ℝ)^r)⁻¹ = (p : ℝ)^(-l + -(r : ℝ)) := by
    rw [Real.rpow_add hp0,Real.rpow_neg hp0.le,Real.rpow_neg hp0.le,
      Real.rpow_natCast,show (p : ℝ)^l = 1/η from Real.rpow_logb hp0 hp1.ne' (by positivity)]
    simp
  rw [hh,← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0,← Real.rpow_mul_natCast hp0.le]
  calc
    _ ≤ (p : ℝ)^((1 : ℝ) + -(20002 * scaleR p r η)) := by
      rw [Real.rpow_add hp0,Real.rpow_one]
      gcongr
      linarith
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      change 1 + -(20002 * (1 + (r : ℝ) + l)) ≤ _
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r]

private def mass (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (w : VSpace p n) :=
  av fun q : Config (VSpace p n) => av fun z : VSpace p n → VSpace p n =>
    av fun u : Fin 13 → VSpace p n => bit (goodSample B M z q u w)

private lemma massLower (hp : 5 ≤ p) (B : Finset (VSpace p n))
    (M : VSpace p n → MatSpace p n) (w : VSpace p n) :
    ((p : ℝ)^(-(300 : ℝ)) * (exactRate B M w)^85)^52 ≤ mass B M w := by
  have hp0 := (Fact.out : p.Prime).pos
  have hN : 0 < ((p : ℝ)^n)^3 := by positivity
  have he := rateNN B M w
  rcases he.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 85 ≠ 0),mul_zero,zero_pow (by decide : 52 ≠ 0)]
    exact avNN fun _ => avNN fun _ => avNN fun _ => bitNN _
  have hu : exactRate B M w ≤ 1 := (div_le_one hN).mpr (quadBound _ _)
  obtain ⟨S,hs,hl,ht⟩ := triple_exact_from_quadruples hp B (fun x => M x w)
    (exactRate B M w) h hu (by unfold exactRate; rw [div_mul_cancel₀ _ hN.ne'])
  have hd : (p : ℝ)^(-(300 : ℝ)) * (exactRate B M w)^85 ≤ dens S := by
    rw [dens,vcard,Nat.cast_pow]
    exact (le_div_iff₀ (by positivity)).mpr hl
  refine (pow_le_pow_left₀ (by positivity) hd 52).trans ((endpointLower S).trans ?_)
  exact avMono fun q => avMono fun z => avMono fun u =>
    bitMono (endpointGood B S hs M w ht q z u)

private lemma massAverage (hp : 5 ≤ p) (B : Finset (VSpace p n))
    (M : VSpace p n → MatSpace p n) (r : ℕ) (η : ℝ) (hη : 0 < η) (h1 : η ≤ 1)
    (hq : η * ((p : ℝ)^n)^3 ≤
      ((quads B (fun a b c d => rk (M a + M d - M b - M c) ≤ r)).card : ℝ)) :
    3 * (p : ℝ)^(-(20002 * scaleR p r η)) ≤ av (mass B M) := by
  let c := (p : ℝ)^(-(300 : ℝ))
  let f := fun w => c * (exactRate B M w)^85
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (w) : 0 ≤ f w := mul_nonneg hc (pow_nonneg (rateNN B M w) _)
  have hh : c * (η * ((p : ℝ)^r)⁻¹)^85 ≤ av f := by
    unfold f
    rw [avMul]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (rateLower B M r η hq) 85).trans (avPow _ (rateNN B M) 85)) hc
  exact (budget hp r η hη h1).trans ((pow_le_pow_left₀ (by positivity) hh 52).trans
    ((avPow f hf 52).trans (avMono (massLower hp B M))))

private lemma avCoord {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    (i : I) (f : X → ℝ) :
    av (fun u : I → X => f (u i)) = av f := by
  let g := fun j : I => fun x => if i = j then f x else (1 : ℝ)
  have h (u : I → X) : f (u i) = ∏ j, g j (u j) := by simp [g]
  have k (j : I) : av (g j) = if i = j then av f else 1 := by
    by_cases e : i = j
    · simp [g,e]
    · simp [g,e,avConst]
  simp_rw [h]
  rw [avPi]
  simp_rw [k]
  simp

private lemma rotateAv {W Q Z U : Type} [Fintype W] [Fintype Q] [Fintype Z] [Fintype U]
    (f : W → Q → Z → U → ℝ) :
    (av fun w => av fun q => av fun z => av fun u => f w q z u) =
    (av fun z => av fun q => av fun u => av fun w => f w q z u) := by
  have h (w : W) := avSwap (fun q z => av fun u => f w q z u)
  simp_rw [h]
  rw [avSwap]
  congr 1
  funext z
  rw [avSwap]
  congr 1
  funext q
  exact avSwap (fun w u => f w q z u)

open Classical in
def witnesses (B : Finset (VSpace p n)) (M M0 : VSpace p n → MatSpace p n)
    (k : ℕ) (h : VSpace p n) :=
  univ.filter fun u => ends B h u ∧ rk (discrepancy M M0 h u) ≤ k

theorem memWitnesses {B : Finset (VSpace p n)} {M M0 : VSpace p n → MatSpace p n}
    {k : ℕ} {h u : VSpace p n} :
    u ∈ witnesses B M M0 k h ↔
      u ∈ B ∧ u+h ∈ B ∧ rk (M u - M (u+h) - M0 h) ≤ k := by
  simp only [witnesses,mem_filter,mem_univ,true_and,ends,discrepancy,and_assoc]

def goodConfig (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (k : ℕ) (δ : ℝ) (q : Config (VSpace p n)) :=
  (∃ u, endpoints B q z u) ∧
  (∀ x y, configPair q x y → rk (defect (totalMatrix B M z) x y) ≤ k) ∧
  ∀ i, δ * (p : ℝ)^n ≤ ((witnesses B M (totalMatrix B M z) k (forms q i)).card : ℝ)

private def score (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (q : Config (VSpace p n)) (u : Fin 13 → VSpace p n) :=
  av fun w => bit (goodSample B M z q u w)

private lemma scoreLe (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (q : Config (VSpace p n)) (u : Fin 13 → VSpace p n) :
    score B M z q u ≤ 1 :=
  (avMono (g := fun _ => 1) (fun _ => bitLe _)).trans_eq (avConst _)

private lemma fromScore (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (q : Config (VSpace p n)) (u : Fin 13 → VSpace p n)
    (k : ℕ) (δ : ℝ) (hd : ((p : ℝ)^k)⁻¹ ≤ δ) (hs : δ < score B M z q u) :
    endpoints B q z u ∧
    (∀ x y, configPair q x y → rk (defect (totalMatrix B M z) x y) ≤ k) ∧
    ∀ i, u i ∈ witnesses B M (totalMatrix B M z) k (forms q i) := by
  have hp0 := (Fact.out : p.Prime).pos
  have hr (L : MatSpace p n) (hl : ∀ w, goodSample B M z q u w → L w = 0) :
      rk L ≤ k := by
    by_contra! h
    have h1 : score B M z q u ≤ av (fun w => bit (L w = 0)) :=
      avMono fun w => bitMono (hl w)
    rw [kernelAv] at h1
    exact hs.not_ge (h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀
      (by exact_mod_cast hp0) h.le)).trans hd))
  have he : endpoints B q z u := by
    by_contra hn
    have h1 : score B M z q u ≤ av (fun _ : VSpace p n => (0 : ℝ)) := by
      apply avMono
      intro w
      exact (bitNo (show ¬ goodSample B M z q u w from fun h => hn h.1)).le
    rw [avConst] at h1
    exact hs.not_ge (h1.trans (le_trans (by positivity) hd))
  refine ⟨he,fun x y h => hr _ (fun _ hg => hg.2.1 x y h),fun i => ?_⟩
  unfold witnesses
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨(he i).2,hr _ (fun _ hg => hg.2.2 i)⟩

/- A score above the kernel cutoff forces every rank bound simultaneously.
For each fixed position, average its witness indicator over the uniform coordinate. -/
private lemma fromAverage (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (z : VSpace p n → VSpace p n) (q : Config (VSpace p n))
    (k : ℕ) (δ : ℝ) (hd : ((p : ℝ)^k)⁻¹ ≤ δ)
    (ha : 2 * δ < av (score B M z q)) : goodConfig B M z k δ q := by
  have h0 : 0 ≤ δ := le_trans (by positivity) hd
  obtain ⟨u,hu⟩ := selectAv (score B M z q)
  obtain ⟨he,ht,_⟩ := fromScore B M z q u k δ hd (by linarith)
  refine ⟨⟨u,he⟩,ht,?_⟩
  intro i
  let T := witnesses B M (totalMatrix B M z) k (forms q i)
  have h : av (score B M z q) ≤ av (fun v : Fin 13 → VSpace p n => δ + bit (v i ∈ T)) := by
    apply avMono
    intro v
    by_cases hv : δ < score B M z q v
    · rw [bitYes (show v i ∈ T from (fromScore B M z q v k δ hd hv).2.2 i)]
      exact (scoreLe B M z q v).trans (le_add_of_nonneg_left h0)
    · exact (le_of_not_gt hv).trans (le_add_of_nonneg_right (bitNN _))
  rw [avAdd,avConst,avCoord i (fun x => bit (x ∈ T)),avBit,filter_mem_eq_inter,
    univ_inter,vcard,Nat.cast_pow] at h
  have hp0 := (Fact.out : p.Prime).pos
  apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^n)).mp
  change δ ≤ (T.card : ℝ) / (p : ℝ)^n
  linarith

private lemma extract (B : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n)
    (k : ℕ) (δ : ℝ) (hd : ((p : ℝ)^k)⁻¹ ≤ δ) (ha : 3 * δ ≤ av (mass B M)) :
    ∃ z : VSpace p n → VSpace p n, ∃ Ω : Finset (Config (VSpace p n)),
      ((p : ℝ)^n)^3 * δ ≤ Ω.card ∧ ∀ q ∈ Ω, goodConfig B M z k δ q := by
  classical
  let F := fun z => av fun q => av (score B M z q)
  have he : av (mass B M) = av F :=
    rotateAv (fun w q z u => bit (goodSample B M z q u w))
  obtain ⟨z,hz⟩ := selectAv F
  let P := goodConfig B M z k δ
  refine ⟨z,univ.filter P,?_,fun _ h => (mem_filter.mp h).2⟩
  have h0 : 0 ≤ δ := le_trans (by positivity) hd
  have hl : F z ≤ av (fun q => 2*δ + bit (P q)) := by
    apply avMono
    intro q
    by_cases h : 2*δ < av (score B M z q)
    · rw [bitYes (show P q from fromAverage B M z q k δ hd h)]
      have h1 : av (score B M z q) ≤ av (fun _ : Fin 13 → VSpace p n => (1 : ℝ)) :=
        avMono (scoreLe B M z q)
      rw [avConst] at h1
      linarith
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (bitNN _))
  rw [avAdd,avConst,avBit,show Fintype.card (Config (VSpace p n)) = (p^n)^3 by
    simp only [Config,Fintype.card_prod,vcard]; ring,Nat.cast_pow,Nat.cast_pow] at hl
  have hp0 := (Fact.out : p.Prime).pos
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  linarith

theorem build_triple_exact_config (hp : 5 ≤ p) (B : Finset (VSpace p n))
    (M : VSpace p n → MatSpace p n) (hM : ∀ h ∈ B, isSymMat (M h))
    (r : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hq : η * ((p : ℝ)^n)^3 ≤
      ((quads B (fun a b c d => rk (M a + M d - M b - M c) ≤ r)).card : ℝ)) :
    let R := 1 + (r : ℝ) + Real.log (1 / η) / Real.log (p : ℝ)
    ∃ (M0 : VSpace p n → MatSpace p n)
      (Ω : Finset (VSpace p n × VSpace p n × VSpace p n)) (r1 : ℕ) (ρ0 : ℝ),
      r1 ≤ Nat.ceil (20002 * R) ∧
      ((p : ℝ)^n)^3 * (p : ℝ)^(-(20002 * R)) ≤ (Ω.card : ℝ) ∧
      (p : ℝ)^(-(20002 * R)) ≤ ρ0 ∧
      (∀ h, M0 (-h) = -M0 h) ∧ (∀ h, isSymMat (M0 h)) ∧
      (∀ q ∈ Ω, ∀ x y, configPair q x y → rk (M0 x + M0 y - M0 (x+y)) ≤ r1) ∧
      (∀ q ∈ Ω, ∀ i, ρ0 * (p : ℝ)^n ≤ ((witnesses B M M0 r1 (forms q i)).card : ℝ)) ∧
      M0 0 = 0 ∧
      ∃ z, M0 = totalMatrix B M z ∧ ∀ q ∈ Ω, ∃ u, endpoints B q z u ∧
        ∀ i, u i ∈ witnesses B M M0 r1 (forms q i) := by
  let R := scaleR p r η
  let k := Nat.ceil (20002 * R)
  let δ := (p : ℝ)^(-(20002 * R))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hd : ((p : ℝ)^k)⁻¹ ≤ δ := by
    unfold δ
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hp1 (Nat.le_ceil _))
  obtain ⟨z,Ω,hΩ,hg⟩ := extract B M k δ hd (massAverage hp B M r η hη hη1 hq)
  refine ⟨totalMatrix B M z,Ω,k,δ,le_rfl,hΩ,le_rfl,totalOdd hp B M z,totalSym B M hM z,
    fun q h => (hg q h).2.1,fun q h => (hg q h).2.2,?_,z,rfl,?_⟩
  · simp [totalMatrix]
  · intro q h
    have hw (i : Fin 13) : (witnesses B M (totalMatrix B M z) k (forms q i)).Nonempty :=
      card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by unfold δ; positivity) ((hg q h).2.2 i)))
    choose u hu using hw
    obtain ⟨v,hv⟩ := (hg q h).1
    refine ⟨u,fun i => ⟨(hv i).1,?_⟩,hu⟩
    have hh := hu i
    simp only [witnesses,mem_filter] at hh
    exact hh.2.1

end Conjectures.BenGreen.U4Transfer.TripleExact
