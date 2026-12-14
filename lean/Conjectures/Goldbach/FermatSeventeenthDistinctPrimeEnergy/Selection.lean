import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Counting

-- PairCost
section
noncomputable section
namespace Energy44
open Finset
open scoped Classical

def Cost (P : Finset ℕ) (L : ℝ) : Prop :=
  ∀ e : Order6, ∀ s : Finset Row, s ⊆ rows P →
    (∀ x ∈ s, ∀ y ∈ s, first4 e x = first4 e y) → (s.card:ℝ) ≤ L

variable {x y : Row} {e : Order6} {K : ℕ} {P : Finset ℕ}

lemma eq4 (h : first4 e x = first4 e y) :
    x (e 0) = y (e 0) ∧ x (e 1) = y (e 1) ∧ x (e 2) = y (e 2) ∧ x (e 3) = y (e 3) :=
  ⟨term_inj (congrFun h 0),term_inj (congrFun h 1),term_inj (congrFun h 2),term_inj (congrFun h 3)⟩

lemma zeq (h : x ∈ rows P) (g : y ∈ rows P) (he : first4 e x = first4 e y) :
    zterm x (e 4)+zterm x (e 5) = zterm y (e 4)+zterm y (e 5) := by
  have hh := zorder e h
  have gg := zorder e g
  obtain ⟨h0,h1,h2,h3⟩ := eq4 he
  unfold zterm at *
  rw [h0,h1,h2,h3] at hh
  omega

lemma binary (e : Order6) (x : Row) :
    (x (e 4):ℤ)^17 + (if decide ((e 4).val < 3 ↔ (e 5).val < 3)
        then (x (e 5):ℤ)^17 else -(x (e 5):ℤ)^17) =
      if (e 4).val < 3 then zterm x (e 4)+zterm x (e 5)
      else -(zterm x (e 4)+zterm x (e 5)) := by
  by_cases h : (e 4).val < 3 <;> by_cases g : (e 5).val < 3 <;>
    simp [zterm,h,g] <;> ring

lemma boundPair (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K P, Band K P → Cost P (C * (K:ℝ)^ε) := by
  obtain ⟨C,hC,bnd⟩ := pairBound ε he
  refine ⟨C,hC,?_⟩
  intro K P B e s hsub hconst
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero]
    positivity
  let b := decide ((e 4).val < 3 ↔ (e 5).val < 3)
  let n := if (e 4).val < 3 then zterm x (e 4)+zterm x (e 5)
      else -(zterm x (e 4)+zterm x (e 5))
  have hnx : x (e 4) ≠ x (e 5) := fun h =>
    (show (4 : Slot) ≠ 5 by decide) (e.injective ((row_iff.mp (hsub hx)).2.1 h))
  have hn : n ≠ 0 := by
    have hpos (i : Slot) : 0 < (x i:ℤ)^17 :=
      pow_pos (by exact_mod_cast (B.hp _ ((row_iff.mp (hsub hx)).1 i)).1.pos) _
    have hne : (x (e 4):ℤ)^17 ≠ (x (e 5):ℤ)^17 := fun h =>
      hnx (by exact_mod_cast (show Odd 17 by decide).pow_injective h)
    unfold n zterm
    split_ifs <;> have hp := hpos (e 4) <;> have hq := hpos (e 5) <;> omega
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun y : Row => (y (e 4),y (e 5))) ?_ ?_))
    (bnd K P B.hk B.hp n b hn)
  · intro y hy
    have hm := (row_iff.mp (hsub hy)).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm _,hm _⟩,?_⟩
    exact (binary e y).trans (by rw [zeq (hsub hy) (hsub hx) (hconst y hy x hx)])
  · intro y hy z hz heq
    obtain ⟨h0,h1,h2,h3⟩ := eq4 (hconst y hy z hz)
    exact six e h0 h1 h2 h3 (congrArg Prod.fst heq) (congrArg Prod.snd heq)


variable {L : ℝ}

lemma Cost.count (h : Cost P L) (e : Order6) (s : Finset Row) (hsub : s ⊆ rows P)
    (t : Finset (Fin 4 → ℚ)) (ht : ∀ x ∈ s, first4 e x ∈ t) :
    (s.card : ℝ) ≤ (t.card : ℝ) * L := by
  refine Fibre.countR (first4 e) ht ?_
  intro f _
  refine h e _ ((filter_subset _ _).trans hsub) ?_
  intro a ha b hb
  exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

lemma Cost.four (h : Cost P L) (s : Finset Row) (hsub : s ⊆ rows P)
    (i j k l : Slot) (a : i ≠ j) (b : i ≠ k) (c : i ≠ l)
    (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (hconst : ∀ x ∈ s, ∀ y ∈ s, x i=y i ∧ x j=y j ∧ x k=y k ∧ x l=y l) :
    (s.card : ℝ) ≤ L := by
  obtain ⟨u,hi,hj,hk,hl⟩ := extend4 i j k l a b c d e f
  apply h u s hsub
  intro x hx y hy
  obtain ⟨h0,h1,h2,h3⟩ := hconst x hx y hy
  simp only [first4,term,hi,hj,hk,hl,h0,h1,h2,h3]

open MvPolynomial

def vals (P : Finset ℕ) : Finset ℚ :=
  P.image (fun x : ℕ => (x:ℚ)^17) ∪ P.image (fun x : ℕ => -(x:ℚ)^17)

lemma vals_size (P : Finset ℕ) : (vals P).card ≤ 2 * P.card :=
  (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul P.card).symm)

lemma mem_vals (hx : x ∈ rows P) (i : Slot) : term x i ∈ vals P := by
  have hi := (row_iff.mp hx).1 i
  unfold term sign vals
  split
  · rw [one_mul]
    exact mem_union_left _ (mem_image_of_mem _ hi)
  · rw [neg_one_mul]
    exact mem_union_right _ (mem_image_of_mem _ hi)

abbrev FourPoly := MvPolynomial (Fin 4) ℚ
def zeros (F : FourPoly) (S : Finset ℚ) : Finset (Fin 4 → ℚ) :=
  (Fintype.piFinset fun _ => S).filter fun x => eval x F = 0

lemma zero_card (F : FourPoly) (hF : F ≠ 0) (S : Finset ℚ) :
    (zeros F S).card ≤ F.totalDegree * S.card^3 := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · have he : zeros F ∅ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      notMem_empty _ (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 0)
    rw [he,card_empty]
    exact Nat.zero_le _
  have hq := MvPolynomial.schwartz_zippel_totalDegree hF S
  have hs : 0 < (S.card:ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr h)
  have hh := (div_le_div_iff₀ (pow_pos hs 4) hs).mp hq
  rw [pow_succ, ← mul_assoc] at hh
  have he : ((zeros F S).card:ℚ≥0) ≤ (F.totalDegree:ℚ≥0) * (S.card:ℚ≥0)^3 :=
    le_of_mul_le_mul_right hh hs
  exact_mod_cast he

theorem sparsePoly (e : Order6) (F : FourPoly) (hF : F ≠ 0) :
    Sparse (fun x => eval (first4 e x) F = 0) := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := boundPair ε he
  refine ⟨((F.totalDegree:ℝ)+1)*8*C, by positivity,?_⟩
  intro K P B
  let s := restrict P (fun x => eval (first4 e x) F = 0)
  have zc : (zeros F (vals P)).card ≤ (F.totalDegree+1)*(2*P.card)^3 :=
    (zero_card F hF _).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (vals_size P) _))
  refine ((hb K P B).count e s (fun _ hx => (mem_restrict.mp hx).1) (zeros F (vals P)) ?_).trans ?_
  · intro x hx
    obtain ⟨hm,hx'⟩ := mem_restrict.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hx'⟩
    intro i
    fin_cases i <;> exact mem_vals hm _
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr zc) (by positivity)).trans_eq ?_
    push_cast
    ring

end Energy44

end
end

-- Rich
section
noncomputable section
namespace Energy44
open Finset
open scoped Classical

structure Valid (x : Row) : Prop where
  prime : ∀ i, (x i).Prime
  inj : Function.Injective x
  he : ∑ i, term x i = 0

variable {K : ℕ} {P : Finset ℕ} {x y : Row} {L : ℝ}

lemma valid_of_row (B : Band K P) (h : x ∈ rows P) : Valid x :=
  ⟨fun i => (B.hp _ ((row_iff.mp h).1 i)).1,(row_iff.mp h).2.1,(row_iff.mp h).2.2⟩

lemma Sparse.all (R : Row → Prop) (h : Sparse R) (h' : ∀ x, Valid x → R x) :
    Sparse (fun _ => True) := by
  intro ε he
  obtain ⟨C,hC,b⟩ := h ε he
  refine ⟨C,hC,fun K P B => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (b K P B)⟩
  intro x hx
  have hm := (mem_restrict.mp hx).1
  exact mem_restrict.mpr ⟨hm,h' _ (valid_of_row B hm)⟩

lemma sparseLow (n : ℕ) : Sparse (fun x => ∃ i, x i < n) := by
  intro ε he
  refine ⟨((2:ℝ)*n+1)^3,by positivity,fun K P B => ?_⟩
  let s := restrict P (fun x => ∃ i, x i < n)
  change (s.card:ℝ) ≤ _
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero];positivity
  obtain ⟨hxm,i,hi⟩ := mem_restrict.mp hx
  have hl : K < n := (B.hp _ ((row_iff.mp hxm).1 i)).2.1.trans hi
  have hP : P.card ≤ 2*n+1 := by
    rw [← card_range (2*n+1)]
    apply card_le_card
    intro p hp
    have := (B.hp _ hp).2.2
    exact mem_range.mpr (by omega)
  have hn : s.card ≤ P.card^6 := by
    have h0 : s ⊆ Fintype.piFinset (fun _ : Slot => P) :=
      fun _ hy => Fintype.mem_piFinset.mpr (row_iff.mp (mem_restrict.mp hy).1).1
    simpa [Fintype.card_piFinset,Slot] using card_le_card h0
  have hk : (1:ℝ) ≤ (K:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ K from le_trans (by decide) B.hk)) he.le
  calc
    _ ≤ (P.card:ℝ)^6 := by exact_mod_cast hn
    _ = (P.card:ℝ)^3*1*(P.card:ℝ)^3 := by ring
    _ ≤ _ := by gcongr;exact_mod_cast hP

lemma equal3 (e : Order6) (h : first3 e x = first3 e y) :
    x (e 0) = y (e 0) ∧ x (e 1) = y (e 1) ∧ x (e 2) = y (e 2) :=
  ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩

lemma Cost.bad (h : Cost P L) (s : Finset Row) (hs : s ⊆ rows P)
    (e : Order6) (hf : ∀ x ∈ s, ∀ y ∈ s, first3 e x = first3 e y)
    (j : Slot) (hj : 3 ≤ j.val) (F : Finset ℚ) :
    ((s.filter fun x => term x (e j) ∈ F).card:ℝ) ≤ (F.card:ℝ)*L := by
  refine Fibre.countR (fun x => term x (e j)) (fun _ hx => (mem_filter.mp hx).2) ?_
  intro t _
  have h0 : (0:Slot) ≠ j := by intro hl;subst j;norm_num at hj
  have h1 : (1:Slot) ≠ j := by intro hl;subst j;norm_num at hj
  have h2 : (2:Slot) ≠ j := by intro hl;subst j;norm_num at hj
  refine h.four _ ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
    (e 0) (e 1) (e 2) (e j) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne h0) (e.injective.ne (by decide)) (e.injective.ne h1) (e.injective.ne h2) ?_
  intro x hx y hy
  obtain ⟨h0',h1',h2'⟩ := equal3 e (hf x (mem_filter.mp (mem_filter.mp hx).1).1
    y (mem_filter.mp (mem_filter.mp hy).1).1)
  exact ⟨h0',h1',h2',term_inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩


def Missing (R : Row → Prop) (F : Row → Finset ℚ) (e : Order6) (x : Row) : Prop :=
  ¬ R x ∧ ¬∃ y : Row, Valid y ∧ ¬ R y ∧ first3 e y = first3 e x ∧
    ∀ j : Slot, 3 ≤ j.val → term y (e j) ∉ F x

lemma pack (h : Cost P L) (s : Finset Row) (hs : s ⊆ rows P)
    (e : Order6) (hf : ∀ x ∈ s, ∀ y ∈ s, first3 e x = first3 e y)
    (F : Finset ℚ)
    (he : ∀ x ∈ s, ∃ j : Slot, 3 ≤ j.val ∧ term x (e j) ∈ F) :
    (s.card:ℝ) ≤ 3 * F.card * L := by
  let G (j : Slot) := s.filter fun x => term x (e j) ∈ F
  have hc : s ⊆ G 3 ∪ G 4 ∪ G 5 := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := he x hx
    have hg : x ∈ G j := mem_filter.mpr ⟨hx,hj'⟩
    have : j=3 ∨ j=4 ∨ j=5 := 
      (show ∀ j : Slot, 3 ≤ j.val → j=3 ∨ j=4 ∨ j=5 by decide) j hj
    simp only [mem_union]
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg
  have hc' : (s.card:ℝ) ≤ ((G 3).card:ℝ) + (G 4).card + (G 5).card := by
    exact_mod_cast (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have a := h.bad s hs e hf 3 (by decide) F
  have b := h.bad s hs e hf 4 (by decide) F
  have c := h.bad s hs e hf 5 (by decide) F
  dsimp only [G] at hc'
  linarith only [hc',a,b,c]

theorem sparseMissing (R : Row → Prop) (F : Row → Finset ℚ) (e : Order6)
    (D : ℕ) (hd : ∀ x, (F x).card ≤ D) : Sparse (Missing R F e) := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := boundPair ε he
  refine ⟨3*((D:ℝ)+1)*C, by positivity,?_⟩
  intro K P B
  let s := restrict P (Missing R F e)
  let T : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ => P)
  have ht : T.card = P.card^3 := by simp [T,Fintype.card_piFinset]
  have hm (x : Row) (hx : x ∈ s) : first3 e x ∈ T := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := (row_iff.mp (mem_restrict.mp hx).1).1
    fin_cases i <;> exact hh _
  refine le_trans (Fibre.countR (s := s) (first3 e) hm
    (B := 3*((D:ℝ)+1)*(C*(K:ℝ)^ε)) ?_) (by rw [ht];push_cast;ring_nf;exact le_rfl)
  intro t _
  let S := s.filter (fun x => first3 e x = t)
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with hs|⟨x,hx⟩
  · rw [hs,card_empty,Nat.cast_zero];positivity
  have sub : S ⊆ rows P := fun _ hy => (mem_restrict.mp (mem_filter.mp hy).1).1
  have same : ∀ a ∈ S, ∀ b ∈ S, first3 e a = first3 e b :=
    fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have notgood := (mem_restrict.mp (mem_filter.mp hx).1).2.2
  refine (pack (hb K P B) S sub e same (F x) ?_).trans ?_
  · intro y hy
    by_contra! hh
    exact notgood ⟨y,valid_of_row B (sub hy),(mem_restrict.mp (mem_filter.mp hy).1).2.1,
      same _ hy _ hx,hh⟩
  · have hle : ((F x).card:ℝ) ≤ (D:ℝ)+1 := by exact_mod_cast (hd x).trans (Nat.le_succ _)
    gcongr

end Energy44

end
end

-- SelectRows
section
/- A simultaneous choice of one row and twenty kinds of completions.
   All coordinates of the new half-row avoid the old six primes. We
   also avoid the roots of a finite list of polynomial specializations.
   The list can be enlarged arbitrarily before choosing the row. -/
noncomputable section
namespace Energy44
open Finset MvPolynomial
open scoped Classical

abbrev Exception := {R : Row → Prop // Sparse R}
abbrev Stage := ℕ × Finset Exception × Finset (Polynomial FourPoly)

def side (e : Order6) (x : Row) : Fin 4 → ℚ :=
  ![term x (e 0),term x (e 3),term x (e 4),term x (e 5)]

def specialize (e : Order6) (x : Row) (p : Polynomial FourPoly) : Polynomial ℚ :=
  p.map (eval (side e x))

def forbidden (t : Stage) (e : Order6) (x : Row) : Finset ℚ :=
  vals (univ.image x) ∪ t.2.2.biUnion fun p => (specialize e x p).roots.toFinset

lemma forbid_card (t : Stage) (e : Order6) (x : Row) :
    (forbidden t e x).card ≤ 12 + ∑ p ∈ t.2.2, p.natDegree := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_biUnion_le.trans (sum_le_sum ?_)))
  · refine (vals_size _).trans ((Nat.mul_le_mul_left 2 card_image_le).trans ?_)
    simp [Slot]
  · intro p _
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      Polynomial.natDegree_map_le)

def discard (t : Stage) (x : Row) : Prop :=
  (∃ i, x i < t.1) ∨ ∃ R ∈ t.2.1, R.val x

lemma sparseDiscard (t : Stage) : Sparse (discard t) :=
  (sparseLow t.1).union (sparse_any t.2.1 (R := fun R => R.val) (fun R _ => R.property))

structure Select (t : Stage) (x : Row) : Prop extends Valid x where
  avoid : ¬ discard t x

structure Extend (t : Stage) (e : Order6) (x y : Row) : Prop extends Select t y where
  eq : first3 e y = first3 e x
  fresh : ∀ j : Slot, 3 ≤ j.val → term y (e j) ∉ forbidden t e x

variable {x y : Row} {e : Order6} {t : Stage}

theorem Extend.new (h : Extend t e x y) (j : Slot) (hj : 3 ≤ j.val) (k : Slot) :
    y (e j) ≠ x k := by
  intro he
  apply h.fresh j hj
  apply mem_union_left
  have hm : x k ∈ univ.image x := mem_image_of_mem _ (mem_univ k)
  unfold term sign vals
  rw [he]
  split
  · rw [one_mul]
    exact mem_union_left _ (mem_image_of_mem _ hm)
  · rw [neg_one_mul]
    exact mem_union_right _ (mem_image_of_mem _ hm)

theorem Extend.escape (h : Extend t e x y) (p : Polynomial FourPoly) (hp : p ∈ t.2.2)
    (hne : specialize e x p ≠ 0) :
    (specialize e x p).eval (term y (e 3)) ≠ 0 := by
  intro hz
  apply h.fresh 3 (by decide)
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)⟩)

theorem selectRows (h : ¬Sparse (fun _ => True)) (t : Stage) :
    ∃ x : Row, Select t x ∧ ∀ e : Order6, ∃ y : Row, Extend t e x y := by
  have hmiss (e : Order6) : Sparse (Missing (discard t) (forbidden t e) e) :=
    sparseMissing _ _ _ _ (forbid_card t e)
  have hs := (sparseDiscard t).union (sparse_any univ
    (R := fun e => Missing (discard t) (forbidden t e) e) (fun e _ => hmiss e))
  by_contra hn
  apply h
  apply hs.all
  intro x hx
  by_cases hb : discard t x
  · exact Or.inl hb
  right
  by_contra he
  apply hn
  refine ⟨x,⟨hx,hb⟩,?_⟩
  intro e
  by_contra hf
  refine he ⟨e,mem_univ _,hb,?_⟩
  rintro ⟨y,hy,ha,h3,hf'⟩
  exact hf ⟨y,⟨⟨hy,ha⟩,h3,hf'⟩⟩

end Energy44

end
end
