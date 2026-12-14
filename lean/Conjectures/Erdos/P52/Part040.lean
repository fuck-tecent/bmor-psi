import Mathlib
import Conjectures.Erdos.P52.Part038
import Conjectures.Erdos.P52.Part039

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ComparisonEngine
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions
variable {I J F : Type} [Field F] {r a : Finset I} {s' b : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j : ℕ} {e c : ℝ}

def T (x z : I → F) (i : I) : F := x i * z i
def side (x : I → F) (v : I × J) : F := x v.1
def addObs (x z : I → F) (y : J → F) (v : I × J) : F × F := (x v.1 + y v.2,z v.1)
def mulObs (x z : I → F) (y : J → F) (v : I × J) : F × F := (T x z v.1,y v.2)

structure Context (r : Finset I) (s' : Finset J) (x z : I → F) (y : J → F)
    (e c : ℝ) (K : ℕ → ℕ) (m : ℕ) : Prop where
  nr : r.Nonempty
  ns : s'.Nonempty
  nz : ∀ i ∈ r, z i ≠ 0
  cp : 0 < c
  cs : c ≤ 1/4
  ep : 0 < e
  inc : StrictMono K
  base : 1 ≤ K 0
  gap : ∀ j, Gap e c (K j) (K (j+1))
  fixed : Hard (side (J := J) x) (addObs x z y) (mulObs x z y)
    e c (Real.log (K m)) (r ×ˢ s')

set_option maxHeartbeats 4000000 in
lemma Context.pos (h : Context r s' x z y e c K m) (i : ℕ) : 0 < K i :=
  h.base.trans (h.inc.monotone (Nat.zero_le i))

set_option maxHeartbeats 4000000 in
lemma Context.two (h : Context r s' x z y e c K m) : 1 < K 1 :=
  h.base.trans_lt (h.inc Nat.zero_lt_one)

def light (s : Finset Ω) (p : Ω → A) (k : ℕ) : Finset Ω :=
  s.filter fun i => (blocks s p i).card ≤ s.card/k

set_option maxHeartbeats 4000000 in
lemma light_sub (s : Finset Ω) (p : Ω → A) (k : ℕ) : light s p k ⊆ s := filter_subset _ _

set_option maxHeartbeats 4000000 in
lemma heavy_cap {k : ℕ} (hk : 0 < k) {n d : ℕ}
    (h : d * (n/k+1) ≤ n) : d ≤ k := by
  by_contra! hv
  have ht : n < (n/k+1) * k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  rw [mul_comm] at ht
  exact (not_le.mpr ht) ((Nat.mul_le_mul_right _ hv.le).trans h)

set_option maxHeartbeats 4000000 in
lemma heavy_bound (s : Finset Ω) (p : Ω → A) {k : ℕ} (hk : 0 < k) :
    ((s \ light s p k).image p).card ≤ k := by
  let t := (s \ light s p k).image p
  have hsum : ∑ a ∈ s.image p, (cell s p a).card = s.card := by
    exact (card_eq_sum_card_fiberwise (f:=p) (s:=s) (t:=s.image p)
      (fun i hi => mem_image_of_mem p hi)).symm
  apply heavy_cap hk (n := s.card)
  calc
    _ = ∑ _a ∈ t, (s.card/k+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ t, (cell s p a).card := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      have hx : ¬ (blocks s p i).card ≤ s.card/k :=
        fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      exact Nat.succ_le_of_lt (not_le.mp hx)
    _ ≤ ∑ a ∈ s.image p, (cell s p a).card :=
      sum_le_sum_of_subset (image_mono p sdiff_subset)
    _ = _ := hsum

set_option maxHeartbeats 4000000 in
lemma light_at {k l : ℕ} (h : l ≤ k) (hi : i ∈ light s p k) (hl : 0 < l) :
    (s.filter (fun j => p j = p i)).card ≤ s.card/l :=
  (mem_filter.mp hi).2.trans (Nat.div_le_div_left h hl)

set_option maxHeartbeats 4000000 in
lemma easy_left (h : Context r s' x z y e c K m) (ha : a ⊆ r)
    (hsize : (a.image (T x z)).card ≤ K m) (hn : a.Nonempty) :
    Easy (side (J := J) x) (addObs x z y) (Real.log (K m)) (a ×ˢ s') := by
  let g := fun v : I × J => T x z v.1
  have h1 : ((a ×ˢ s').image g).card ≤ K m :=
    (card_le_card (show (a ×ˢ s').image g ⊆ a.image (T x z) by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_product.mp hi).1)).trans hsize
  have hd : det (a ×ˢ s') (pair (addObs x z y) g) (side x) := by
    intro i hi j _ eq
    have hz : z i.1 = z j.1 := (Prod.mk.inj (Prod.mk.inj eq).1).2
    have hv : x i.1 * z i.1 = x j.1 * z j.1 := (Prod.mk.inj eq).2
    rw [← hz] at hv
    exact mul_right_cancel₀ (h.nz _ (ha (mem_product.mp hi).1)) hv
  exact sub_cost hd (K m) (by exact_mod_cast h1) (hn.product h.ns)

set_option maxHeartbeats 4000000 in
lemma easy_right (h : Context r s' x z y e c K m)
    (hsize : (b.image y).card ≤ K m) (hn : b.Nonempty) :
    Easy (side (J := J) x) (addObs x z y) (Real.log (K m)) (r ×ˢ b) := by
  let g := fun v : I × J => y v.2
  have h1 : ((r ×ˢ b).image g).card ≤ K m :=
    (card_le_card (show (r ×ˢ b).image g ⊆ b.image y by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_product.mp hi).2)).trans hsize
  have hd : det (r ×ˢ b) (pair (addObs x z y) g) (side x) := by
    intro i _ j _ eq
    have hy : y i.2 = y j.2 := (Prod.mk.inj eq).2
    have hv : x i.1 + y i.2 = x j.1 + y j.2 := (Prod.mk.inj (Prod.mk.inj eq).1).1
    rw [← hy] at hv
    exact add_right_cancel hv
  exact sub_cost hd (K m) (by exact_mod_cast h1) (h.nr.product hn)

set_option maxHeartbeats 4000000 in
lemma Context.light_left (h : Context r s' x z y e c K m) :
    ((r \ light r (T x z) (K m)).card : ℝ) < c*r.card := by
  let a := r \ light r (T x z) (K m)
  by_contra! hh
  have hr : 0 < (r.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nr)
  have hn : a.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos h.cp hr).trans_le hh))
  have hb : Big (r ×ˢ s') (a ×ˢ s') c := by
    unfold Big
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  exact h.fixed.no_easy (product_subset_product sdiff_subset (Subset.refl _))
    (box_product a s') hb (easy_left h sdiff_subset (heavy_bound _ _ (h.pos m)) hn)

set_option maxHeartbeats 4000000 in
lemma Context.light_right (h : Context r s' x z y e c K m) :
    ((s' \ light s' y (K m)).card : ℝ) < c*s'.card := by
  let b := s' \ light s' y (K m)
  by_contra! hh
  have hs : 0 < (s'.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.ns)
  have hn : b.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos h.cp hs).trans_le hh))
  have hb : Big (r ×ˢ s') (r ×ˢ b) c := by
    unfold Big
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  exact h.fixed.no_easy (product_subset_product (Subset.refl _) sdiff_subset)
    (box_product r b) hb (easy_right h (heavy_bound _ _ (h.pos m)) hn)

set_option maxHeartbeats 4000000 in
lemma large_pair {P : Finset I} {Q : Finset J}
    (hp : 4*c*r.card ≤ (P.card : ℝ))
    (hq : (s'.card : ℝ) ≤ 4 * Q.card) (hc : 0 ≤ c) :
    Big (r ×ˢ s') (P ×ˢ Q) c := by
  unfold Big
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) Q.card),
    mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ c * r.card)]

set_option maxHeartbeats 4000000 in
lemma sum_complement {t s : Finset Ω} (h : t ⊆ s) :
    ((s \ t).card : ℝ) + t.card = s.card := by
  exact_mod_cast card_sdiff_add_card_eq_card h

set_option maxHeartbeats 4000000 in
lemma median_on {s t : Finset Ω} (f : Ω → ℤ)
    (hc : ((s \ t).card : ℝ) < c*s.card) (h : t ⊆ s) (hs : c ≤ 1/4) :
    ∃ m : ℤ, ((s.card : ℝ) ≤ 4 * (t.filter fun i => m ≤ f i).card) ∧
      ((s.card : ℝ) ≤ 4 * (t.filter fun i => f i ≤ m).card) := by
  obtain ⟨m,hu,hv⟩ := SeparateHistories.median t f
  have hm := sum_complement h
  have hlo : (s.card : ℝ) < 2 * t.card := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) s.card),
      Nat.cast_nonneg (α := ℝ) s.card]
  have h1 := card_filter_add_card_filter_not (s := t) (fun i => m < f i)
  have h2 := card_filter_add_card_filter_not (s := t) (fun i => f i < m)
  simp only [not_lt] at h1 h2
  refine ⟨m,hlo.le.trans ?_,hlo.le.trans ?_⟩
  · exact_mod_cast (show 2*t.card ≤ 4*(t.filter fun i => m ≤ f i).card by omega)
  · exact_mod_cast (show 2*t.card ≤ 4*(t.filter fun i => f i ≤ m).card by omega)

def Thin (s t : Finset Ω) (p : Ω → A) (k : ℕ) : Prop :=
  ∀ i ∈ t, (blocks t p i).card ≤ s.card/k

set_option maxHeartbeats 4000000 in
lemma Thin.subset {s t w : Finset Ω} {k : ℕ} (h : Thin s t p k) (hw : w ⊆ t) :
    Thin s w p k := by
  intro i hi
  exact (card_le_card (filter_subset_filter _ hw)).trans (h i (hw hi))

def row (f : I → A) (v : I × J) := f v.1
def col (f : J → B) (v : I × J) := f v.2

set_option maxHeartbeats 4000000 in
lemma row_fiber (a : Finset I) (b : Finset J) (f : I → A) (v : I × J) :
    blocks (a ×ˢ b) (row f) v = blocks a f v.1 ×ˢ b := by
  ext w
  simp only [blocks,cell_iff,mem_product,row]
  tauto

set_option maxHeartbeats 4000000 in
lemma col_fiber (a : Finset I) (b : Finset J) (f : J → B) (v : I × J) :
    blocks (a ×ˢ b) (col f) v = a ×ˢ blocks b f v.2 := by
  ext w
  simp only [blocks,cell_iff,mem_product,col]
  tauto

set_option maxHeartbeats 4000000 in
lemma thin_row {f : I → A} {k : ℕ} (ha : Thin r a f k) (hb : b ⊆ s') :
    ∀ v ∈ a ×ˢ b, co (a ×ˢ b) (row f) v * k ≤ ((r ×ˢ s').card : ℝ) := by
  intro v hv
  change ((blocks (a ×ˢ b) (row f) v).card:ℝ) * k ≤ _
  rw [row_fiber,card_product,card_product]
  have h : (blocks a f v.1).card * k ≤ r.card :=
    (Nat.mul_le_mul_right _ (ha _ (mem_product.mp hv).1)).trans (Nat.div_mul_le_self _ _)
  rw [Nat.cast_mul,mul_right_comm]
  exact_mod_cast Nat.mul_le_mul h (card_le_card hb)

set_option maxHeartbeats 4000000 in
lemma thin_col {f : J → B} {k : ℕ} (ha : a ⊆ r) (hb : Thin s' b f k) :
    ∀ v ∈ a ×ˢ b, co (a ×ˢ b) (col f) v * k ≤ ((r ×ˢ s').card : ℝ) := by
  intro v hv
  change ((blocks (a ×ˢ b) (col f) v).card:ℝ) * k ≤ _
  rw [col_fiber,card_product,card_product]
  have h : (blocks b f v.2).card * k ≤ s'.card :=
    (Nat.mul_le_mul_right _ (hb _ (mem_product.mp hv).2)).trans (Nat.div_mul_le_self _ _)
  rw [Nat.cast_mul,mul_assoc]
  exact_mod_cast Nat.mul_le_mul (card_le_card ha) h

set_option maxHeartbeats 4000000 in
lemma cut_row (h : Context r s' x z y e c K m)
    (ha : a ⊆ r) (hb : b ⊆ s') (ht : Big (r ×ˢ s') (a ×ˢ b) c)
    {f : I → A} (hf : Thin r a f (K (j+1))) (hd : det a (T x z) f)
    (hi : info (a ×ˢ b) (row f) (addObs x z y) ≤
      (a ×ˢ b).card * Real.log (16 * (K j : ℝ))) : False := by
  apply h.fixed.exclude (product_subset_product ha hb) (box_product a b) ht
    h.ep.le h.cp (h.pos (j+1)) (h.gap j) _ _ (thin_row hf hb) hi
  · exact fun _ _ _ _ _ => rfl
  · intro v hv w hw e
    exact hd _ (mem_product.mp hv).1 _ (mem_product.mp hw).1 (Prod.mk.inj e).1

set_option maxHeartbeats 4000000 in
lemma cut_col (h : Context r s' x z y e c K m)
    (ha : a ⊆ r) (hb : b ⊆ s') (ht : Big (r ×ˢ s') (a ×ˢ b) c)
    {f : J → B} (hf : Thin s' b f (K (j+1))) (hd : det b y f)
    (hi : info (a ×ˢ b) (col f) (addObs x z y) ≤
      (a ×ˢ b).card * Real.log (16 * (K j : ℝ))) : False := by
  apply h.fixed.exclude (product_subset_product ha hb) (box_product a b) ht
    h.ep.le h.cp (h.pos (j+1)) (h.gap j) _ _ (thin_col ha hf) hi
  · exact fun _ _ _ _ e => e.symm
  · intro v hv w hw e
    exact hd _ (mem_product.mp hv).2 _ (mem_product.mp hw).2 (Prod.mk.inj e).2

variable {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {d : I → ℤ} {slack : ℤ}

def NoMismatch (r : Finset I) (s' : Finset J) (x z : I → F) (y : J → F)
    (K : ℕ → ℕ) (m : ℕ) (c : ℝ) (α : I → ℕ → ℤ) (β : J → ℕ → ℤ)
    (d : I → ℤ) (slack : ℤ) : Prop :=
  ∀ j < m, ∀ a ⊆ light r (T x z) (K m), ∀ b ⊆ light s' y (K m),
    Big (r ×ˢ s') (a ×ˢ b) c →
    (¬ ∀ i ∈ a, ∀ k ∈ b, α i (j+1) + slack < β k j + d i) ∧
    (¬ ∀ i ∈ a, ∀ k ∈ b, β k (j+1) + d i + slack < α i j)

def Aligned (α : I → ℕ → ℤ) (B : ℕ → ℤ) (d : I → ℤ)
    (slack : ℤ) (m : ℕ) (i : I) : Prop :=
  ∀ j < m, B j + d i ≤ α i (j+1) + slack ∧ α i j ≤ B (j+1) + d i + slack

set_option maxHeartbeats 4000000 in
lemma mass_split {P Q : I → Prop} {D E : ℝ}
    (hp : mass r P ≤ D) (hq : mass r Q ≤ E) :
    mass r (fun i => P i ∨ Q i) ≤ D+E := by
  apply le_trans _ (add_le_add hp hq)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i ∨ Q i
  · rw [bit_true (b := fun j => P j ∨ Q j) (i := i) h]
    rcases h with h|h
    · rw [bit_true h]; exact le_add_of_nonneg_right (bit_nonneg ..)
    · rw [bit_true h]; exact le_add_of_nonneg_left (bit_nonneg ..)
  · rw [bit_false (b := fun j => P j ∨ Q j) (i := i) h]
    exact add_nonneg (bit_nonneg ..) (bit_nonneg ..)

set_option maxHeartbeats 4000000 in
lemma all_but {A : ℝ} (s : Finset I) (P : ℕ → I → Prop) (m : ℕ)
    (h : ∀ j < m, mass s (P j) ≤ A) :
    mass s (fun i => ∃ j < m, P j i) ≤ m*A := by
  induction m with
  | zero => simp [mass_card]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (mass_split (ih (fun j hj => h j (by omega))) (h m (by omega)))
    apply mass_mono
    rintro i _ ⟨j,hj,hp⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact .inl ⟨j,hj,hp⟩
    · exact .inr hp

set_option maxHeartbeats 4000000 in
theorem align (h : Context r s' x z y e c K m)
    (ht : NoMismatch r s' x z y K m c α β d slack) :
    ∃ (B : ℕ → ℤ) (G : Finset I), G ⊆ light r (T x z) (K m) ∧
      ((r \ G).card : ℝ) ≤ (8*m+1)*c*r.card ∧
      (∀ i ∈ G, Aligned α B d slack m i) ∧
      (∀ j, (s'.card:ℝ) ≤ 4*((light s' y (K m)).filter fun k => B j ≤ β k j).card) := by
  let P := light r (T x z) (K m)
  let Q := light s' y (K m)
  choose B hB using fun j => median_on (fun k => β k j) h.light_right
    (light_sub ..) h.cs
  let low := fun j i => α i (j+1) + slack < B j + d i
  let high := fun j i => B (j+1) + d i + slack < α i j
  have h1 : ∀ j < m, ((P.filter (low j)).card : ℝ) ≤ 4*c*r.card := by
    intro j hj
    by_contra! hm
    have hpair := large_pair hm.le (hB j).1 h.cp.le
    apply (ht j hj _ (filter_subset _ _) _ (filter_subset _ _) hpair).1
    intro i hi k hk
    have he : α i (j+1) + slack < B j + d i := (mem_filter.mp hi).2
    have hh : B j ≤ β k j := (mem_filter.mp hk).2
    omega
  have h2 : ∀ j < m, ((P.filter (high j)).card : ℝ) ≤ 4*c*r.card := by
    intro j hj
    by_contra! hm
    have hpair := large_pair hm.le (hB (j+1)).2 h.cp.le
    apply (ht j hj _ (filter_subset _ _) _ (filter_subset _ _) hpair).2
    intro i hi k hk
    have he : B (j+1) + d i + slack < α i j := (mem_filter.mp hi).2
    have hh : β k (j+1) ≤ B (j+1) := (mem_filter.mp hk).2
    omega
  let bad := fun j i => low j i ∨ high j i
  have h3 : ∀ j < m, mass P (bad j) ≤ 4*c*r.card + 4*c*r.card := by
    intro j hj
    apply mass_split (P := low j) (Q := high j)
    · rw [SeparateHistories.mass_of_decision P (low j)]; exact h1 j hj
    · rw [SeparateHistories.mass_of_decision P (high j)]; exact h2 j hj
  let E := P.filter (fun i => ∃ j < m, bad j i)
  have he := all_but P bad m h3
  let G := P \ E
  have hg : G ⊆ P := sdiff_subset
  refine ⟨B,G,hg,?_,?_,fun j => (hB j).1⟩
  · have h4 : ((r \ P).card : ℝ) < c * r.card := h.light_left
    have h5 : ((r \ G).card : ℝ) ≤ ((r \ P).card : ℝ) + E.card := by
      have hsub : r \ G ⊆ (r \ P) ∪ E := by
        intro i hi
        simp only [G,mem_sdiff,mem_union] at hi ⊢
        tauto
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    rw [SeparateHistories.mass_of_decision P (fun i => ∃ j < m, bad j i)] at he
    change (E.card : ℝ) ≤ _ at he
    linarith only [h4,h5,he]
  · intro i hi j hj
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
    have hbad : ¬ bad j i := fun hv => hn (mem_filter.mpr ⟨hp,j,hj,hv⟩)
    exact ⟨not_lt.mp (fun he => hbad (.inl he)),not_lt.mp (fun he => hbad (.inr he))⟩

 
set_option maxHeartbeats 4000000 in
lemma remove_small {G : Finset I} (h : Context r s' x z y e c K m)
    (hsize : ((r \ G).card : ℝ) ≤ (8*m+1)*c*r.card)
    (P : I → Prop) (hs : (s'.card:ℝ) ≤ 4*b.card)
    (move : ∀ A ⊆ G, (∀ i ∈ A, P i) → Big (r ×ˢ s') (A ×ˢ b) c → False) :
    ∃ A ⊆ G, ((r \ A).card:ℝ) ≤ (8*m+5)*c*r.card ∧ (∀ i ∈ A, ¬ P i) := by
  let M := G.filter P
  have hm : (M.card:ℝ) < 4*c*r.card := by
    by_contra! hu
    exact move M (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
      (large_pair hu hs h.cp.le)
  refine ⟨G \ M,sdiff_subset,?_,?_⟩
  · have hsub : r \ (G \ M) ⊆ r \ G ∪ M := by
      intro i hi
      simp only [mem_sdiff,mem_union] at hi ⊢
      tauto
    have ht : ((r \ (G \ M)).card:ℝ) ≤ ((r \ G).card : ℝ) + M.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith only [ht,hm,hsize]
  · intro i hi he
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact hn (mem_filter.mpr ⟨hi,he⟩)

set_option maxHeartbeats 4000000 in
lemma row_hint [DecidableEq A] {f : I → A} {k : ℕ} (h : (a.image f).card ≤ k)
    (b : Finset J) : ((a ×ˢ b).image (row f)).card ≤ k := by
  apply le_trans _ h
  apply card_le_card
  rw [image_subset_iff]
  exact fun v hv => mem_image_of_mem _ (mem_product.mp hv).1

set_option maxHeartbeats 4000000 in
lemma col_hint [DecidableEq B] {g : J → B} {k : ℕ} (h : (b.image g).card ≤ k)
    (a : Finset I) : ((a ×ˢ b).image (col g)).card ≤ k := by
  apply le_trans _ h
  apply card_le_card
  rw [image_subset_iff]
  exact fun v hv => mem_image_of_mem _ (mem_product.mp hv).2

end
end ComparisonEngine
end

section
open Finset
namespace LocalSumProduct
noncomputable section
open Classical
variable {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))

def ord (x : F) : ℤ := -(v x).log

def Near (n : ℤ) (x y : F) : Prop := v (x-y) ≤ WithZero.exp (-n)

set_option maxHeartbeats 4000000 in
lemma ord_mul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x*y) = ord v x + ord v y := by
  unfold ord
  rw [map_mul, WithZero.log_mul ((map_ne_zero v).mpr hx)
    ((map_ne_zero v).mpr hy)]
  omega

set_option maxHeartbeats 4000000 in
lemma exp_ord (x : F) (hx : x ≠ 0) : WithZero.exp (-ord v x) = v x := by
  simp only [ord,neg_neg,WithZero.exp_log ((map_ne_zero v).mpr hx)]

variable {v} {x y z t a b d : F} {m n : ℤ}

set_option maxHeartbeats 4000000 in
lemma weaken (h : Near v n x y) (h' : m ≤ n) : Near v m x y :=
  le_trans h (WithZero.exp_le_exp.mpr (neg_le_neg h'))

set_option maxHeartbeats 4000000 in
lemma swap (h : Near v n x y) : Near v n y x := by
  unfold Near
  rw [v.map_sub_swap]
  exact h

set_option maxHeartbeats 4000000 in
lemma chain (h : Near v n x y) (h' : Near v n y z) : Near v n x z := by
  unfold Near
  rw [show x-z=x-y+(y-z) by ring]
  exact v.map_add_le h h'

set_option maxHeartbeats 4000000 in
lemma sub (h : Near v n x y) (h' : Near v n z t) : Near v n (x-z) (y-t) := by
  unfold Near
  rw [show x-z-(y-t)=x-y-(z-t) by ring]
  exact v.map_sub_le h h'

set_option maxHeartbeats 4000000 in
lemma scale (h : Near v n x y) (hz : z ≠ 0) :
    Near v (n + ord v z) (z*x) (z*y) := by
  unfold Near
  rw [show -(n + ord v z) = -ord v z + -n by omega,
      WithZero.exp_add,exp_ord v z hz, ← mul_sub, map_mul]
  exact mul_le_mul_of_nonneg_left h zero_le

set_option maxHeartbeats 4000000 in
lemma not_near (h : ¬ Near v n x y) : x-y ≠ 0 ∧ ord v (x-y) < n := by
  have hz : x-y ≠ 0 := by
    intro e
    apply h
    simp [Near,e]
  have b : ¬ WithZero.exp (-ord v (x-y)) ≤ WithZero.exp (-n) := by
    rw [exp_ord v _ hz]
    exact h
  rw [WithZero.exp_le_exp] at b
  exact ⟨hz,by omega⟩

set_option maxHeartbeats 4000000 in
lemma stable (ht : t ≠ 0) (h : Near v n a t) (hm : ord v t < n) :
    a ≠ 0 ∧ ord v a = ord v t := by
  have e : v (a-t) < v t := lt_of_le_of_lt h (by
    rw [← exp_ord v t ht,WithZero.exp_lt_exp]
    omega)
  have he := v.map_eq_of_sub_lt e
  refine ⟨(map_ne_zero v).mp (he.symm ▸ (map_ne_zero v).mpr ht),?_⟩
  simp only [ord, he]

set_option maxHeartbeats 4000000 in
lemma unscale (h : Near v (n+ord v z) (z*x) (z*y)) (hz : z ≠ 0) :
    Near v n x y := by
  unfold Near at *
  rw [show -(n + ord v z) = -ord v z + -n by omega,
      WithZero.exp_add,exp_ord v z hz, ← mul_sub, map_mul] at h
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne zero_le ((map_ne_zero v).mpr hz).symm)).mp h

def Rel (v : Valuation F (WithZero (Multiplicative ℤ))) (g : ℤ) (z r : F) : Prop :=
  Near v g (z/r) 1

set_option maxHeartbeats 4000000 in
lemma near_ratio {g : ℤ} (ht : t ≠ 0) (hz : z ≠ 0) (hg : 0 < g)
    (ha : Near v n a t) (hb : Near v n (z*b) t)
    (hm : ord v t + g ≤ n) :
    a ≠ 0 ∧ b ≠ 0 ∧ Rel v g z (a/b) := by
  obtain ⟨ha0,ho⟩ := stable ht ha (by omega)
  obtain ⟨hb0,_⟩ := stable ht hb (by omega)
  have hbn : b ≠ 0 := right_ne_zero_of_mul hb0
  refine ⟨ha0,hbn,?_⟩
  apply unscale (z := a) _ ha0
  rw [mul_one,show a*(z/(a/b))=z*b by field_simp]
  exact weaken (chain hb (swap ha)) (by omega)

set_option maxHeartbeats 4000000 in
theorem same_class {g : ℤ} {r : F} (hr : r ≠ 0) (hy : y ≠ 0)
    (hg : 0 < g) (hx : Rel v g x r) (hh : Rel v g y r) :
    Rel v g x y := by
  have e : ord v (1 : F) = 0 := by simp [ord]
  have h := (stable one_ne_zero hh (by omega)).2
  have h' := chain hx (swap hh)
  apply unscale (z := y/r) _ (div_ne_zero hy hr)
  rw [h,e,add_zero,mul_one,show y/r*(x/y)=x/r by field_simp]
  exact h'

set_option maxHeartbeats 4000000 in
lemma read_product {s y₀ : F} {i j : ℤ} (hz : z ≠ 0)
    (hs : t=z*(s-y)) (hy : Near v (j-1) y₀ y)
    (ha : i-ord v z < j) : Near v i (z*(s-y₀)) t := by
  rw [hs]
  have h : Near v (j-1) s s := by simp [Near]
  exact weaken (scale (sub h hy) hz) (by omega)

set_option maxHeartbeats 4000000 in
lemma read_summand {s t₀ : F} {i j : ℤ} (hz : z ≠ 0)
    (hs : t=z*(s-y)) (ht : Near v (i-1) t₀ t)
    (hb : j < i-ord v z) : Near v j (s-t₀/z) y := by
  apply unscale _ hz
  have h : Near v (i-1) (z*s) (z*s) := by simp [Near]
  have h' := sub h ht
  rw [show z*s-t=z*y by rw [hs]; ring,
      show z*s-t₀=z*(s-t₀/z) by field_simp] at h'
  exact weaken h' (by omega)

 
set_option maxHeartbeats 4000000 in
theorem collision {g i j k : ℤ} {s t' y' t₀ t₁ y₀ y₁ : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (hg : 0 < g) (hj : i + g ≤ j) (hk : j ≤ k + ord v z)
    (hu : Near v (j-1) t₀ t) (hu' : Near v (j-1) t₁ t')
    (hw : Near v (k-1) y₀ y) (hw' : Near v (k-1) y₁ y')
    (distinct : ¬ Near v i t t') :
    t₀-t₁ ≠ 0 ∧ y₁-y₀ ≠ 0 ∧ Rel v g z ((t₀-t₁)/(y₁-y₀)) := by
  obtain ⟨hne,ho⟩ := not_near distinct
  have b := scale (sub hw' hw) hz
  rw [show z * (y'-y)=t-t' by rw [hs,hs']; ring] at b
  exact near_ratio hne hz hg (sub hu hu') (weaken b (by omega)) (by omega)

def centres (R V : Finset F) : Finset F :=
  (((R ×ˢ R) ×ˢ (V ×ˢ V)).image (fun p => (p.1.1 - p.1.2)/(p.2.1 - p.2.2))).erase 0

set_option maxHeartbeats 4000000 in
lemma card_centres (R V : Finset F) :
    (centres R V).card ≤ R.card^2 * V.card^2 := by
  unfold centres
  refine (card_le_card (erase_subset _ _)).trans (card_image_le.trans ?_)
  simp only [card_product, sq, le_refl]

set_option maxHeartbeats 4000000 in
lemma in_centres {R V : Finset F} {t₀ t₁ y₀ y₁ : F}
    (ht₀ : t₀ ∈ R) (ht₁ : t₁ ∈ R) (hy₀ : y₀ ∈ V) (hy₁ : y₁ ∈ V)
    (hn : t₀-t₁ ≠ 0) (hd : y₁-y₀ ≠ 0) :
    (t₀-t₁)/(y₁-y₀) ∈ centres R V :=
  mem_erase.mpr ⟨div_ne_zero hn hd, mem_image.mpr ⟨((t₀,t₁),(y₁,y₀)),
    mem_product.mpr ⟨mem_product.mpr ⟨ht₀,ht₁⟩,mem_product.mpr ⟨hy₁,hy₀⟩⟩, rfl⟩⟩

 
set_option maxHeartbeats 4000000 in
theorem parent_cover {Ω : Type} (v : Valuation F (WithZero (Multiplicative ℤ)))
    (f : Ω → F) (j : Ω → ℤ) (d : ℕ) (P W : Finset Ω)
    (hm : ∀ x ∈ P, d ≤ (W.filter fun u => Near v (j x) (f u) (f x)).card) :
    ∃ R : Finset F, R.card*d ≤ W.card ∧
      ∀ x ∈ P, ∃ r ∈ R, Near v (j x) r (f x) := by
  induction P using Finset.strongInductionOn generalizing W with
  | _ P ih =>
    rcases eq_empty_or_nonempty P with rfl | hp
    · exact ⟨∅, by simp, by simp⟩
    obtain ⟨x,hx,mx⟩ := exists_max_image P j hp
    let S := P.filter fun y => ¬Near v (j y) (f x) (f y)
    let B := W.filter fun u => Near v (j x) (f u) (f x)
    have subS : S ⊂ P := by
      refine ⟨filter_subset _ _,fun hn => ?_⟩
      exact (mem_filter.mp (hn hx)).2 (by simp [Near])
    have hm' : ∀ y ∈ S, d ≤ ((W \ B).filter fun u => Near v (j y) (f u) (f y)).card := by
      intro y hy
      obtain ⟨hpy,hxy⟩ := mem_filter.mp hy
      apply (hm y hpy).trans
      apply card_le_card
      intro u hu
      obtain ⟨hw,hu'⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,?_⟩,hu'⟩
      intro hb
      have e := (mem_filter.mp hb).2
      exact hxy (chain (weaken (swap e) (mx y hpy)) hu')
    obtain ⟨R,hr,hR⟩ := ih S subS _ hm'
    refine ⟨insert (f x) R,?_,?_⟩
    · have k : d ≤ B.card := hm x hx
      have b : B.card ≤ W.card := card_le_card (filter_subset _ _)
      have a := Nat.mul_le_mul_right d (card_insert_le (f x) R)
      rw [card_sdiff_of_subset (show B ⊆ W from filter_subset _ _)] at hr
      rw [add_mul,one_mul] at a
      omega
    · intro y hy
      by_cases u : Near v (j y) (f x) (f y)
      · exact ⟨f x,mem_insert_self ..,u⟩
      obtain ⟨r,hr,er⟩ := hR y (mem_filter.mpr ⟨hy,u⟩)
      exact ⟨r,mem_insert_of_mem hr,er⟩

 
set_option maxHeartbeats 4000000 in
theorem outside_decodes {R V : Finset F} {g i j k j' k' : ℤ}
    {s t' y' : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (hg : 0 < g) (hj : i+g ≤ j) (hjj : j ≤ j')
    (hk : j ≤ k + ord v z) (hk' : j' ≤ k' + ord v z)
    (hu : ∃ u ∈ R, Near v (j-1) u t)
    (hu' : ∃ u ∈ R, Near v (j'-1) u t')
    (hw : ∃ w ∈ V, Near v (k-1) w y)
    (hw' : ∃ w ∈ V, Near v (k'-1) w y')
    (hbad : ∀ r ∈ centres R V, ¬ Rel v g z r) :
    Near v i t t' := by
  by_contra h
  obtain ⟨t₀,ht₀,hu⟩ := hu
  obtain ⟨t₁,ht₁,hu'⟩ := hu'
  obtain ⟨y₀,hy₀,hw⟩ := hw
  obtain ⟨y₁,hy₁,hw'⟩ := hw'
  obtain ⟨hn,hd,hrel⟩ := collision (k := min k k') hz hs hs' hg hj (by omega)
    hu (weaken hu' (by omega)) (weaken hw (by omega)) (weaken hw' (by omega)) h
  exact hbad _ (in_centres ht₀ ht₁ hy₀ hy₁ hn hd) hrel

 
def atoms {Ω : Type} (v : Valuation F (WithZero (Multiplicative ℤ))) (W : Finset Ω)
    (f : Ω → F) (a : F) (n : ℤ) : Finset Ω :=
  W.filter fun w => Near v n (f w) a

variable {Ω : Type} {W : Finset Ω} {f : Ω → F} {D : ℕ}

def First (v : Valuation F (WithZero (Multiplicative ℤ))) (W : Finset Ω)
    (f : Ω → F) (a : F) (D : ℕ) (n : ℤ) : Prop :=
  (atoms v W f a n).card ≤ D ∧
  ∀ j : ℤ, j < n → D < (atoms v W f a j).card

set_option maxHeartbeats 4000000 in
lemma same_atoms (h : Near v n x y) :
    atoms v W f x n = atoms v W f y n := by
  refine filter_congr ?_
  intro w _
  exact ⟨fun u => chain u h,fun u => chain u (swap h)⟩

set_option maxHeartbeats 4000000 in
lemma same_first (h : First v W f x D n) (hn : Near v n x y) :
    First v W f y D n := by
  constructor
  · rw [← same_atoms hn]
    exact h.1
  · intro j hj
    rw [← same_atoms (weaken hn hj.le)]
    exact h.2 j hj

set_option maxHeartbeats 4000000 in
lemma first_unique (h : First v W f x D n) (h' : First v W f x D m) : n=m := by
  rcases lt_trichotomy n m with he|he|he
  · exact ((not_lt_of_ge h.1) (h'.2 _ he)).elim
  · exact he
  · exact ((not_lt_of_ge h'.1) (h.2 _ he)).elim

set_option maxHeartbeats 4000000 in
theorem same_index (h : First v W f x D n) (h' : First v W f y D m)
    (hn : Near v n x y) :
    n=m ∧ atoms v W f x n = atoms v W f y m := by
  have u := first_unique (same_first h hn) h'
  exact ⟨u,by rw [← u];exact same_atoms hn⟩

set_option maxHeartbeats 4000000 in
theorem first_exists (v : Valuation F (WithZero (Multiplicative ℤ)))
    (W : Finset Ω) (f : Ω → F) (a : F) (D : ℕ)
    (hd : D < W.card) (hlight : (W.filter fun w => f w = a).card ≤ D) :
    ∃ n, First v W f a D n := by
  have r : ∃ r : ℤ, ∀ w ∈ W, -r ≤ ord v (f w-a) ∧ ord v (f w-a) < r := by
    obtain ⟨i,_,hi⟩ := exists_max_image W (fun w => |ord v (f w-a)|)
      (card_pos.mp (by omega))
    refine ⟨|ord v (f i-a)|+1,?_⟩
    intro w hw
    have t := abs_le.mp (hi w hw)
    omega
  obtain ⟨r,hr⟩ := r
  have high : (atoms v W f a r).card ≤ D := by
    apply le_trans _ hlight
    apply card_le_card
    intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw,?_⟩
    by_contra hne
    have hf := hr w hw
    unfold Near at h
    rw [← exp_ord v _ (sub_ne_zero.mpr hne), WithZero.exp_le_exp] at h
    omega
  have low : ∀ j : ℤ, (atoms v W f a j).card ≤ D → -r ≤ j := by
    intro j hj
    by_contra! h
    have e : W ⊆ atoms v W f a j := by
      intro w hw
      refine mem_filter.mpr ⟨hw,?_⟩
      by_contra hh
      have t := (not_near hh).2
      have t' := (hr w hw).1
      omega
    exact (not_lt_of_ge ((card_le_card e).trans hj)) hd
  obtain ⟨n,hn,hn'⟩ := Int.exists_least_of_bdd
    (P := fun j => (atoms v W f a j).card ≤ D) ⟨_,low⟩ ⟨r,high⟩
  exact ⟨n,hn,fun j hj => lt_of_not_ge fun h => (not_lt_of_ge (hn' j h)) hj⟩

 
set_option maxHeartbeats 4000000 in
lemma spread_bound {l h a b j : ℤ} (h₁ : a ≤ b + l)
    (h₂ : b + h ≤ j) : a + (h-l) ≤ j := by omega

set_option maxHeartbeats 4000000 in
theorem parents_list {P : Finset Ω} {j : Ω → ℤ}
    (hf : ∀ u ∈ P, First v W f (f u) D (j u)) :
    ∃ R : Finset F, R.card*(D+1) ≤ W.card ∧
      ∀ u ∈ P, ∃ r ∈ R, Near v (j u-1) r (f u) := by
  apply parent_cover v f (fun u => j u-1)
  intro x hx
  exact (hf x hx).2 _ (by omega)

 
set_option maxHeartbeats 4000000 in
theorem common_approximation {a : F} (h : First v W f x D n)
    (h' : First v W f y D m) (hx : Near v n a x) (hy : Near v m a y) :
    n=m ∧ atoms v W f x n = atoms v W f y m := by
  have e := first_unique (same_first h (swap hx)) (same_first h' (swap hy))
  subst m
  exact same_index h h' (chain (swap hx) hy)

 
set_option maxHeartbeats 4000000 in
theorem unique_output {R V : Finset F} {g g' i i' j k j' k' : ℤ}
    {s t' y' : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (ha : First v W f t D i) (ha' : First v W f t' D i')
    (hg : 0 < g) (hg' : 0 < g')
    (hj : i+g ≤ j) (hj' : i'+g' ≤ j')
    (hk : j ≤ k + ord v z) (hk' : j' ≤ k' + ord v z)
    (hu : ∃ u ∈ R, Near v (j-1) u t)
    (hu' : ∃ u ∈ R, Near v (j'-1) u t')
    (hw : ∃ w ∈ V, Near v (k-1) w y)
    (hw' : ∃ w ∈ V, Near v (k'-1) w y')
    (hbad : ∀ r ∈ centres R V, ¬ Rel v g z r)
    (hbad' : ∀ r ∈ centres R V, ¬ Rel v g' z r) :
    i=i' ∧ atoms v W f t i = atoms v W f t' i' := by
  rcases le_total j j' with h|h
  · exact same_index ha ha'
      (outside_decodes hz hs hs' hg hj h hk hk' hu hu' hw hw' hbad)
  · obtain ⟨e₁,e₂⟩ := same_index ha' ha
      (outside_decodes hz hs' hs hg' hj' h hk' hk hu' hu hw' hw hbad')
    exact ⟨e₁.symm,e₂.symm⟩

end
end LocalSumProduct
end

section
namespace MultiplierLists
noncomputable section
open Classical Finset
def Fits (a b : ℕ → ℤ) (u : ℤ) (m : ℕ) : Prop :=
  ∀ i, i < m → b i + u ≤ a (i+1) ∧ a i ≤ b (i+1) + u

set_option maxHeartbeats 4000000 in
lemma other_gap {a b : ℕ → ℤ} {l h : ℤ} {m i : ℕ}
    (hl : Fits a b l m) (hh : Fits a b h m) (hi : i+1 < m) :
    b i + (h-l) ≤ b (i+2) := by
  have p := (hh i (by omega)).1
  have q := (hl (i+1) hi).2
  change a (i+1) ≤ b (i+2) + l at q
  omega

set_option maxHeartbeats 4000000 in
lemma iter_gap {a b : ℕ → ℤ} {l h : ℤ} {m i : ℕ}
    (hl : Fits a b l m) (hh : Fits a b h m)
    (n : ℕ) (hn : i+2*n ≤ m) :
    b i + (n : ℤ) * (h-l) ≤ b (i+2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := other_gap hl hh (i:=i+2*n) (by omega)
    have p := ih (by omega)
    rw [show i+2*(n+1) = i+2*n+2 by omega, Nat.cast_succ, add_mul, one_mul]
    omega

set_option maxHeartbeats 4000000 in
theorem global_precision {a b c : ℕ → ℤ} {l h u : ℤ} (n : ℕ)
    (hl : Fits a b l (2*n+4)) (hh : Fits a b h (2*n+4))
    (hc : Fits c b u (2*n+4)) :
    c 1 + (n : ℤ) * (h-l) ≤ c (2*n+3) ∧ c (2*n+3) ≤ b (2*n+4) + u := by
  have p := (hc 1 (by omega)).2
  have q := iter_gap hl hh (i:=2) n (by omega)
  have r := (hc (2*n+2) (by omega)).1
  have s := (hc (2*n+3) (by omega)).2
  change c 1 ≤ b 2 + u at p
  change b (2*n+2) + u ≤ c (2*n+3) at r
  change c (2*n+3) ≤ b (2*n+4) + u at s
  rw [show 2+2*n=2*n+2 by omega] at q
  omega
variable {Ω ι : Type} {M : ℕ}
def score (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome then w i else 0

def equalWeight (w : ι → ℝ) (L : Ω → ι → Option (Fin M))
    (x y : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome ∧ L x i = L y i then w i else 0

set_option maxHeartbeats 4000000 in
theorem packing (S : Finset ι) (E : Finset Ω) (w : ι → ℝ)
    (L : Ω → ι → Option (Fin M)) (B : ℝ)
    (hscore : ∀ x ∈ E, B < score w L x S)
    (hbound : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → equalWeight w L x y S ≤ B) :
    E.card ≤ (M+1)^S.card := by
  let tag (x : Ω) (i : ↥S) := L x i
  have hi : Set.InjOn tag (↑E : Set Ω) := by
    intro x hx y hy h
    by_contra hne
    have he : equalWeight w L x y S = score w L x S := by
      apply sum_congr rfl
      intro i hi
      have hg : L x i = L y i := congrFun h ⟨i,hi⟩
      simp [hg]
    exact (hscore x hx).not_ge (he ▸ hbound x hx y hy hne)
  have hc := card_le_card_of_injOn tag (t:=univ) (by simp) hi
  simpa [Fintype.card_fun] using hc
def bounded (B : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B
def cross (x y : ℚ) : ℤ := x.num * y.den - y.num * x.den

set_option maxHeartbeats 4000000 in
theorem cross_small {x y : ℚ} {B : ℕ} (hx : bounded B x) (hy : bounded B y) :
    (cross x y).natAbs ≤ 2 * B * B := by
  unfold cross
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [two_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)

set_option maxHeartbeats 4000000 in
lemma cross_zero {x y : ℚ} (h : cross x y = 0) : x = y := by
  have h' := sub_eq_zero.mp h
  have a := (Rat.divInt_eq_divInt_iff
    (Int.natCast_ne_zero.mpr x.den_pos.ne')
    (Int.natCast_ne_zero.mpr y.den_pos.ne')).mpr h'
  simpa only [Rat.num_divInt_den] using a

set_option maxHeartbeats 4000000 in
theorem forced {x y : ℚ} {B : ℕ} {D : ℤ} (hx : bounded B x) (hy : bounded B y)
    (hd : D ∣ cross x y) (hD : 2*B*B < D.natAbs) : x = y :=
  cross_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (lt_of_le_of_lt (cross_small hx hy) hD))
def known (S : Finset ι) (L : ℚ → ι → Option (Fin M)) (x : ℚ) : Finset ι :=
  S.filter fun i => (L x i).isSome

set_option maxHeartbeats 4000000 in
theorem rat_list_bound (S : Finset ι) (E : Finset ℚ)
    (D : ι → ℕ) (L : ℚ → ι → Option (Fin M)) (B : ℕ)
    (hcop : (↑S : Set ι).Pairwise (Function.onFun IsCoprime (fun i => (D i : ℤ))))
    (hB : ∀ x ∈ E, bounded B x)
    (hsize : ∀ x ∈ E, 2*B*B < ∏ i ∈ known S L x, D i)
    (hmod : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ known S L x, L x i = L y i → (D i : ℤ) ∣ cross x y) :
    E.card ≤ (M+1)^S.card := by
  let tag (x : ℚ) (i : ↥S) := L x i
  have hi : Set.InjOn tag (↑E : Set ℚ) := by
    intro x hx y hy h
    have hs : ↑(known S L x) ⊆ (↑S : Set ι) := by
      intro i hi
      exact (mem_filter.mp hi).1
    have hd : (∏ i ∈ known S L x, (D i : ℤ)) ∣ cross x y := by
      apply prod_dvd_of_coprime (hcop.mono hs)
      intro i hi
      exact hmod x hx y hy i hi (congrFun h ⟨i, hs hi⟩)
    apply forced (hB x hx) (hB y hy) hd
    rw [← Nat.cast_prod, Int.natAbs_natCast]
    exact hsize x hx
  have hc := card_le_card_of_injOn tag (t:=univ) (by simp) hi
  simpa [Fintype.card_fun] using hc
def missing (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome then 0 else w i

set_option maxHeartbeats 4000000 in
lemma score_add_missing (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :
    score w L x S + missing w L x S = ∑ i ∈ S, w i := by
  unfold score missing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma missing_mono {S T : Finset ι} (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω)
    (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T) :
    missing w L x S ≤ missing w L x T := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i hi _
  split
  · exact le_rfl
  · exact hw i hi

set_option maxHeartbeats 4000000 in
lemma equalWeight_mono {S T : Finset ι} (w : ι → ℝ) (L : Ω → ι → Option (Fin M))
    (x y : Ω) (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T) :
    equalWeight w L x y S ≤ equalWeight w L x y T := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i hi _
  split
  · exact hw i hi
  · exact le_rfl

set_option maxHeartbeats 4000000 in
theorem diffuse {S T : Finset ι} (E : Finset Ω) (w : ι → ℝ)
    (L : Ω → ι → Option (Fin M)) (B ε : ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T)
    (hmiss : ∀ x ∈ E, missing w L x T ≤ ε)
    (hbound : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → equalWeight w L x y T ≤ B)
    (hsize : (M+1)^S.card < E.card) : ∑ i ∈ S, w i ≤ B + ε := by
  by_contra! hp
  apply hsize.not_ge
  refine packing S E w L B ?_ ?_
  · intro x hx
    have hm := (missing_mono w L x hw h).trans (hmiss x hx)
    have he := score_add_missing w L x S
    linarith
  · intro x hx y hy hn
    exact (equalWeight_mono w L x y hw h).trans (hbound x hx y hy hn)
end
end MultiplierLists
end

section
namespace FiniteScales
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine LocalSumProduct
variable {I J F : Type} [Field F] {r a : Finset I} {b l : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j n : ℕ} {e c : ℝ}
abbrev Val (F : Type) [Field F] := Valuation F (WithZero (Multiplicative ℤ))
variable {v : Val F}

def Chart (v : Val F) (r : Finset I) (f : I → F) (K : ℕ → ℕ) (m : ℕ)
    (α : I → ℕ → ℤ) :=
  ∀ j ≤ m, ∀ i ∈ light r f (K m), First v r f (f i) (r.card/K j) (α i j)

set_option maxHeartbeats 4000000 in
lemma make_chart (v : Val F) (hr : r.Nonempty) (f : I → F)
    (hK : StrictMono K) (h2 : 2 ≤ K 0) (m : ℕ) :
    ∃ α : I → ℕ → ℤ, Chart v r f K m α := by
  have h : ∀ i j, ∃ t : ℤ, j ≤ m → i ∈ light r f (K m) →
      First v r f (f i) (r.card/K j) t := by
    intro i j
    by_cases hh : j ≤ m ∧ i ∈ light r f (K m)
    · have hk : 1 < K j := h2.trans (hK.monotone (Nat.zero_le _))
      obtain ⟨t,ht⟩ := first_exists v r f (f i) (r.card/K j)
        (Nat.div_lt_self (card_pos.mpr hr) hk)
        (light_at (hK.monotone hh.1) hh.2 (by omega))
      exact ⟨t,fun _ _ => ht⟩
    · exact ⟨0,fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose α ha using h
  exact ⟨α,fun j hj i hi => ha i j hj hi⟩

variable {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {f : I → F}

def tag (v : Val F) (r : Finset I) (f : I → F) (α : I → ℕ → ℤ) (j : ℕ) (i : I) :=
  atoms v r f (f i) (α i j)

set_option maxHeartbeats 4000000 in
lemma Chart.unique (h : Chart v r f K m α) (hj : j ≤ m)
    {i i' : I} (hi : i ∈ light r f (K m)) (hi' : i' ∈ light r f (K m))
    (he : f i = f i') : α i j = α i' j := by
  apply first_unique (h j hj i hi)
  rw [he]
  exact h j hj i' hi'

set_option maxHeartbeats 4000000 in
lemma Chart.det_tag (h : Chart v r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : det a f (tag v r f α j) := by
  intro i hi i' hi' he
  unfold tag
  rw [h.unique hj (ha hi) (ha hi') he,he]

set_option maxHeartbeats 4000000 in
lemma Chart.thin (h : Chart v r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : Thin r a (tag v r f α j) (K j) := by
  intro i hi
  apply le_trans _ (h j hj i (ha hi)).1
  apply card_le_card
  change blocks a (tag v r f α j) i ⊆ tag v r f α j i
  intro i' hi'
  obtain ⟨hi',e⟩ := cell_iff.mp hi'
  rw [← e]
  apply mem_filter.mpr
  exact ⟨light_sub _ _ _ (ha hi'),by simp [Near]⟩

set_option maxHeartbeats 4000000 in
lemma Chart.representatives (h : Chart v r f K m α) (hj : j ≤ m)
    (hk : 0 < K j) :
    ∃ g : I → F, ((light r f (K m)).image g).card ≤ K j ∧
      ∀ i ∈ light r f (K m), Near v (α i j - 1) (g i) (f i) := by
  obtain ⟨R,hR,hh⟩ := parents_list (j := fun i => α i j) (h j hj)
  have hp : ∀ i, ∃ g : F, i ∈ light r f (K m) →
      g ∈ R ∧ Near v (α i j - 1) g (f i) := by
    intro i
    by_cases hi : i ∈ light r f (K m)
    · obtain ⟨g,hg,he⟩ := hh i hi
      exact ⟨g,fun _ => ⟨hg,he⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hp
  exact ⟨g,(card_le_card (image_subset_iff.mpr (fun i hi => (hg i hi).1))).trans
    (heavy_cap hk hR),fun i hi => (hg i hi).2⟩

set_option maxHeartbeats 4000000 in
lemma mul_id (x z : I → F) (y : J → F) (i : I) (k : J) :
    T x z i = z i * (x i + y k - y k) := by simp [T,mul_comm]

omit [Field F] in
set_option maxHeartbeats 4000000 in
lemma from_hint {f : Ω → B} {g : Ω → F}
    (hn : s.Nonempty) (hd : det s (pair p g) f) {k : ℕ} (hg : (s.image g).card ≤ k) :
    info s f p ≤ s.card * Real.log (16 * (k:ℝ)) := by
  apply sub_cost hd _ _ hn
  exact le_trans (Nat.cast_le.mpr hg)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

set_option maxHeartbeats 4000000 in
lemma left_prediction (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hα : Chart v r (T x z) K m α) (hj : j < m)
    (g : J → F) (hg : ∀ k ∈ light b y (K m), Near v (β k j - 1) (g k) (y k))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, α i (j+1) + 0 < β k j + ord v (z i)) :
    det (a ×ˢ l) (pair (addObs x z y) (col g)) (row (tag v r (T x z) α (j+1))) := by
  intro i hi u hu he
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp hu
  have hz : z i.1 = z u.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  have ht : g i.2 = g u.2 := (Prod.mk.inj he).2
  have hi' := read_product (h.nz _ (light_sub _ _ _ (ha hi1))) (mul_id x z y i.1 i.2)
    (hg _ (hl hi2)) (i := α i.1 (j+1)) (by have := hbad _ hi1 _ hi2; omega)
  have hu' := read_product (h.nz _ (light_sub _ _ _ (ha hu1))) (mul_id x z y u.1 u.2)
    (hg _ (hl hu2)) (i := α u.1 (j+1)) (by have := hbad _ hu1 _ hu2; omega)
  rw [hz,hs,ht] at hi'
  exact (common_approximation (hα _ hj _ (ha hi1)) (hα _ hj _ (ha hu1)) hi' hu').2

set_option maxHeartbeats 4000000 in
lemma right_prediction (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hβ : Chart v b y K m β) (hj : j < m)
    (g : I → F) (hg : ∀ i ∈ light r (T x z) (K m), Near v (α i j - 1) (g i) (T x z i))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, β k (j+1) + ord v (z i) + 0 < α i j) :
    det (a ×ˢ l) (pair (addObs x z y) (row g)) (col (tag v b y β (j+1))) := by
  intro i hi u hu he
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp hu
  have hz : z i.1 = z u.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  have ht : g i.1 = g u.1 := (Prod.mk.inj he).2
  have hi' := read_summand (h.nz _ (light_sub _ _ _ (ha hi1))) (mul_id x z y i.1 i.2)
    (hg _ (ha hi1)) (j := β i.2 (j+1)) (by have := hbad _ hi1 _ hi2; omega)
  have hu' := read_summand (h.nz _ (light_sub _ _ _ (ha hu1))) (mul_id x z y u.1 u.2)
    (hg _ (ha hu1)) (j := β u.2 (j+1)) (by have := hbad _ hu1 _ hu2; omega)
  rw [hz,hs,ht] at hi'
  exact (common_approximation (hβ _ hj _ (hl hi2)) (hβ _ hj _ (hl hu2)) hi' hu').2

set_option maxHeartbeats 4000000 in
theorem no_mismatch (h : Context r b x z y e c K m)
    (hα : Chart v r (T x z) K m α) (hβ : Chart v b y K m β) :
    NoMismatch r b x z y K m c α β (fun i => ord v (z i)) 0 := by
  intro j hj a ha l hl ht
  have ha' := ha.trans (light_sub ..)
  have hl' := hl.trans (light_sub ..)
  have hn := ht.nonempty h.cp (h.nr.product h.ns)
  constructor
  · intro bad
    obtain ⟨g,hg,he⟩ := hβ.representatives hj.le (h.pos j)
    apply cut_row h ha' hl' ht (hα.thin hj ha) (hα.det_tag hj ha)
    have hsize := (card_le_card (image_mono g hl)).trans hg
    exact from_hint hn (left_prediction h ha hl hα hj g he bad) (col_hint hsize a)
  · intro bad
    obtain ⟨g,hg,he⟩ := hα.representatives hj.le (h.pos j)
    apply cut_col h ha' hl' ht (hβ.thin hj hl) (hβ.det_tag hj hl)
    have hsize := (card_le_card (image_mono g ha)).trans hg
    exact from_hint hn (right_prediction h ha hl hβ hj g he bad) (row_hint hsize l)

def misses (v : Val F) (R V : Finset F) (α : I → ℕ → ℤ) (z : I → F)
    (k : ℕ) (i : I) : Prop :=
  ∃ g : ℤ, 0 < g ∧ α i 1 + g ≤ α i k ∧ ∀ t ∈ centres R V, ¬ Rel v g (z i) t

set_option maxHeartbeats 4000000 in
lemma resolve_misses {R V : Finset F} {j : ℕ} (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m))
    (hα : Chart v r (T x z) K m α) (hm : 1 ≤ m)
    (hu : ∀ i ∈ a, ∃ t ∈ R, Near v (α i j-1) t (T x z i))
    (hw : ∀ k ∈ l, ∃ u ∈ V, Near v (β k m-1) u (y k))
    (hk : ∀ i ∈ a, ∀ k ∈ l, α i j ≤ β k m + ord v (z i))
    (hbad : ∀ i ∈ a, misses v R V α z j i) :
    det (a ×ˢ l) (addObs x z y) (row (tag v r (T x z) α 1)) := by
  intro i hi u he eq
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp he
  obtain ⟨g,hg,hj,hmiss⟩ := hbad _ hi1
  obtain ⟨g',hg',hj',hmiss'⟩ := hbad _ hu1
  have hz : z i.1 = z u.1 := (Prod.mk.inj eq).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj eq).1
  have ht := mul_id x z y i.1 i.2
  have hk' := hk _ hi1 _ hi2
  rw [hz,hs] at ht
  rw [hz] at hk' hmiss
  have hne := h.nz _ (light_sub _ _ _ (ha hu1))
  exact (unique_output hne ht (mul_id x z y u.1 u.2) (hα _ hm _ (ha hi1))
    (hα _ hm _ (ha hu1)) hg hg' hj hj' hk' (hk _ hu1 _ hu2)
    (hu _ hi1) (hu _ hu1) (hw _ hi2) (hw _ hu2) hmiss hmiss').2

set_option maxHeartbeats 4000000 in
lemma from_alignment {D : ℕ → ℤ} {i : I}
    (hi : Aligned α D (fun i => ord v (z i)) 0 m i) :
    MultiplierLists.Fits (α i) D (ord v (z i)) m := by
  intro j hj
  simpa only [add_zero] using hi j hj

def precisionList (v : Val F) (x z : I → F) (A : Finset I)
    (R : Finset F) (n : ℕ) : Prop :=
  ∀ i ∈ A, ∀ u ∈ A, ∀ w ∈ A, T x z u = T x z w →
    ∀ g : ℤ, 0 < g → g ≤ (n:ℤ) * (ord v (z w) - ord v (z u)) →
    ∃ t ∈ R, Rel v g (z i) t

set_option maxHeartbeats 4000000 in
lemma covering {G A : Finset I} {R V : Finset F} {D : ℕ → ℤ}
    (hα : Chart v r (T x z) K (2*n+4) α)
    (hg : G ⊆ light r (T x z) (K (2*n+4)))
    (hal : ∀ i ∈ G, Aligned α D (fun i => ord v (z i)) 0 (2*n+4) i)
    (hs : A ⊆ G) (hn : ∀ i ∈ A, ¬ misses v R V α z (2*n+3) i) :
    precisionList v x z A (centres R V) n := by
  intro i hi u hu w hw he g h0 hbound
  have ha : ∀ j ≤ 2*n+4, α u j = α w j :=
    fun j hj => hα.unique hj (hg (hs hu)) (hg (hs hw)) he
  have hu' := from_alignment (hal u (hs hu))
  have hw' := from_alignment (hal w (hs hw))
  have hw'' : MultiplierLists.Fits (α u) D (ord v (z w)) (2*n+4) := by
    intro j hj
    rw [ha (j+1) hj,ha j hj.le]
    exact hw' j hj
  have h1 := (MultiplierLists.global_precision n hu' hw''
    (from_alignment (hal i (hs hi)))).1
  by_contra! hmiss
  exact hn i hi ⟨g,h0,le_trans (add_le_add_right hbound _) h1,hmiss⟩

 
set_option maxHeartbeats 4000000 in
theorem finite_lists (v : Val F) (h : Context r b x z y e c K (2*n+4)) (h2 : 2 ≤ K 0) :
    ∃ A ⊆ r, ((r \ A).card:ℝ) ≤ (8*((2*n+4 : ℕ):ℝ)+5)*c*r.card ∧
    ∃ R : Finset F, (0:F) ∉ R ∧ R.card ≤ K (2*n+3)^2 * K (2*n+4)^2 ∧
    precisionList v x z A R n := by
  let m := 2*n+4
  let j := 2*n+3
  have hm : 1 ≤ m := by unfold m; omega
  have hj : j < m := by unfold j m; omega
  have hj' : j+1 = m := rfl
  obtain ⟨α,hα⟩ := make_chart v h.nr (T x z) h.inc h2 m
  obtain ⟨β,hβ⟩ := make_chart v h.ns y h.inc h2 m
  obtain ⟨D,G,hG,hsize,hfit,hY⟩ := align h (no_mismatch h hα hβ)
  let P := light r (T x z) (K m)
  let Q := light b y (K m)
  let l := Q.filter (fun k => D m ≤ β k m)
  obtain ⟨g,hg,hu⟩ := hα.representatives hj.le (h.pos j)
  obtain ⟨f,hf,hw⟩ := hβ.representatives le_rfl (h.pos m)
  let R := P.image g
  let V := Q.image f
  have hl : l ⊆ b := (filter_subset _ _).trans (light_sub ..)
  have hleft : G ⊆ r := hG.trans (light_sub ..)
  have move : ∀ a ⊆ G, (∀ i ∈ a, misses v R V α z j i) →
      Big (r ×ˢ b) (a ×ˢ l) c → False := by
    intro a ha hbad hb
    have ha' := ha.trans hG
    have read : det (a ×ˢ l) (addObs x z y) (row (tag v r (T x z) α 1)) := by
      apply resolve_misses h ha' hα hm (β := β) (j := j) _ _ _ hbad
      · intro i hi
        exact ⟨g i,mem_image_of_mem _ (ha' hi),hu i (ha' hi)⟩
      · intro k hk
        exact ⟨f k,mem_image_of_mem _ (mem_filter.mp hk).1,hw k (mem_filter.mp hk).1⟩
      · intro i hi k hk
        have hh : α i j ≤ D (j+1) + ord v (z i) + 0 := (hfit i (ha hi) j hj).2
        have hy : D m ≤ β k m := (mem_filter.mp hk).2
        rw [hj', add_zero] at hh
        exact hh.trans (add_le_add_left hy _)
    apply cut_row h (ha.trans hleft) hl hb (j := 0) (hα.thin hm ha') (hα.det_tag hm ha')
    rw [FiniteInformation.zero read]
    have hi : (1:ℝ) ≤ K 0 := by exact_mod_cast h.base
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  obtain ⟨A,hA,hloss,hn⟩ := remove_small h hsize (misses v R V α z j) (hY m) move
  refine ⟨A,hA.trans hleft,hloss,centres R V,?_,?_,covering hα hG hfit hA hn⟩
  · exact notMem_erase _ _
  · exact (card_centres R V).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) (Nat.pow_le_pow_left hf 2))

end
end FiniteScales
end
