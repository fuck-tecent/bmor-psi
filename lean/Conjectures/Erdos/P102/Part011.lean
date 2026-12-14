import Mathlib
import Conjectures.Erdos.P102.Part010

section SourceOrtho

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {X Y : α → ℝ} {a b w ε δ : ℝ} {N : ℕ}

theorem extent (X : α → ℝ) (hne : E.Nonempty) :
    ∃ i ∈ E, ∃ j ∈ E, ∀ s ∈ E, ∀ t ∈ E, |X s-X t| ≤ X j-X i := by
  obtain ⟨i,hi,h⟩ := E.exists_min_image X hne
  obtain ⟨j,hj,k⟩ := E.exists_max_image X hne
  exact ⟨i,hi,j,hj,fun s hs t ht => abs_le.mpr
    ⟨by linarith only [h s hs,k t ht],sub_le_sub (k s hs) (h t ht)⟩⟩

theorem different (h : 1 < E.card) (hi : Set.InjOn (fun i => (X i,Y i)) ↑E)
    (hx : ∀ i ∈ E, ∀ j ∈ E, |X i - X j| ≤ b-a)
    (hy : ∀ i ∈ E, ∀ j ∈ E, |Y i - Y j| ≤ b-a) : a < b := by
  by_contra! h'
  apply h.not_ge
  apply card_le_one.mpr
  intro i h₁ j h₂
  have hh : b-a ≤ 0 := sub_nonpos.mpr h'
  exact hi h₁ h₂ (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp ((hx i h₁ j h₂).trans hh)))
    (sub_eq_zero.mp (abs_nonpos_iff.mp ((hy i h₁ j h₂).trans hh))))

structure Grid (A B C D : α → β) (E : Finset α) (X Y : α → ℝ) (ε : ℝ) : Prop where
  sites : Set.InjOn (fun i => (X i,Y i)) ↑E
  horiz : Pair A B E
  vert : Pair C D E
  thinA : Thin A E X Y ε
  thinB : Thin B E X Y ε
  thinC : Thin C E Y X ε
  thinD : Thin D E Y X ε
  across : Order C D E Y
  along : Order A B E X

theorem Grid.canCut (p : Grid A B C D E X Y ε)
    (hr : 0 ≤ r) (hn : 1 ≤ (N:ℝ)*r) (ha : 0 ≤ ε)
    (he : ε * (N + (2:ℝ)) < 1) : CanCut A B C D E r := by
  intro R hR h
  have hi := p.sites.mono (coe_subset.mpr hR)
  have hn' := card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨i,hi',j,hj,hx⟩ := extent X hn'
  obtain ⟨k,hk,l,hl,hy⟩ := extent Y hn'
  rcases le_total (X j-X i) (Y l-Y k) with hh|hh
  · have hx' s hs t ht := (hx s hs t ht).trans hh
    exact .inl (ordered_split hr hn ha he (p.thinA.mono hR) (p.thinB.mono hR)
      (p.vert.mono hR) (p.across.mono hR) hk hl (different h hi hx' hy) hx')
  · have hy' s hs t ht := (hy s hs t ht).trans hh
    exact .inr (ordered_split hr hn ha he (p.thinC.mono hR) (p.thinD.mono hR)
      (p.horiz.mono hR) (p.along.mono hR) hi' hj (different h hi hx hy') hy')

theorem grid_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ (A B C D : α → β) (E : Finset α) (X Y : α → ℝ),
        Grid A B C D E X Y ε → (E.card : ℝ) ≤ δ * area A B C D E + K := by
  obtain ⟨K,hK,hh⟩ := bounded (α := α) (β := β) δ hδ
  have hr : 0 < loss δ := by unfold loss; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / loss δ)
  have hn := ((div_lt_iff₀ hr).mp hN).le
  let ε := 1 / (2 * (N + (2:ℝ)))
  have ha : 0 < ε := by unfold ε; positivity
  have he : ε * (N + (2:ℝ)) < 1 := by
    unfold ε
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨ε,ha,K,hK,fun _ _ _ _ E _ _ p => hh _ _ _ _ _ p.horiz p.vert
    (p.canCut hr.le hn ha.le he) E Subset.rfl⟩

def FamilyOf (A : α → β) (E : Finset α) (X Y : α → ℝ)
    (u a : β → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ E, Y i = u (A i) * X i + a (A i) ∧ |u (A i)| ≤ ε

theorem FamilyOf.thin {u a : β → ℝ} (h : FamilyOf A E X Y u a ε) : Thin A E X Y ε := by
  intro i hi j hj he
  rw [(h i hi).1,(h j hj).1,← he,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (abs_nonneg _)

theorem FamilyOf.order {u a : β → ℝ} (h : FamilyOf A E X Y u a ε)
    (hb : FamilyOf B E X Y u a ε)
    (ho : (∀ i ∈ E, u (A i) < u (B i)) ∨ ∀ i ∈ E, u (B i) < u (A i)) :
    Order A B E X := by
  intro t
  let f (z : β) := u z * t + a z
  have he (i) (hi : i ∈ E) : f (B i) - f (A i) = (u (B i)-u (A i))*(t-X i) := by
    unfold f
    linear_combination (h i hi).1 - (hb i hi).1
  rcases ho with ho|ho
  · refine ⟨f,f,fun i hi => ?_⟩
    have hu := sub_pos.mpr (ho i hi)
    constructor
    · intro he'
      exact sub_pos.mp (by rw [he i hi]; exact mul_pos hu (sub_pos.mpr he'))
    · intro he'
      exact sub_neg.mp (by rw [he i hi]; exact mul_neg_of_pos_of_neg hu (sub_neg.mpr he'))
  · refine ⟨fun z => -f z,fun z => -f z,fun i hi => ?_⟩
    have hu := sub_neg.mpr (ho i hi)
    constructor
    · intro he'
      exact neg_lt_neg (sub_neg.mp (by rw [he i hi]; exact mul_neg_of_neg_of_pos hu (sub_pos.mpr he')))
    · intro he'
      exact neg_lt_neg (sub_pos.mp (by rw [he i hi]; exact mul_pos_of_neg_of_neg hu (sub_neg.mpr he')))

theorem grid_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (A B C D : α → β) (E : Finset α) (X Y : α → ℝ), Grid A B C D E X Y ε →
        size A E ≤ n → size B E ≤ n → size C E ≤ n → size D E ≤ n →
        (E.card : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨ε,hε,K,hK,hg⟩ := grid_bound (α := α) (β := β) (δ/8) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (K/(δ/2))
  refine ⟨ε,hε,N,?_⟩
  intro n hn A B C D E X Y hp h₁ h₂ h₃ h₄
  have hh : K < (n:ℝ) * (δ/2) := (div_lt_iff₀ (by positivity)).mp
    (hN.trans_le (Nat.cast_le.mpr hn))
  have hnn : 0 < (n:ℝ) := pos_of_mul_pos_left ((zero_lt_one.trans_le hK).trans hh)
    (by positivity)
  have hn' : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hnn)
  have ht := le_self_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast hn') (show 2 ≠ (0:ℕ) by decide)
  have hx : area A B C D E ≤ (n + (n:ℝ)) * (n + (n:ℝ)) :=
    mul_le_mul (add_le_add h₁ h₂) (add_le_add h₃ h₄) (w_nn _ _ _) (by positivity)
  linarith only [hg A B C D E X Y hp,hh,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ δ/2 by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ δ/8 by positivity)]

end FourLines.Bands
end
end SourceOrtho

section SourceFourLines

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

structure Board where
  labels : Finset (EuclideanSpace ℝ (Fin 2))
  X : (EuclideanSpace ℝ (Fin 2)) → ℝ
  Y : (EuclideanSpace ℝ (Fin 2)) → ℝ
  m : (EuclideanSpace ℝ (Fin 2)) → ℝ
  h : (EuclideanSpace ℝ (Fin 2)) → ℝ
  unique : Set.InjOn (fun i => (m i,h i)) ↑labels

namespace Board
variable {P : Board}

def Lines (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) :=
  ∀ i ∈ E, A i ∈ P.labels ∧ P.Y i = P.m (A i) * P.X i + P.h (A i)

def Sites (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Set.InjOn (fun i => (P.X i,P.Y i)) ↑E

def Before (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) :=
  ∀ i ∈ E, P.m (A i) < P.m (B i)

structure Marked (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) : Prop where
  sites : P.Sites E
  a : P.Lines E A
  b : P.Lines E B
  c : P.Lines E C
  d : P.Lines E D
  ab : P.Before E A B
  bc : P.Before E B C
  cd : P.Before E C D

theorem Lines.mono (h : P.Lines E A) (hs : S ⊆ E) : P.Lines S A :=
  fun i hi => h i (hs hi)

theorem Before.mono (h : P.Before E A B) (hs : S ⊆ E) : P.Before S A B :=
  fun i hi => h i (hs hi)

theorem Before.trans (h : P.Before E A B) (hk : P.Before E B C) : P.Before E A C :=
  fun i hi => (h i hi).trans (hk i hi)

theorem Marked.mono (h : P.Marked E A B C D) (hs : S ⊆ E) : P.Marked S A B C D :=
  ⟨h.sites.mono (coe_subset.mpr hs),h.a.mono hs,h.b.mono hs,h.c.mono hs,h.d.mono hs,
    h.ab.mono hs,h.bc.mono hs,h.cd.mono hs⟩

theorem size_map {α β : Type*} {A : α → β} {E : Finset α} {L : Finset β}
    (h : ∀ i ∈ E, A i ∈ L) : size A E ≤ L.card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h j hj

theorem Lines.bound (h : P.Lines E A) : size A E ≤ P.labels.card :=
  size_map (fun i hi => (h i hi).1)

theorem Sites.pair (hs : P.Sites E) (ha : P.Lines E A) (hb : P.Lines E B)
    (h : P.Before E A B) : Pair A B E := by
  intro i hi j hj he
  have he₁ : A i = A j := congrArg Prod.fst he
  have he₂ : B i = B j := congrArg Prod.snd he
  have ha' := (ha j hj).2
  have hb' := (hb j hj).2
  rw [← he₁] at ha'
  rw [← he₂] at hb'
  have hx : P.X i = P.X j := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (h i hi).ne)
    linear_combination -(ha i hi).2 + (hb i hi).2 + ha' - hb'
  exact hs hi hj (Prod.ext hx (show P.Y i = P.Y j by rw [(ha i hi).2,hx,← ha']))

def reflect (P : Board) : Board where
  labels := P.labels
  X i := -P.X i
  Y := P.Y
  m i := -P.m i
  h := P.h
  unique := by
    intro i hi j hj he
    exact P.unique hi hj (Prod.ext (neg_injective (congrArg Prod.fst he)) (show P.h i = P.h j from congrArg Prod.snd he))

theorem Lines.reflect (h : P.Lines E A) : P.reflect.Lines E A := by
  intro i hi
  simpa only [Board.reflect,neg_mul_neg] using h i hi

theorem Before.reflect (h : P.Before E A B) : P.reflect.Before E B A :=
  fun i hi => neg_lt_neg (h i hi)

theorem Marked.reflect (h : P.Marked E A B C D) : P.reflect.Marked E D C B A := by
  refine ⟨?_,h.d.reflect,h.c.reflect,h.b.reflect,h.a.reflect,h.cd.reflect,h.bc.reflect,h.ab.reflect⟩
  intro i hi j hj he
  exact h.sites hi hj (Prod.ext (neg_injective (congrArg Prod.fst he)) (show P.Y i = P.Y j from congrArg Prod.snd he))

def ratio (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (i : (EuclideanSpace ℝ (Fin 2))) :=
  ((P.m (B i) - P.m (A i)) * (P.m (D i) - P.m (C i))) /
  ((P.m (C i) - P.m (A i)) * (P.m (D i) - P.m (B i)))

theorem ratio_reflect (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (i : (EuclideanSpace ℝ (Fin 2))) :
    P.reflect.ratio D C B A i = P.ratio A B C D i := by
  unfold ratio
  simp only [reflect]
  congr 1 <;> ring

end Board

end FourLines.Bands
end
end SourceFourLines

section SourcePivot

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {f g : β → ℝ} {n : ℕ} {δ : ℝ}

def twins (B : α → β) (E : Finset α) :=
  (E ×ˢ E).filter fun z => B z.1 = B z.2

def ordered (A B : α → β) (E : Finset α) (f : β → ℝ) :=
  (twins B E).filter fun z => f (A z.1) ≤ f (A z.2)

def hit (A B : α → β) (E : Finset α) (f g : β → ℝ) (t : ℝ) :=
  E.filter fun i => f (A i) ≤ t ∧ t < g (B i)

theorem twins_count (B : α → β) (E : Finset α) :
    (E.card : ℝ)^2 ≤ size B E * (twins B E).card := by
  let G (j) := E.filter fun i => B i = j
  have he : (E.card : ℝ) = ∑ j ∈ E.image B, ((G j).card : ℝ) := by
    have hc : E.card = ∑ j ∈ E.image B, (G j).card :=
      card_eq_sum_card_fiberwise (f := B) (fun _ hi => mem_image_of_mem _ hi)
    exact_mod_cast hc
  have ht : ((twins B E).card : ℝ) = ∑ j ∈ E.image B, ((G j).card : ℝ)^2 := by
    have h : Set.MapsTo (fun z : α × α => B z.1) (↑(twins B E)) ↑(E.image B) :=
      fun z hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    have hj : (twins B E).filter (fun z => B z.1 = j) = G j ×ˢ G j := by
      ext z
      simp only [twins,G,mem_filter,mem_product]
      grind
    rw [hj,card_product,Nat.cast_mul,sq]
  rw [ht,he]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,size] using
    sum_mul_sq_le_sq_mul_sq (E.image B) (fun _ => (1:ℝ)) (fun j => ((G j).card : ℝ))

theorem twins_half (A B : α → β) (E : Finset α) (f : β → ℝ) :
    (twins B E).card ≤ 2 * (ordered A B E f).card := by
  let H := ordered A B E f
  have he : twins B E ⊆ H ∪ H.image Prod.swap := by
    rintro ⟨i,j⟩ h
    rcases le_total (f (A i)) (f (A j)) with hle|hle
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hle⟩)
    obtain ⟨h,hb⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    refine mem_union_right _ (mem_image.mpr ⟨(j,i),?_,rfl⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,hb.symm⟩,hle⟩
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem Pair.cover (hp : Pair A B E) (ho : ∀ i ∈ E, f (A i) < g (B i)) :
    ((ordered A B E f).card : ℝ) ≤
      ∑ j ∈ E.image A, ((hit A B E f g (f j)).card : ℝ) := by
  let H := ordered A B E f
  have h : Set.MapsTo (fun z : α × α => A z.2) (↑H) ↑(E.image A) :=
    fun z hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    subst j
    exact mem_filter.mpr ⟨hx,hf,(ho _ hy).trans_eq (congrArg g hb.symm)⟩
  · rintro ⟨x,y⟩ hz ⟨s,t⟩ hs he
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨hs,hj'⟩ := mem_filter.mp hs
    obtain ⟨hz,hb⟩ := mem_filter.mp (mem_filter.mp hz).1
    obtain ⟨hs,hb'⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact Prod.ext he (hp (mem_product.mp hz).2 (mem_product.mp hs).2
      (Prod.ext (hj.trans hj'.symm) (hb.symm.trans ((congrArg B he).trans hb'))))

def Many (n : ℕ) (δ : ℝ) (E : Finset α) : Prop :=
  δ * (n:ℝ)^2 ≤ E.card

def trim (δ : ℝ) : ℝ := δ^2 / 2

theorem trim_pos (hd : 0 < δ) : 0 < trim δ := by unfold trim; positivity

theorem Many.weaken (h : Many n δ E) (hd : d ≤ δ) : Many n d E :=
  le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) h

theorem Many.nonempty (h : Many n δ E) (hd : 0 < δ) (hn : 0 < n) :
    E.Nonempty := by
  have hh : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) h
  exact card_pos.mp (by exact_mod_cast hh)

theorem Many.pivot (h : Many n δ E) (hd : 0 < δ) (hn : 0 < n)
    (hp : Pair A B E) (ha : size A E ≤ n) (hb : size B E ≤ n)
    (ho : ∀ i ∈ E, f (A i) < g (B i)) :
    ∃ S ⊆ E, Many n (trim δ) S ∧ ∃ t : ℝ, ∀ i ∈ S, f (A i) ≤ t ∧ t < g (B i) := by
  let L j := ((hit A B E f g (f j)).card : ℝ)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (E.image A) L ((h.nonempty hd hn).image _)
  have he : ((ordered A B E f).card : ℝ) ≤ n * L j := by
    refine (hp.cover ho).trans ?_
    have hl := sum_le_card_nsmul (E.image A) L (L j) hmax
    rw [nsmul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have hh : ((twins B E).card : ℝ) ≤ 2 * n * L j := by
    have hu : ((twins B E).card : ℝ) ≤ 2 * (ordered A B E f).card := by
      exact_mod_cast twins_half A B E f
    linarith only [hu,he]
  have hl := (pow_le_pow_left₀ (show 0 ≤ δ * (n:ℝ)^2 by positivity) h 2).trans
    ((twins_count B E).trans (mul_le_mul hb hh (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  refine ⟨hit A B E f g (f j),filter_subset _ _,?_,f j,fun i hi => (mem_filter.mp hi).2⟩
  change δ^2 / 2 * (n:ℝ)^2 ≤ L j
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^2 by positivity)
  linarith only [hl]

theorem Many.either (h : Many n δ E) (p : α → Prop) :
    ∃ S ⊆ E, Many n (δ / 2) S ∧ ((∀ i ∈ S, p i) ∨ ∀ i ∈ S, ¬p i) := by
  by_cases hh : Many n (δ/2) (E.filter p)
  · exact ⟨_,filter_subset _ _,hh,.inl fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨E.filter (fun i => ¬p i),filter_subset _ _,?_,.inr fun _ hi => (mem_filter.mp hi).2⟩
  have he : ((E.filter p).card : ℝ) + (E.filter fun i => ¬p i).card = E.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := E) p
  unfold Many at *
  linarith only [he,h,not_le.mp hh]

end FourLines.Bands
end
end SourcePivot

section SourceSelect

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {n : ℕ} {δ : ℝ} {a b c f : β → ℝ}

def twice (δ : ℝ) := trim (trim δ)

theorem twice_pos (hd : 0 < δ) : 0 < twice δ :=
  trim_pos (trim_pos hd)

theorem Many.before (h : Many n δ E) (hd : 0 < δ) (hn : 0 < n)
    (hp : Pair A C E) (hq : Pair A D E) (ha : size A E ≤ n)
    (hc : size C E ≤ n) (hf : size D E ≤ n)
    (ho : ∀ i ∈ E, a (A i) < c (C i) ∧ a (A i) < c (D i)) :
    ∃ S ⊆ E, Many n (twice δ) S ∧ ∃ t : ℝ,
      ∀ i ∈ S, a (A i) ≤ t ∧ t < c (C i) ∧ t < c (D i) := by
  obtain ⟨U,hu,h₁,x,hx⟩ := h.pivot hd hn hp ha hc (fun i hi => (ho i hi).1)
  obtain ⟨S,hs,h₂,y,hy⟩ := h₁.pivot (trim_pos hd) hn (hq.mono hu)
    ((size_mono A hu).trans ha) ((size_mono D hu).trans hf) (fun i hi => (ho i (hu hi)).2)
  exact ⟨S,hs.trans hu,h₂,min x y,fun i hi =>
    ⟨le_min (hx i (hs hi)).1 (hy i hi).1,(min_le_left x y).trans_lt (hx i (hs hi)).2,
      (min_le_right x y).trans_lt (hy i hi).2⟩⟩

theorem Many.between (h : Many n δ E) (hd : 0 < δ) (hn : 0 < n)
    (hp : Pair A C E) (hq : Pair A D E) (hj : Pair B C E) (hk : Pair B D E)
    (ha : size A E ≤ n) (hb : size B E ≤ n) (hc : size C E ≤ n) (hf : size D E ≤ n)
    (ho : ∀ i ∈ E, (a (A i) < c (C i) ∧ a (A i) < c (D i)) ∧
                   (a (B i) < c (C i) ∧ a (B i) < c (D i))) :
    ∃ S ⊆ E, Many n (twice (twice δ)) S ∧ ∃ t : ℝ, ∀ i ∈ S,
      a (A i) ≤ t ∧ a (B i) ≤ t ∧ t < c (C i) ∧ t < c (D i) := by
  obtain ⟨U,hu,h₁,x,hx⟩ := h.before hd hn hp hq ha hc hf (fun i hi => (ho i hi).1)
  obtain ⟨S,hs,h₂,y,hy⟩ := h₁.before (twice_pos hd) hn (hj.mono hu) (hk.mono hu)
    ((size_mono B hu).trans hb) ((size_mono C hu).trans hc) ((size_mono D hu).trans hf)
    (fun i hi => (ho i (hu hi)).2)
  refine ⟨S,hs.trans hu,h₂,max x y,?_⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hx i (hs hi)
  obtain ⟨k₁,k₂,k₃⟩ := hy i hi
  exact ⟨h₁.trans (le_max_left _ _),k₁.trans (le_max_right _ _),
    max_lt h₂ k₂,max_lt h₃ k₃⟩

theorem Many.comparable (h : Many n δ E) (hd : 0 < δ) (hn : 0 < n)
    (hp : Pair A C E) (ha : size A E ≤ n) (hc : size C E ≤ n)
    (ho : ∀ i ∈ E, 0 < a (A i) ∧ a (A i) < K*c (C i) ∧ c (C i) < K*a (A i)) :
    ∃ S ⊆ E, Many n (trim δ) S ∧ ∃ t : ℝ, 0 < t ∧
      ∀ i ∈ S, a (A i) ≤ t ∧ t < K*c (C i) ∧ c (C i) < K*a (A i) := by
  obtain ⟨S,hs,h₁,t,ht⟩ := h.pivot (g := fun j => K*c j) hd hn hp ha hc
    (fun i hi => (ho i hi).2.1)
  obtain ⟨i,hi⟩ := h₁.nonempty (trim_pos hd) hn
  exact ⟨S,hs,h₁,t,(ho i (hs hi)).1.trans_le (ht i hi).1,fun j hj =>
    ⟨(ht j hj).1,(ht j hj).2,(ho j (hs hj)).2.2⟩⟩

end FourLines.Bands
end
end SourceSelect

section SourceBandsClose

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

structure Pairs (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) : Prop where
  sites : P.Sites E
  a : P.Lines E A
  b : P.Lines E B
  c : P.Lines E C
  d : P.Lines E D
  ab : P.Before E A B
  cd : P.Before E C D
  ac : Pair A C E
  ad : Pair A D E
  bc : Pair B C E
  bd : Pair B D E

theorem Pairs.mono (h : P.Pairs E A B C D) (hs : S ⊆ E) : P.Pairs S A B C D :=
  ⟨h.sites.mono (coe_subset.mpr hs),h.a.mono hs,h.b.mono hs,h.c.mono hs,h.d.mono hs,
    h.ab.mono hs,h.cd.mono hs,h.ac.mono hs,h.ad.mono hs,h.bc.mono hs,h.bd.mono hs⟩

theorem Marked.outer (h : P.Marked E A B C D) : P.Pairs E A B C D :=
  ⟨h.sites,h.a,h.b,h.c,h.d,h.ab,h.cd,
    h.sites.pair h.a h.c (h.ab.trans h.bc),h.sites.pair h.a h.d (h.ab.trans (h.bc.trans h.cd)),
    h.sites.pair h.b h.c h.bc,h.sites.pair h.b h.d (h.bc.trans h.cd)⟩

theorem Marked.inner (h : P.Marked E A B C D) : P.Pairs E B C A D :=
  ⟨h.sites,h.b,h.c,h.a,h.d,h.bc,h.ab.trans (h.bc.trans h.cd),
    (h.sites.pair h.a h.b h.ab).swap,h.outer.bd,
    h.outer.ac.swap,h.sites.pair h.c h.d h.cd⟩

def Y' (P : Board) (p t : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) := (P.Y i - p * P.X i) / t
def u (P : Board) (p t : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) := (P.m i - p) / t
def w (P : Board) (p t : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) := t / (P.m i - p)

theorem Lines.horiz (h : P.Lines E A) (he : 0 < ε) (ht : 0 < t)
    (hu : ∀ i ∈ E, |P.m (A i) - p| ≤ ε^2*t) :
    FamilyOf A E P.X (P.Y' p (ε*t)) (P.u p (ε*t)) (fun l => P.h l / (ε*t)) ε := by
  intro i hi
  constructor
  · rw [Y',(h i hi).2,u]
    ring
  · rw [u,abs_div,abs_of_pos (mul_pos he ht),div_le_iff₀ (mul_pos he ht)]
    linarith only [hu i hi]

theorem Lines.vert (h : P.Lines E A) (he : 0 < ε) (ht : 0 < t)
    (hu : ∀ i ∈ E, t < |P.m (A i) - p|) :
    FamilyOf A E (P.Y' p (ε*t)) P.X (P.w p (ε*t)) (fun l => -P.h l / (P.m l-p)) ε := by
  intro i hi
  have hh := ht.trans (hu i hi)
  constructor
  · have hn := abs_pos.mp hh
    rw [Y',(h i hi).2,w]
    field_simp
    ring
  · rw [w,abs_div,abs_of_pos (mul_pos he ht),div_le_iff₀ hh]
    exact mul_le_mul_of_nonneg_left (hu i hi).le he.le

theorem Pairs.grid (h : P.Pairs E A B C D) (he : 0 < ε) (ht : 0 < t)
    (hs : ∀ i ∈ E, |P.m (A i) - p| ≤ ε^2*t ∧ |P.m (B i) - p| ≤ ε^2*t ∧
                   t < |P.m (C i)-p| ∧ t < |P.m (D i)-p|)
    (ho : (∀ i ∈ E, P.w p (ε*t) (C i) < P.w p (ε*t) (D i)) ∨
           ∀ i ∈ E, P.w p (ε*t) (D i) < P.w p (ε*t) (C i)) :
    Grid A B C D E P.X (P.Y' p (ε*t)) ε := by
  have ha := h.a.horiz he ht (fun i hi => (hs i hi).1)
  have hb := h.b.horiz he ht (fun i hi => (hs i hi).2.1)
  have hc := h.c.vert he ht (fun i hi => (hs i hi).2.2.1)
  have hf := h.d.vert he ht (fun i hi => (hs i hi).2.2.2)
  refine ⟨?_,h.sites.pair h.a h.b h.ab,h.sites.pair h.c h.d h.cd,ha.thin,hb.thin,
    hc.thin,hf.thin,hc.order hf ho,ha.order hb (.inl ?_)⟩
  · intro i hi j hj hq
    have h₁ : P.X i = P.X j := congrArg Prod.fst hq
    have h₂ : P.Y' p (ε*t) i = P.Y' p (ε*t) j := congrArg Prod.snd hq
    rw [Y',Y',h₁,div_left_inj' (mul_pos he ht).ne'] at h₂
    exact h.sites hi hj (Prod.ext h₁ (sub_left_inj.mp h₂))
  · intro i hi
    exact div_lt_div_of_pos_right (show P.m (A i)-p < P.m (B i)-p by linarith only [h.ab i hi]) (mul_pos he ht)

def Narrow (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (η : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) :=
  ∀ p : ℝ, P.m (A i) ≤ p → p < P.m (B i) →
    P.m (B i) - P.m (A i) < η * |P.m (C i)-p| ∧
    P.m (B i) - P.m (A i) < η * |P.m (D i)-p|

def mass (δ : ℝ) : ℝ := twice (twice (trim δ)) / 2

theorem mass_pos (hd : 0 < δ) : 0 < mass δ :=
  half_pos (twice_pos (twice_pos (trim_pos hd)))

theorem Pairs.stretch (h : P.Pairs E A B C D) (he : 0 < ε) (hd : 0 < δ)
    (hn : 0 < P.labels.card) (hm : Many P.labels.card δ E)
    (hg : ∀ i ∈ E, P.Narrow A B C D (ε^2) i) :
    ∃ S ⊆ E, Many P.labels.card (mass δ) S ∧ ∃ X Y, Grid A B C D S X Y ε := by
  obtain ⟨U,hu,h₁,p,hp⟩ := hm.pivot (f := P.m) (g := P.m) hd hn
    (h.sites.pair h.a h.b h.ab) h.a.bound h.b.bound h.ab
  have g := h.mono hu
  let a (j) := |P.m j-p| / ε^2
  let c (j) := |P.m j-p|
  have ho : ∀ i ∈ U, (a (A i) < c (C i) ∧ a (A i) < c (D i)) ∧
                         (a (B i) < c (C i) ∧ a (B i) < c (D i)) := by
    intro i hi
    obtain ⟨hA,hB⟩ := hp i hi
    obtain ⟨hC,hD⟩ := hg i (hu hi) p hA hB
    dsimp only [a,c]
    rw [abs_of_nonpos (sub_nonpos.mpr hA),abs_of_pos (sub_pos.mpr hB)]
    have he' : 0 < ε^2 := by positivity
    rw [div_lt_iff₀ he',div_lt_iff₀ he',div_lt_iff₀ he',div_lt_iff₀ he']
    exact ⟨⟨by linarith only [hC,hB],by linarith only [hD,hB]⟩,
      by linarith only [hC,hA],by linarith only [hD,hA]⟩
  obtain ⟨V,hv,h₂,t,ht⟩ := h₁.between (trim_pos hd) hn g.ac g.ad g.bc g.bd g.a.bound
    g.b.bound g.c.bound g.d.bound ho
  have hpos : 0 < t := by
    obtain ⟨i,hi⟩ := h₂.nonempty (twice_pos (twice_pos (trim_pos hd))) hn
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr (sub_ne_zero.mpr (hp i (hv hi)).2.ne'))
      (by positivity)) (ht i hi).2.1
  obtain ⟨S,hs,h₃,habs⟩ := h₂.either
    (fun i => P.w p (ε*t) (C i) < P.w p (ε*t) (D i))
  have hs' := hs.trans (hv.trans hu)
  refine ⟨S,hs',h₃,P.X,P.Y' p (ε*t),(h.mono hs').grid (p := p) he hpos ?_ ?_⟩
  · intro i hi
    obtain ⟨hl,hr,hc,hf⟩ := ht i (hs hi)
    have hε : 0 < ε^2 := by positivity
    rw [mul_comm (ε^2)]
    exact ⟨(div_le_iff₀ hε).mp hl,(div_le_iff₀ hε).mp hr,hc,hf⟩
  · rcases habs with h'|h'
    · exact .inl h'
    refine .inr (fun i hi => lt_of_le_of_ne (le_of_not_gt (h' i hi)) ?_)
    intro hx
    rw [w,w,div_eq_mul_inv,div_eq_mul_inv] at hx
    exact (h.cd i (hs' hi)).ne (sub_left_inj.mp (inv_injective
      (mul_left_cancel₀ (mul_pos he hpos).ne' hx.symm)))

theorem exclude (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ N : ℕ, ∀ P : Board, N ≤ P.labels.card →
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))), P.Pairs E A B C D →
        Many P.labels.card δ E → ¬ ∀ i ∈ E, P.Narrow A B C D η i := by
  obtain ⟨ε,he,N,hN⟩ := grid_small (α := (EuclideanSpace ℝ (Fin 2))) (β := (EuclideanSpace ℝ (Fin 2))) (mass δ) (mass_pos hd)
  refine ⟨min (ε^2) 1,by positivity,min_le_right _ _,N+1,?_⟩
  intro P hn E A B C D h hm hu
  have hs : ∀ i ∈ E, P.Narrow A B C D (ε^2) i := by
    intro i hi p ha hb
    obtain ⟨h₁,h₂⟩ := hu i hi p ha hb
    exact ⟨h₁.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)),
      h₂.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))⟩
  obtain ⟨S,hS,h₁,X,Y,hg⟩ := h.stretch he hd (by omega) hm hs
  have g := h.mono hS
  exact (hN _ (by omega) A B C D S X Y hg g.a.bound g.b.bound g.c.bound g.d.bound).not_ge h₁

end Board
end FourLines.Bands
end
end SourceBandsClose

section SourceRegion

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

def gap (P : Board) (A B : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (i : (EuclideanSpace ℝ (Fin 2))) := P.m (B i) - P.m (A i)

def Region (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (η : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) :=
  η * P.gap B C i ≤ P.gap A B i ∧
  η * P.gap B C i ≤ P.gap C D i ∧
  (η * P.gap A B i ≤ P.gap B C i ∨ η * P.gap C D i ≤ P.gap B C i)

def Balanced (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (η : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) :=
  η * P.gap B C i ≤ P.gap A B i ∧
  η * P.gap B C i ≤ P.gap C D i ∧ η * P.gap A B i ≤ P.gap B C i

theorem flip_gap (P : Board) (A B : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (i : (EuclideanSpace ℝ (Fin 2))) :
    P.reflect.gap A B i = P.gap B A i := by
  simp only [gap,reflect]
  ring

theorem Marked.small_left (h : P.Marked E A B C D) (he : 0 < η) {i : (EuclideanSpace ℝ (Fin 2))}
    (hi : i ∈ E) (hh : P.gap A B i < η * P.gap B C i) :
    P.Narrow A B C D η i := by
  intro p ha hb
  have hc : P.gap B C i ≤ |P.m (C i)-p| :=
    le_trans (by unfold gap; linarith only [hb]) (le_abs_self _)
  have hd : P.gap B C i ≤ |P.m (D i)-p| :=
    le_trans (by unfold gap; linarith only [hb,h.cd i hi]) (le_abs_self _)
  exact ⟨hh.trans_le (mul_le_mul_of_nonneg_left hc he.le),
    hh.trans_le (mul_le_mul_of_nonneg_left hd he.le)⟩

theorem small_mid {i : (EuclideanSpace ℝ (Fin 2))} (he : 0 < η)
    (hu : P.gap B C i < η * P.gap A B i) (hw : P.gap B C i < η * P.gap C D i) :
    P.Narrow B C A D η i := by
  intro p ha hb
  have hc : P.gap A B i ≤ |P.m (A i)-p| :=
    le_trans (by unfold gap; linarith only [ha]) (neg_le_abs _)
  have hd : P.gap C D i ≤ |P.m (D i)-p| :=
    le_trans (by unfold gap; linarith only [hb]) (le_abs_self _)
  exact ⟨hu.trans_le (mul_le_mul_of_nonneg_left hc he.le),
    hw.trans_le (mul_le_mul_of_nonneg_left hd he.le)⟩

def spread (δ : ℝ) : ℝ := δ/2/2/2

theorem spread_pos (hd : 0 < δ) : 0 < spread δ :=
  half_pos (half_pos (half_pos hd))

theorem region (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ N : ℕ, ∀ P : Board, N ≤ P.labels.card →
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))), P.Marked E A B C D →
        Many P.labels.card δ E →
        ∃ S ⊆ E, Many P.labels.card (spread δ) S ∧ ∀ i ∈ S, P.Region A B C D η i := by
  obtain ⟨η,he,hη,N,g⟩ := exclude _ (spread_pos hd)
  refine ⟨η,he,hη,N,?_⟩
  intro P hn E A B C D h hm
  obtain ⟨R,hr,h₀,hr'⟩ := hm.either (P.Narrow A B C D η)
  have r := hr'.resolve_left (g P hn R _ _ _ _ (h.outer.mono hr)
    (h₀.weaken (by unfold spread; linarith)))
  obtain ⟨T,ht,h₁,ht'⟩ := h₀.either (P.reflect.Narrow D C B A η)
  have t := ht'.resolve_left (g P.reflect hn T _ _ _ _ (h.reflect.outer.mono (ht.trans hr))
    (h₁.weaken (by unfold spread; linarith)))
  obtain ⟨S,hs,h₂,hs'⟩ := h₁.either (P.Narrow B C A D η)
  have sub := hs.trans (ht.trans hr)
  have s := hs'.resolve_left (g P hn S _ _ _ _ (h.inner.mono sub) h₂)
  refine ⟨S,sub,h₂,?_⟩
  intro i hi
  refine ⟨le_of_not_gt (fun hl => r i (ht (hs hi)) (h.small_left he (sub hi) hl)),?_,?_⟩
  · have hu := le_of_not_gt (fun hl => t i (hs hi) (h.reflect.small_left he (sub hi) hl))
    simpa only [flip_gap] using hu
  · by_contra! hh
    exact s i hi (small_mid he hh.1 hh.2)

theorem balanced (h : ∀ i ∈ E, P.Region A B C D η i) (hm : Many n δ E) :
    ∃ S ⊆ E, Many n (δ/2) S ∧
      ((∀ i ∈ S, P.Balanced A B C D η i) ∨ ∀ i ∈ S, P.reflect.Balanced D C B A η i) := by
  obtain ⟨S,hs,h₀,h₁⟩ := hm.either (fun i => η * P.gap A B i ≤ P.gap B C i)
  refine ⟨S,hs,h₀,?_⟩
  rcases h₁ with hr|hr
  · exact .inl (fun i hi => ⟨(h i (hs hi)).1,(h i (hs hi)).2.1,hr i hi⟩)
  · refine .inr ?_
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := h i (hs hi)
    simp only [Balanced,flip_gap]
    exact ⟨h₂,h₁,h₃.resolve_left (hr i hi)⟩

end Board
end FourLines.Bands
end
end SourceRegion

section SourceScale

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

def factor (η : ℝ) := 1 + 2/η

theorem factor_one (he : 0 < η) : 1 < factor η := by
  unfold factor
  exact lt_add_of_pos_right _ (by positivity)

theorem factor_pos (he : 0 < η) : 0 < factor η :=
  zero_lt_one.trans (factor_one he)

theorem gap_add (he : 0 < η) {x y : ℝ} (hh : η*x ≤ y) (hy : 0 < y) :
    x+y < factor η * y := by
  unfold factor
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  have hl : x < 2*y/η := by
    rw [lt_div_iff₀ he]
    linarith
  linarith

def Scaled (P : Board) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (η p t : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) :=
  p-t ≤ P.m (A i) ∧ P.m (C i) ≤ p + factor η*t ∧
  η*t/(factor η)^2 ≤ P.gap A B i ∧
  η*t/(factor η)^2 ≤ P.gap B C i ∧
  η*t/(factor η)^2 ≤ P.gap C D i

theorem scaled_one {i : (EuclideanSpace ℝ (Fin 2))} (he : 0 < η) (hη : η ≤ 1)
    (hu : 0 < P.gap B C i) (h : P.Balanced A B C D η i)
    (hp : P.m (A i) ≤ p) (hq : p < P.m (B i)) (hr : P.m (B i) ≤ q)
    (ha : q-P.m (A i) ≤ t) (hb : t < factor η * (P.m (C i)-p))
    (hc : P.m (C i)-p < factor η * (q-P.m (A i))) :
    P.Scaled A B C D η p t i := by
  have hf := factor_pos he
  have h₁ : P.m (C i)-p ≤ P.gap A B i + P.gap B C i := by
    unfold gap
    linarith
  have hm := h₁.trans_lt (gap_add he h.2.2 hu)
  have hl := hb.trans (mul_lt_mul_of_pos_left hm hf)
  have hd : η*t/(factor η)^2 ≤ η * P.gap B C i := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl.le he.le]
  exact ⟨by linarith only [ha,hq,hr],by linarith only [hc,mul_le_mul_of_nonneg_left ha hf.le],
    hd.trans h.1,hd.trans (mul_le_of_le_one_left hu.le hη),hd.trans h.2.1⟩

theorem Marked.select_scale (h : P.Marked E A B C D)
    (he : 0 < η) (hη : η ≤ 1) (hd : 0 < δ) (hn : 0 < P.labels.card)
    (hm : Many P.labels.card δ E) (ho : ∀ i ∈ E, P.Balanced A B C D η i) :
    ∃ S ⊆ E, Many P.labels.card (trim (twice δ)) S ∧ ∃ p t : ℝ, 0 < t ∧
      ∀ i ∈ S, P.Scaled A B C D η p t i := by
  obtain ⟨U,hu,h₁,p,hp⟩ := hm.pivot (f := P.m) (g := P.m) hd hn
    (h.sites.pair h.a h.b h.ab) h.a.bound h.b.bound h.ab
  have u := h.mono hu
  obtain ⟨V,hv,h₂,q,hq⟩ := h₁.pivot (f := P.m) (g := P.m) (trim_pos hd) hn
    u.outer.bc u.b.bound u.c.bound u.bc
  have v := u.mono hv
  have hh (i) (hi : i ∈ V) :
      0 < q - P.m (A i) ∧ q-P.m (A i) < factor η * (P.m (C i)-p) ∧
      P.m (C i)-p < factor η * (q-P.m (A i)) := by
    obtain ⟨hA,hB⟩ := hp i (hv hi)
    obtain ⟨hB',hC⟩ := hq i hi
    have hu0 : 0 < P.gap A B i := sub_pos.mpr (v.ab i hi)
    have hw : 0 < P.gap B C i := sub_pos.mpr (v.bc i hi)
    obtain ⟨h₃,_,h₄⟩ := ho i (hu (hv hi))
    have h₅ := gap_add he h₃ hu0
    have h₆ := gap_add he h₄ hw
    have hf := (factor_pos he).le
    have h₇ := mul_le_mul_of_nonneg_left hB.le hf
    have h₈ := mul_le_mul_of_nonneg_left hB' hf
    unfold gap at h₅ h₆
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨S,hs,h₃,t,ht,h₄⟩ := h₂.comparable (a := fun j => q-P.m j)
    (c := fun j => P.m j-p) (K := factor η) (twice_pos hd) hn v.outer.ac v.a.bound v.c.bound hh
  have sub := hs.trans (hv.trans hu)
  refine ⟨S,sub,h₃,p,t,ht,?_⟩
  intro i hi
  obtain ⟨h₅,h₆,h₇⟩ := h₄ i hi
  exact scaled_one he hη (sub_pos.mpr (h.bc i (sub hi))) (ho i (sub hi))
    (hp i (hv (hs hi))).1 (hp i (hv (hs hi))).2 (hq i (hs hi)).1 h₅ h₆ h₇

end Board
end FourLines.Bands
end
end SourceScale

section SourceReverse

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

def chart (P : Board) (p : ℝ) {t : ℝ} (ht : 0 < t) : Board where
  labels := P.labels.filter fun i => t ≤ P.m i - p
  X i := p * P.X i - P.Y i
  Y i := t * P.X i
  m i := -t / (P.m i - p)
  h i := -t * P.h i / (P.m i - p)
  unique := by
    intro i hi j hj he
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    have hm : -t / (P.m i-p) = -t / (P.m j-p) := congrArg Prod.fst he
    rw [div_eq_mul_inv,div_eq_mul_inv] at hm
    have heq : P.m i = P.m j :=
      sub_left_inj.mp (inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') hm))
    have hh : -t * P.h i / (P.m i - p) = -t * P.h j / (P.m j - p) := congrArg Prod.snd he
    rw [heq,div_left_inj' (ht.trans_le h₂).ne'] at hh
    exact P.unique hi hj (Prod.ext heq (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') hh))

theorem chart_labels (P : Board) (p : ℝ) (ht : 0 < t) :
    (P.chart p ht).labels.card ≤ P.labels.card := card_filter_le _ _

theorem chart_slopes (P : Board) (p : ℝ) (ht : 0 < t) :
    ∀ i ∈ (P.chart p ht).labels, |(P.chart p ht).m i| ≤ 1 := by
  intro i hi
  have hh : t ≤ P.m i - p := (mem_filter.mp hi).2
  simp only [chart,abs_div,abs_neg,abs_of_pos (ht.trans_le hh),abs_of_pos ht]
  exact (div_le_one (ht.trans_le hh)).mpr hh

theorem Sites.chart (h : P.Sites E) (p : ℝ) (ht : 0 < t) : (P.chart p ht).Sites E := by
  intro i hi j hj he
  have hx : t * P.X i = t * P.X j := congrArg Prod.snd he
  have hy : p * P.X i - P.Y i = p * P.X j - P.Y j := congrArg Prod.fst he
  have hh := mul_left_cancel₀ ht.ne' hx
  rw [hh] at hy
  exact h hi hj (Prod.ext hh (sub_right_inj.mp hy))

theorem Lines.chart (h : P.Lines E A) (ht : 0 < t)
    (ha : ∀ i ∈ E, t ≤ P.m (A i) - p) : (P.chart p ht).Lines E A := by
  intro i hi
  refine ⟨mem_filter.mpr ⟨(h i hi).1,ha i hi⟩,?_⟩
  have hh := (ht.trans_le (ha i hi)).ne'
  simp only [Board.chart,(h i hi).2]
  field_simp
  ring

def step (η : ℝ) := η / (factor η)^2

def margin (η : ℝ) :=
  step η / ((factor η+2) * (factor η+2+step η))

theorem step_pos (he : 0 < η) : 0 < step η :=
  div_pos he (pow_pos (factor_pos he) _)

theorem margin_pos (he : 0 < η) : 0 < margin η := by
  have hf := factor_pos he
  have hs := step_pos he
  unfold margin
  positivity

theorem gain {z w : ℝ} (he : 0 < η) (ht : 0 < t)
    (hz : 0 < z) (hu : z ≤ (factor η+2)*t) (hw : z+step η*t ≤ w) :
    margin η ≤ -t/w - -t/z := by
  have hf := factor_pos he
  have hs := step_pos he
  have hl : 0 < z+step η*t := by positivity
  calc
    margin η = step η*t^2 / (((factor η+2)*t)*((factor η+2+step η)*t)) := by
      unfold margin
      field_simp
    _ ≤ step η*t^2 / (z*(z+step η*t)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul hu (by linarith only [hu]) hl.le (by positivity)
    _ = -t/(z+step η*t) - -t/z := by field_simp; ring
    _ ≤ -t/w - -t/z := by
      simp only [neg_div]
      linarith only [div_le_div_of_nonneg_left ht.le hl hw]

theorem ratio_change {a b c d : ℝ} (ht : 0 < t)
    (ha : 0 < a-p) (hb : 0 < b-p) (hc : 0 < c-p) (hd : 0 < d-p) :
    ((-t/(b-p) - -t/(a-p)) * (-t/(d-p) - -t/(c-p))) /
      ((-t/(c-p) - -t/(a-p)) * (-t/(d-p) - -t/(b-p))) =
    ((b-a)*(d-c))/((c-a)*(d-b)) := by
  have hh {x y : ℝ} (hx : 0 < x-p) (hy : 0 < y-p) :
      -t/(y-p) - -t/(x-p) = t*(y-x)/((x-p)*(y-p)) := by
    field_simp
    ring
  rw [hh ha hb,hh hc hd,hh ha hc,hh hb hd]
  rw [div_mul_div_comm,div_mul_div_comm]
  field_simp

structure Gaps (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : Prop where
  bound : ∀ i ∈ P.labels, |P.m i| ≤ 1
  ab : ∀ i ∈ E, d ≤ P.gap A B i
  bc : ∀ i ∈ E, d ≤ P.gap B C i
  cd : ∀ i ∈ E, d ≤ P.gap C D i

theorem Marked.change (h : P.Marked E A B C D) (he : 0 < η) (ht : 0 < t)
    (hu : ∀ i ∈ E, P.Scaled A B C D η p t i) :
    let Q := P.chart (p-2*t) ht
    Q.Marked E A B C D ∧ Q.Gaps E A B C D (margin η) ∧
      ∀ i ∈ E, Q.ratio A B C D i = P.ratio A B C D i := by
  have h₀ (i) (hi : i ∈ E) : t ≤ P.m (A i) - (p-2*t) := by
    linarith only [(hu i hi).1]
  have h₁ (i) (hi : i ∈ E) : t ≤ P.m (B i) - (p-2*t) := by
    linarith only [h₀ i hi,h.ab i hi]
  have h₂ (i) (hi : i ∈ E) : t ≤ P.m (C i) - (p-2*t) := by
    linarith only [h₁ i hi,h.bc i hi]
  have h₃ (i) (hi : i ∈ E) : t ≤ P.m (D i) - (p-2*t) := by
    linarith only [h₂ i hi,h.cd i hi]
  let Q := P.chart (p-2*t) ht
  have hg : Q.Gaps E A B C D (margin η) := by
    have hu₂ (i) (hi : i ∈ E) : P.m (C i) - (p-2*t) ≤ (factor η+2)*t := by
      linarith only [(hu i hi).2.1]
    have hi0 : step η*t = η*t/(factor η)^2 := by rw [step,div_mul_eq_mul_div]
    refine ⟨chart_slopes _ _ _,?_,?_,?_⟩
    · intro i hi
      apply gain he ht (ht.trans_le (h₀ i hi))
      · linarith only [hu₂ i hi,(h.ab.trans h.bc) i hi]
      · rw [hi0]
        have := (hu i hi).2.2.1
        unfold gap at this
        linarith only [this]
    · intro i hi
      apply gain he ht (ht.trans_le (h₁ i hi))
      · linarith only [hu₂ i hi,h.bc i hi]
      · rw [hi0]
        have := (hu i hi).2.2.2.1
        unfold gap at this
        linarith only [this]
    · intro i hi
      apply gain he ht (ht.trans_le (h₂ i hi)) (hu₂ i hi)
      rw [hi0]
      have := (hu i hi).2.2.2.2
      unfold gap at this
      linarith only [this]
  have hm := margin_pos he
  refine ⟨⟨h.sites.chart _ ht,h.a.chart ht h₀,h.b.chart ht h₁,h.c.chart ht h₂,h.d.chart ht h₃,
    fun i hi => sub_pos.mp (hm.trans_le (hg.ab i hi)),
    fun i hi => sub_pos.mp (hm.trans_le (hg.bc i hi)),
    fun i hi => sub_pos.mp (hm.trans_le (hg.cd i hi))⟩,hg,?_⟩
  intro i hi
  exact ratio_change ht (ht.trans_le (h₀ i hi)) (ht.trans_le (h₁ i hi))
    (ht.trans_le (h₂ i hi)) (ht.trans_le (h₃ i hi))

end Board
end FourLines.Bands
end
end SourceReverse

section SourceGapped

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

def Apart (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :=
  ∀ i ∈ E, ∀ j ∈ E, d ≤ P.m (B j) - P.m (A i)

theorem Apart.mono (h : P.Apart E A B d) (hs : S ⊆ E) : P.Apart S A B d :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem Apart.next (h : P.Apart E A B d) (hb : P.Before E B C) : P.Apart E A C d := by
  intro i hi j hj
  linarith only [h i hi j hj,hb j hj]

theorem Apart.abs (h : P.Apart E A B d) {i j} (hi : i ∈ E) (hj : j ∈ E) :
    d ≤ |P.m (B j) - P.m (A i)| := (h i hi j hj).trans (le_abs_self _)

theorem Apart.rev (h : P.Apart E A B d) {i j} (hi : i ∈ E) (hj : j ∈ E) :
    d ≤ |P.m (A i) - P.m (B j)| := by
  rw [abs_sub_comm]
  exact h.abs hi hj

theorem Sites.select (h : P.Sites E) (ha : P.Lines E A) (hb : P.Lines E B)
    (ho : P.Before E A B) (hd : 0 < δ) (hg : 0 < d) (hn : 0 < n)
    (hc : P.labels.card ≤ n) (hm : Many n δ E)
    (hh : ∀ i ∈ E, d ≤ P.gap A B i) :
    ∃ S ⊆ E, Many n (trim δ) S ∧ P.Apart S A B (d/2) := by
  have hh' (i) (hi : i ∈ E) : P.m (A i) + d/2 < P.m (B i) := by
    have := hh i hi
    unfold gap at this
    linarith only [this,hg]
  obtain ⟨S,hs,h₁,x,hx⟩ := hm.pivot (f := fun a => P.m a + d/2) (g := P.m)
    hd hn (h.pair ha hb ho) (ha.bound.trans (Nat.cast_le.mpr hc))
    (hb.bound.trans (Nat.cast_le.mpr hc)) hh'
  exact ⟨S,hs,h₁,fun i hi j hj => by linarith only [(hx i hi).1,(hx j hj).2]⟩

theorem Marked.select (h : P.Marked E A B C D) (hd : 0 < δ) (hg : 0 < d)
    (hn : 0 < n) (hc : P.labels.card ≤ n) (hm : Many n δ E)
    (hh : P.Gaps E A B C D d) :
    ∃ S ⊆ E, Many n (trim (twice δ)) S ∧
        P.Apart S A B (d/2) ∧ P.Apart S B C (d/2) ∧ P.Apart S C D (d/2) := by
  obtain ⟨U,hu,h₁,hab⟩ := h.sites.select h.a h.b h.ab hd hg hn hc hm hh.ab
  have u := h.mono hu
  obtain ⟨V,hv,h₂,hbc⟩ := u.sites.select u.b u.c u.bc (trim_pos hd) hg hn hc h₁
    (fun i hi => hh.bc i (hu hi))
  have v := u.mono hv
  obtain ⟨S,hs,h₃,hcd⟩ := v.sites.select v.c v.d v.cd (twice_pos hd) hg hn hc h₂
    (fun i hi => hh.cd i (hu (hv hi)))
  exact ⟨S,hs.trans (hv.trans hu),h₃,hab.mono (hs.trans hv),hbc.mono hs,hcd⟩

def family (P : Board) (E : Finset (EuclideanSpace ℝ (Fin 2))) (A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) : Family where
  points := P.labels
  centers := E
  mark i := ![A i,D i,B i,C i]

def Marked.arrangement (h : P.Marked E A B C D) : Arrangement (P.family E A B C D) where
  m := P.m
  h := P.h
  X i := (P.X i,P.Y i)
  lines := P.unique
  sites := h.sites
  present := by
    intro i hi j
    fin_cases j
    · exact (h.a i hi).1
    · exact (h.d i hi).1
    · exact (h.b i hi).1
    · exact (h.c i hi).1
  through := by
    intro i hi j
    fin_cases j
    · exact (h.a i hi).2
    · exact (h.d i hi).2
    · exact (h.b i hi).2
    · exact (h.c i hi).2

theorem Marked.transverse (h : P.Marked E A B C D)
    (hh : ∀ i ∈ P.labels, |P.m i| ≤ 1) (hab : P.Apart E A B d)
    (hbc : P.Apart E B C d) (hcd : P.Apart E C D d) :
    h.arrangement.Transverse 1 d := by
  refine ⟨hh,?_⟩
  have hac := hab.next h.bc
  have had := hac.next h.cd
  have hbd := hbc.next h.cd
  intro i hi j hj r s hr
  fin_cases r <;> fin_cases s
  · exact (hr rfl).elim
  · exact had.rev hi hj
  · exact hab.rev hi hj
  · exact hac.rev hi hj
  · exact had.abs hj hi
  · exact (hr rfl).elim
  · exact hbd.abs hj hi
  · exact hcd.abs hj hi
  · exact hab.abs hj hi
  · exact hbd.rev hi hj
  · exact (hr rfl).elim
  · exact hbc.rev hi hj
  · exact hac.abs hj hi
  · exact hcd.rev hi hj
  · exact hbc.abs hj hi
  · exact (hr rfl).elim

theorem cr_simp {a b c d : ℝ} (hd : a < d) :
    ((b-a)/(d-a) * (1-(c-a)/(d-a))) / ((c-a)/(d-a) * (1-(b-a)/(d-a))) =
      ((b-a)*(d-c))/((c-a)*(d-b)) := by
  have hn := (sub_pos.mpr hd).ne'
  have hu (x : ℝ) : 1 - (x-a)/(d-a) = (d-x)/(d-a) := by
    field_simp
    ring
  rw [hu,hu]
  field_simp

theorem Marked.ratio (h : P.Marked E A B C D) {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ E) :
    h.arrangement.ratio i = P.ratio A B C D i :=
  cr_simp ((h.ab.trans (h.bc.trans h.cd)) i hi)

theorem Marked.count (h : P.Marked E A B C D) :
    (E.card : ℝ) ≤ (P.labels.card : ℝ)^2 := by
  rw [sq]
  exact (h.sites.pair h.a h.b h.ab).bound.trans
    (mul_le_mul h.a.bound h.b.bound (size_nn _ _) (Nat.cast_nonneg _))

def Hit (n : ℕ) (d δ : ℝ) (T : Finset ℝ) : Prop :=
  ∀ (P : Board), P.labels.card ≤ n → ∀ E A B C D, P.Marked E A B C D →
    P.Gaps E A B C D d → Many n δ E → ∃ z ∈ E, P.ratio A B C D z ∈ T

theorem hit_gaps (d δ : ℝ) (hg : 0 < d) (hd : 0 < δ) :
    ∃ T : Finset ℝ, (∀ r ∈ T, IsAlgebraic ℚ r) ∧
      ∀ᶠ n : ℕ in Filter.atTop, Hit n d δ T := by
  let β := trim (twice δ)
  have hβ : 0 < β := trim_pos (twice_pos hd)
  obtain ⟨N,T,hT,hh⟩ := FiniteRank.finite_ratios (1+1) (min (d/2) 1) hβ
  obtain ⟨M,hm⟩ := exists_nat_gt ((N:ℝ)^2/β)
  refine ⟨T,hT,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (M+1)] with n hn
  intro P hc E A B C D h hgap hm'
  have hn0 : 0 < n := by omega
  obtain ⟨S,hs,hS,h₁,h₂,h₃⟩ := h.select hd hg hn0 hc hm' hgap
  have u := h.mono hs
  have hv := u.transverse hgap.bound h₁ h₂ h₃
  have he : N ≤ P.labels.card := by
    have hl : (N:ℝ)^2 ≤ β*(n:ℝ)^2 := by
      have hh := (div_lt_iff₀ hβ).mp hm
      have hmn : (M:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith only [hh,mul_le_mul_of_nonneg_right
        (hmn.trans (le_self_pow₀ hn' (show 2 ≠ (0:ℕ) by decide))) hβ.le]
    have hu := hl.trans (le_trans hS u.count)
    by_contra! hne
    exact hu.not_gt (pow_lt_pow_left₀ (Nat.cast_lt.mpr hne) (Nat.cast_nonneg _) (show (2 : ℕ) ≠ 0 by decide))
  have hd' : β * (P.labels.card:ℝ)^2 ≤ S.card :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hc) 2) hβ.le) hS
  have hg' := half_pos hg
  obtain ⟨z,hz,hz'⟩ := hh (P.family S A B C D) (u.arrangement.patch zero_le_one hg' hv)
    (u.arrangement.straight zero_le_one hg' hv) he hd'
  change u.arrangement.ratio z ∈ T at hz'
  exact ⟨z,hs hz,by rw [← u.ratio hz]; exact hz'⟩

end Board
end FourLines.Bands
end
end SourceGapped

section SourceSorted

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {d δ η ε p q t K : ℝ}

namespace Board
variable {P : Board}

theorem Marked.balanced_hit (h : P.Marked E A B C D)
    (he : 0 < η) (hη : η ≤ 1) (hd : 0 < δ) (hn : 0 < P.labels.card)
    (hm : Many P.labels.card δ E) (ho : ∀ i ∈ E, P.Balanced A B C D η i)
    {U : Finset ℝ} (hh : Hit P.labels.card (margin η) (trim (twice δ)) U) :
    ∃ i ∈ E, P.ratio A B C D i ∈ U := by
  obtain ⟨S,hs,hS,p,t,ht,hg⟩ := h.select_scale he hη hd hn hm ho
  obtain ⟨h₁,h₂,h₃⟩ := (h.mono hs).change he ht hg
  obtain ⟨z,hz,hz'⟩ := hh _ (P.chart_labels _ ht) S _ _ _ _ h₁ h₂ hS
  exact ⟨z,hs hz,by rwa [← h₃ z hz]⟩

theorem finite_hit (δ : ℝ) (hd : 0 < δ) :
    ∃ U : Finset ℝ, (∀ r ∈ U, IsAlgebraic ℚ r) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Board, P.labels.card = n →
        ∀ E A B C D, P.Marked E A B C D → Many n δ E →
        ∃ i ∈ E, P.ratio A B C D i ∈ U := by
  obtain ⟨η,he,hη,N,g⟩ := region δ hd
  have hf := half_pos (spread_pos hd)
  obtain ⟨U,hU,hh⟩ := hit_gaps _ _ (margin_pos he) (trim_pos (twice_pos hf))
  refine ⟨U,hU,?_⟩
  filter_upwards [hh,Filter.eventually_ge_atTop (N+1)] with n hH hn
  intro P hc E A B C D h hm
  subst n
  have hn0 : 0 < P.labels.card := by omega
  obtain ⟨R,hr,h₀,h₁⟩ := g P (by omega) _ _ _ _ _ h hm
  obtain ⟨S,hs,h₂,h₃⟩ := balanced h₁ h₀
  have sub := hs.trans hr
  rcases h₃ with ho|ho
  · obtain ⟨i,hi,hu⟩ := (h.mono sub).balanced_hit he hη hf hn0 h₂ ho hH
    exact ⟨i,sub hi,hu⟩
  · obtain ⟨i,hi,hu⟩ := (h.mono sub).reflect.balanced_hit he hη hf hn0 h₂ ho hH
    exact ⟨i,sub hi,by rwa [ratio_reflect] at hu⟩

theorem finite_cross_ratios (δ : ℝ) (hd : 0 < δ) :
    ∃ U : Finset ℝ, (∀ r ∈ U, IsAlgebraic ℚ r) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Board, P.labels.card = n →
        ∀ E A B C D, P.Marked E A B C D →
        ((E.filter fun i => P.ratio A B C D i ∉ U).card : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨U,hU,hh⟩ := finite_hit δ hd
  refine ⟨U,hU,?_⟩
  filter_upwards [hh] with n hn
  intro P hP E A B C D h
  by_contra! hmass
  obtain ⟨i,hi,hi'⟩ := hn P hP _ _ _ _ _ (h.mono (filter_subset _ _)) hmass
  exact (mem_filter.mp hi).2 hi'

end Board
end FourLines.Bands
end
end SourceSorted

section SourceDuality

open Finset EuclideanGeometry Filter Erdos102
open scoped Classical
noncomputable section
namespace FourLines.Plane
open Bands

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {a b c d z : (EuclideanSpace ℝ (Fin 2))} {t u v : ℝ}

def slope (t : ℝ) (a : (EuclideanSpace ℝ (Fin 2))) : ℝ := a 0 + t * a 1

theorem point_eq (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem slope_eq (hh : slope t a = slope t b) (hy : a 1 = b 1) : a = b :=
  point_eq (by rwa [slope,slope,hy,add_left_inj] at hh) hy

theorem generic (P : Finset (EuclideanSpace ℝ (Fin 2))) : ∃ t : ℝ, Set.InjOn (slope t) ↑P := by
  let D := (P ×ˢ P).image (fun z => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset D
  refine ⟨t,?_⟩
  intro a ha b hb h
  by_cases e : a 1 = b 1
  · exact slope_eq h e
  apply False.elim
  apply ht
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr e)).mpr
  unfold slope at h
  dsimp
  linarith only [h]

def dual (P : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℝ) : Board where
  labels := P
  X i := i 0
  Y i := i 1
  m := slope t
  h i := i 1
  unique := by
    intro i _ j _ he
    exact slope_eq (t := t) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem dual_sites (P E : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℝ) : (dual P t).Sites E := by
  intro i _ j _ he
  exact point_eq (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem collinear (h : IsLine L) : Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
  collinear_iff_finrank_le_one.mpr (by rw [← AffineSubspace.direction_eq_vectorSpan]; exact le_of_eq h)

theorem line_eq (h : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hn : a ≠ b) :
    L = line[ℝ,a,b] := by
  apply le_antisymm
  · intro p hp
    exact (collinear h).mem_affineSpan_of_mem_of_ne ha hb hp hn
  · apply affineSpan_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact ha
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hb

theorem isLine_join (hn : a ≠ b) : IsLine line[ℝ,a,b] := by
  rw [IsLine,direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hn)

theorem slope_interp (t u : ℝ) (a b : (EuclideanSpace ℝ (Fin 2))) :
    slope t (AffineMap.lineMap a b u) = (1-u)*slope t a + u*slope t b := by
  rw [AffineMap.lineMap_apply_module]
  simp [slope]
  ring

theorem snd_interp (u : ℝ) (a b : (EuclideanSpace ℝ (Fin 2))) :
    AffineMap.lineMap a b u 1 = (1-u)*a 1 + u*b 1 := by
  rw [AffineMap.lineMap_apply_module]
  simp

def passes (t : ℝ) (z a : (EuclideanSpace ℝ (Fin 2))) : Prop := z 1 = slope t a * z 0 + a 1

theorem passes_interp (ha : passes t z a) (hb : passes t z b) (u : ℝ) :
    passes t z (AffineMap.lineMap a b u) := by
  unfold passes at *
  rw [slope_interp,snd_interp]
  linear_combination (1-u)*ha + u*hb

theorem passes_unique (ha : passes t z a) (hb : passes t z b)
    (he : slope t a = slope t b) : a = b := by
  unfold passes at *
  apply slope_eq he
  rw [he] at ha
  exact add_left_cancel (ha.symm.trans hb)

theorem law {a b c : (EuclideanSpace ℝ (Fin 2))} (ha : passes t z a) (hb : passes t z b)
    (hn : slope t a ≠ slope t b) :
    c ∈ line[ℝ,a,b] ↔ passes t z c := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨u,rfl⟩
    exact passes_interp ha hb u
  intro hc
  let u := (slope t c - slope t a) / (slope t b - slope t a)
  refine ⟨u,passes_unique (passes_interp ha hb u) hc ?_⟩
  rw [slope_interp]
  have hu : u * (slope t b - slope t a) = slope t c - slope t a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hn.symm)
  linarith only [hu]

def represents (t : ℝ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (z : (EuclideanSpace ℝ (Fin 2))) :=
  ∀ c, c ∈ L ↔ passes t z c

theorem represents.inj {M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : represents t L z) (h' : represents t M z) : L = M :=
  AffineSubspace.ext (fun c => (h c).trans (h' c).symm)

theorem represents.exists (h : IsLine L) (ha : a ∈ L) (hb : b ∈ L)
    (hn : slope t a ≠ slope t b) : ∃ z, represents t L z := by
  let x := (b 1 - a 1) / (slope t a - slope t b)
  let y := slope t a * x + a 1
  let z : (EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ![x,y]
  have h₁ : passes t z a := rfl
  have h₂ : passes t z b := by
    change slope t a * x + a 1 = slope t b * x + b 1
    have hh : x * (slope t a - slope t b) = b 1 - a 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    linarith only [hh]
  rw [line_eq h ha hb (ne_of_apply_ne _ hn)]
  exact ⟨z,fun c => law h₁ h₂ hn⟩

theorem interpolate (h : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hn : slope t a ≠ slope t b) :
    AffineMap.lineMap a b ((slope t c-slope t a)/(slope t b-slope t a)) = c := by
  obtain ⟨z,hz⟩ := represents.exists h ha hb hn
  apply passes_unique (passes_interp ((hz a).mp ha) ((hz b).mp hb) _) ((hz c).mp hc)
  rw [slope_interp]
  have hh := div_mul_cancel₀ (slope t c - slope t a) (sub_ne_zero.mpr hn.symm)
  linarith only [hh]

end FourLines.Plane
end
end SourceDuality

section SourceMarks

open Finset EuclideanGeometry Filter Erdos102
open scoped Classical
noncomputable section
namespace FourLines.Plane
open Bands

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {a b c d z : (EuclideanSpace ℝ (Fin 2))} {t u v : ℝ}

def value (u v : ℝ) : ℝ := u * (1-v) / (v * (1-u))

def HasRatio (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Prop :=
  IsLine L ∧ ∃ a ∈ P, ∃ d ∈ P, a ∈ L ∧ d ∈ L ∧ a ≠ d ∧
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧ AffineMap.lineMap a d u ∈ P ∧
      AffineMap.lineMap a d v ∈ P ∧ r = value u v

theorem HasRatio.interval {r : ℝ} (h : HasRatio P L r) : 0 < r ∧ r < 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,u,v,hu,hv,hw,_,_,rfl⟩ := h
  have hp := hu.trans hv
  have h₁ := sub_pos.mpr hw
  have h₂ := sub_pos.mpr (hv.trans hw)
  unfold value
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hv])⟩

theorem value_rev (u v : ℝ) : value (1-v) (1-u) = value u v := by
  unfold value
  congr 1 <;> ring

def cross (t : ℝ) (a b c d : (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (slope t b - slope t a) * (slope t d - slope t c) /
    ((slope t c - slope t a) * (slope t d - slope t b))

theorem cross_formula (h : slope t a ≠ slope t d)
    (hu : AffineMap.lineMap a d u = b) (hv : AffineMap.lineMap a d v = c) :
    cross t a b c d = value u v := by
  subst b c
  have hn := sub_ne_zero.mpr h.symm
  have hh (x : ℝ) : slope t (AffineMap.lineMap a d x) - slope t a =
      x * (slope t d - slope t a) := by rw [slope_interp]; ring
  have hg (x : ℝ) : slope t d - slope t (AffineMap.lineMap a d x) =
      (1-x) * (slope t d - slope t a) := by rw [slope_interp]; ring
  rw [cross,hh,hh,hg,hg,value]
  field_simp

theorem cross_rev (t : ℝ) (a b c d : (EuclideanSpace ℝ (Fin 2))) : cross t d c b a = cross t a b c d := by
  unfold cross
  congr 1 <;> ring

def Row (t : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) (z : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Prop :=
  ∃ a b c d : (EuclideanSpace ℝ (Fin 2)), (a ∈ P ∧ passes t z a) ∧ (b ∈ P ∧ passes t z b) ∧
    (c ∈ P ∧ passes t z c) ∧ (d ∈ P ∧ passes t z d) ∧
    slope t a < slope t b ∧ slope t b < slope t c ∧ slope t c < slope t d ∧
    cross t a b c d = r

theorem HasRatio.row {r : ℝ} (ht : Set.InjOn (slope t) ↑P) (h : HasRatio P L r) :
    ∃ z, represents t L z ∧ Row t P z r := by
  obtain ⟨hL,a,ha,d,hd,ha',hd',hne,u,v,hu,hv,hw,hb,hc,rfl⟩ := h
  have hn := ht.ne ha hd hne
  obtain ⟨z,hz⟩ := represents.exists hL ha' hd' hn
  have hat := (hz a).mp ha'
  have hdt := (hz d).mp hd'
  have hbt := passes_interp hat hdt u
  have hct := passes_interp hat hdt v
  have ht₁ := cross_formula (u := u) (v := v) hn rfl rfl
  refine ⟨z,hz,?_⟩
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · have hs := sub_pos.mpr h₀
    refine ⟨_,_,_,_,⟨ha,hat⟩,⟨hb,hbt⟩,⟨hc,hct⟩,⟨hd,hdt⟩,?_,?_,?_,ht₁⟩
    · rw [slope_interp]
      linarith only [mul_pos hu hs]
    · rw [slope_interp,slope_interp]
      linarith only [mul_pos (sub_pos.mpr hv) hs]
    · rw [slope_interp]
      linarith only [mul_pos (sub_pos.mpr hw) hs]
  · have hs := sub_pos.mpr h₀
    refine ⟨_,_,_,_,⟨hd,hdt⟩,⟨hc,hct⟩,⟨hb,hbt⟩,⟨ha,hat⟩,?_,?_,?_,(cross_rev _ _ _ _ _).trans ht₁⟩
    · rw [slope_interp]
      linarith only [mul_pos (sub_pos.mpr hw) hs]
    · rw [slope_interp,slope_interp]
      linarith only [mul_pos (sub_pos.mpr hv) hs]
    · rw [slope_interp]
      linarith only [mul_pos hu hs]

end FourLines.Plane
end
end SourceMarks

section SourcePlane

open Finset EuclideanGeometry Filter Erdos102
open scoped Classical
noncomputable section
namespace FourLines.Plane
open Bands

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {a b c d z : (EuclideanSpace ℝ (Fin 2))} {t u v : ℝ}

variable {E : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} {p : ℝ → Prop}

theorem rows_of_lines (ht : Set.InjOn (slope t) ↑P)
    (h : ∀ L ∈ F, ∃ r, HasRatio P L r ∧ p r) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)), E.card = F.card ∧ ∀ z ∈ E, ∃ r, Row t P z r ∧ p r := by
  have hh : ∀ L ∈ F, ∃ z, represents t L z ∧ ∃ r, Row t P z r ∧ p r := by
    intro L hL
    obtain ⟨r,hr,hp⟩ := h L hL
    obtain ⟨z,hz,hz'⟩ := hr.row ht
    exact ⟨z,hz,r,hz',hp⟩
  choose! f hf using hh
  refine ⟨F.image f,card_image_of_injOn ?_,?_⟩
  · intro L hl M hm he
    have hu := (hf L hl).1
    rw [he] at hu
    exact hu.inj (hf M hm).1
  · intro z hz
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hz
    exact (hf L hl).2

theorem marks_of_rows (h : ∀ z ∈ E, ∃ r, Row t P z r ∧ p r) :
    ∃ A B C D, (dual P t).Marked E A B C D ∧
      ∀ z ∈ E, p ((dual P t).ratio A B C D z) := by
  have hh : ∀ z ∈ E, ∃ a b c d,
      (a ∈ P ∧ passes t z a) ∧ (b ∈ P ∧ passes t z b) ∧
      (c ∈ P ∧ passes t z c) ∧ (d ∈ P ∧ passes t z d) ∧
      slope t a < slope t b ∧ slope t b < slope t c ∧ slope t c < slope t d ∧
      p (cross t a b c d) := by
    intro z hz
    obtain ⟨_,⟨a,b,c,d,ha,hb,hc,hd,h₁,h₂,h₃,rfl⟩,hp⟩ := h z hz
    exact ⟨a,b,c,d,ha,hb,hc,hd,h₁,h₂,h₃,hp⟩
  choose! A B C D hg using hh
  exact ⟨A,B,C,D,⟨dual_sites _ _ _,fun i hi => (hg i hi).1,
    fun i hi => (hg i hi).2.1,fun i hi => (hg i hi).2.2.1,fun i hi => (hg i hi).2.2.2.1,
    fun i hi => (hg i hi).2.2.2.2.1,fun i hi => (hg i hi).2.2.2.2.2.1,
    fun i hi => (hg i hi).2.2.2.2.2.2.1⟩,fun i hi => (hg i hi).2.2.2.2.2.2.2⟩

theorem finite_templates (δ : ℝ) (hd : 0 < δ) :
    ∃ U : Finset ℝ, (∀ r ∈ U, IsAlgebraic ℚ r ∧ 0 < r ∧ r < 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        ∀ F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ L ∈ F, ∃ r, HasRatio P L r ∧ r ∉ U) →
          (F.card : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨V,hV,hh⟩ := Board.finite_hit δ hd
  let U := V.filter fun r => 0 < r ∧ r < 1
  refine ⟨U,fun r hr => ⟨hV r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩,?_⟩
  filter_upwards [hh] with n hn
  intro P hc F h
  have h' (L) (hl : L ∈ F) : ∃ r, HasRatio P L r ∧ r ∉ V := by
    obtain ⟨r,hr,hu⟩ := h L hl
    exact ⟨r,hr,fun h => hu (mem_filter.mpr ⟨h,hr.interval⟩)⟩
  obtain ⟨t,ht⟩ := generic P
  obtain ⟨E,he,hg⟩ := rows_of_lines (p := fun r => r ∉ V) ht h'
  obtain ⟨A,B,C,D,hm,hf⟩ := marks_of_rows hg
  rw [← he]
  by_contra! hmass
  obtain ⟨i,hi,hu⟩ := hn (dual P t) hc E A B C D hm hmass
  exact hf i hi hu

def outside (P : Finset (EuclideanSpace ℝ (Fin 2))) (U : Finset ℝ) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | ∃ r, HasRatio P L r ∧ r ∉ U}

def joins (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (P ×ˢ P).image (fun x => line[ℝ,x.1,x.2])

theorem HasRatio.mem_joins {r : ℝ} (h : HasRatio P L r) : L ∈ joins P := by
  obtain ⟨hl,a,ha,d,hd,ha',hd',hne,_⟩ := h
  exact mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,(line_eq hl ha' hd' hne).symm⟩

theorem finite_outside (P : Finset (EuclideanSpace ℝ (Fin 2))) (U : Finset ℝ) : (outside P U).Finite :=
  (joins P).finite_toSet.subset (by
    rintro L ⟨_,h,_⟩
    exact h.mem_joins)

theorem finite_cross_ratios (δ : ℝ) (hd : 0 < δ) :
    ∃ U : Finset ℝ, (∀ r ∈ U, IsAlgebraic ℚ r ∧ 0 < r ∧ r < 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        ((outside P U).ncard : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨U,hU,hh⟩ := finite_templates δ hd
  refine ⟨U,hU,?_⟩
  filter_upwards [hh] with n hn
  intro P hc
  have hf := finite_outside P U
  have hu := hn P hc hf.toFinset (fun _ hl => hf.mem_toFinset.mp hl)
  rwa [Set.ncard_eq_toFinset_card _ hf]

end FourLines.Plane
end
end SourcePlane

section SourceProject

open Finset EuclideanGeometry Filter Erdos102
open scoped Classical
noncomputable section
namespace FourLines.Plane
open Bands

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {a b c d z : (EuclideanSpace ℝ (Fin 2))} {t u v : ℝ}

def Rich (P : Finset (EuclideanSpace ℝ (Fin 2))) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | IsLine L ∧ 3 < pointsOn P L}

theorem four_points (h : L ∈ Rich P) (ht : Set.InjOn (slope t) ↑P) :
    ∃ a b c d, (a ∈ P ∧ a ∈ L) ∧ (b ∈ P ∧ b ∈ L) ∧
      (c ∈ P ∧ c ∈ L) ∧ (d ∈ P ∧ d ∈ L) ∧
      slope t a < slope t b ∧ slope t b < slope t c ∧ slope t c < slope t d := by
  let S := P.filter (· ∈ L)
  let V := S.image (slope t)
  have hc : 4 ≤ V.card := by
    rw [show V = S.image (slope t) from rfl,
      card_image_of_injOn (ht.mono (coe_subset.mpr (filter_subset _ _)))]
    exact h.2
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq hc
  let f := W.orderEmbOfFin he
  have hh (i : Fin 4) : ∃ a, (a ∈ P ∧ a ∈ L) ∧ slope t a = f i := by
    obtain ⟨a,ha,ha'⟩ := mem_image.mp (hw (orderEmbOfFin_mem W he i))
    exact ⟨a,mem_filter.mp ha,ha'⟩
  choose x hx using hh
  have hs : StrictMono (fun i => slope t (x i)) := by
    intro i j hij
    change slope t (x i) < slope t (x j)
    rw [(hx i).2,(hx j).2]
    exact f.strictMono hij
  exact ⟨x 0,x 1,x 2,x 3,(hx _).1,(hx _).1,(hx _).1,(hx _).1,
    hs (show (0:Fin 4) < 1 by decide),hs (show (1:Fin 4) < 2 by decide),
    hs (show (2:Fin 4) < 3 by decide)⟩

theorem rich_ratio (h : L ∈ Rich P) : ∃ r, HasRatio P L r := by
  obtain ⟨t,ht⟩ := generic P
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h₁,h₂,h₃⟩ := four_points h ht
  have h₀ := h₁.trans (h₂.trans h₃)
  have hp := sub_pos.mpr h₀
  let u := (slope t b - slope t a)/(slope t d - slope t a)
  let v := (slope t c - slope t a)/(slope t d - slope t a)
  refine ⟨value u v,h.1,a,ha.1,d,hd.1,ha.2,hd.2,ne_of_apply_ne _ h₀.ne,u,v,
    div_pos (sub_pos.mpr h₁) hp,div_lt_div_of_pos_right (by linarith only [h₂]) hp,
    (div_lt_one hp).mpr (by linarith only [h₃]),?_,?_,rfl⟩
  · rw [show AffineMap.lineMap a d u = b from interpolate h.1 ha.2 hd.2 hb.2 h₀.ne]
    exact hb.1
  · rw [show AffineMap.lineMap a d v = c from interpolate h.1 ha.2 hd.2 hc.2 h₀.ne]
    exact hc.1

theorem finite_rich (P : Finset (EuclideanSpace ℝ (Fin 2))) : (Rich P).Finite :=
  (joins P).finite_toSet.subset fun _ hl => (rich_ratio hl).choose_spec.mem_joins

def supports (P : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (joins P).filter fun L => HasRatio P L r

theorem mem_supports {r : ℝ} : L ∈ supports P r ↔ HasRatio P L r :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.mem_joins,h⟩⟩

theorem cover (P : Finset (EuclideanSpace ℝ (Fin 2))) (U : Finset ℝ) :
    (richLineCount P : ℝ) ≤ ((outside P U).ncard:ℝ) + ∑ r ∈ U, ((supports P r).card : ℝ) := by
  have hs : (finite_rich P).toFinset ⊆ (finite_outside P U).toFinset ∪ U.biUnion (supports P) := by
    intro L hL
    obtain ⟨r,h⟩ := rich_ratio ((finite_rich P).mem_toFinset.mp hL)
    by_cases hr : r ∈ U
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_supports.mpr h⟩)
    exact mem_union_left _ ((finite_outside P U).mem_toFinset.mpr ⟨r,h,hr⟩)
  change ((Rich P).ncard:ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card _ (finite_rich P),
    Set.ncard_eq_toFinset_card _ (finite_outside P U)]
  exact_mod_cast (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem recurring (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ U : Finset ℝ, (∀ r ∈ U, IsAlgebraic ℚ r ∧ 0 < r ∧ r < 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        δ * (n:ℝ)^2 ≤ richLineCount P → ∃ r ∈ U, η * (n:ℝ)^2 ≤ (supports P r).card := by
  obtain ⟨U,hU,hh⟩ := finite_cross_ratios _ (half_pos hd)
  let η := δ/2/((U.card:ℝ)+1)
  have he : 0 < η := by unfold η; positivity
  have heq : η * ((U.card:ℝ)+1) = δ/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨η,he,U,hU,?_⟩
  filter_upwards [hh] with n hn
  intro P hc hmass
  by_contra! h
  have hs := sum_le_card_nsmul U (fun r => ((supports P r).card : ℝ))
    (η*(n:ℝ)^2) (fun r hr => (h r hr).le)
  rw [nsmul_eq_mul] at hs
  have hl := congrArg (fun x : ℝ => x * (n:ℝ)^2) heq
  linarith only [cover P U,hs,hmass,hn P hc,hl,mul_nonneg he.le (sq_nonneg (n:ℝ))]

def SingleRatio : Prop :=
  ∀ (K : ℕ) (r : ℝ), IsAlgebraic ℚ r → 0 < r → r < 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n → maxCollinear P ≤ K →
      ((supports P r).card : ℝ) < η * (n:ℝ)^2

def Sparse : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = n → maxCollinear P ≤ K → (richLineCount P : ℝ) < δ * (n:ℝ)^2

theorem SingleRatio.sparse (h : SingleRatio) : Sparse := by
  intro K δ hd
  obtain ⟨η,he,U,hU,hh⟩ := recurring δ hd
  have hg : ∀ᶠ n : ℕ in atTop, ∀ r ∈ U, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      maxCollinear P ≤ K → ((supports P r).card : ℝ) < η*(n:ℝ)^2 := by
    refine (eventually_all_finset U).mpr ?_
    intro r hr
    obtain ⟨ha,hb,hc⟩ := hU r hr
    exact h K r ha hb hc η he
  filter_upwards [hh,hg] with n hn hg
  intro P hc hk
  by_contra! hbig
  obtain ⟨r,hr,hf⟩ := hn P hc hbig
  exact hf.not_gt (hg r hr P hc hk)

theorem Sparse.problem102 (h : Sparse) : (∀ c > (0:ℝ), ∀ M : ℕ, ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h c n) := by
  intro c hc
  apply (tendsto_h_iff c).mpr
  intro M
  filter_upwards [h M c hc] with n hn
  intro P hP hu
  apply (le_maxCollinear_iff P M).mp
  by_contra! hm
  exact hu.not_gt (hn P hP hm.le)

end FourLines.Plane
end
end SourceProject

section SourcePopular

open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}

def links (X Y Z : Finset G) := (X ×ˢ Y).filter fun z => z.1 + z.2 ∈ Z

def near (X Z : Finset G) (y : G) := X.filter fun x => x+y ∈ Z

def common (Y Z : Finset G) (x u : G) := Y.filter fun y => x+y ∈ Z ∧ u+y ∈ Z

def poor (Y Z : Finset G) (γ : ℝ) (x u : G) : Prop :=
  ((common Y Z x u).card : ℝ) < γ

def badPairs (Y Z : Finset G) (γ : ℝ) (B : Finset G) :=
  (B ×ˢ B).filter fun z => poor Y Z γ z.1 z.2

theorem poor_flip {x u : G} : poor Y Z γ x u ↔ poor Y Z γ u x := by
  have he : common Y Z x u = common Y Z u x := by simp [common,and_comm]
  rw [poor,he,poor]

theorem links_sum (X Y Z : Finset G) :
    ∑ y ∈ Y, ((near X Z y).card : ℝ) = (links X Y Z).card := by
  have he : ∑ y ∈ Y, (near X Z y).card = (links X Y Z).card := by
    unfold near links
    simp only [card_filter,sum_product]
    exact sum_comm
  exact_mod_cast he

theorem poor_sum (X Y Z : Finset G) (hγ : 0 ≤ γ) :
    ∑ y ∈ Y, ((badPairs Y Z γ (near X Z y)).card : ℝ) ≤ γ * (X.card:ℝ)^2 := by
  let W (y : G) := (X ×ˢ X).filter fun z =>
    y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2
  have hw (y) (hy : y ∈ Y) : badPairs Y Z γ (near X Z y) = W y := by
    ext z
    simp only [badPairs,near,W,mem_filter,mem_product,common,hy]
    tauto
  have hs : ∑ y ∈ Y, (W y).card = ∑ z ∈ X ×ˢ X,
      (Y.filter fun y => y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2).card := by
    unfold W
    simp only [card_filter]
    exact sum_comm
  have he : ∑ y ∈ Y, ((badPairs Y Z γ (near X Z y)).card : ℝ) =
      ∑ z ∈ X ×ˢ X, ((Y.filter fun y => y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2).card : ℝ) := by
    simp_rw [← Nat.cast_sum]
    rw [← hs]
    congr 1
    exact sum_congr rfl fun y hy => congrArg card (hw y hy)
  rw [he]
  refine le_trans (sum_le_sum (g := fun _ => γ) ?_) ?_
  · intro z _
    by_cases h : poor Y Z γ z.1 z.2
    · exact le_trans (Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2.1)))
        (le_of_lt h)
    · simpa [h] using hγ
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    exact le_of_eq (by ring)

theorem good_near {η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ) (ht : γ < ε*η)
    (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hd : 2*ε*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ B ⊆ X, ε*n ≤ B.card ∧ ((badPairs Y Z (γ*n) B).card:ℝ) ≤ η*(n:ℝ)^2 := by
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : (X.card:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  have hb (y : G) (_ : y ∈ Y) :
      η*n*((near X Z y).card:ℝ) ≤ η*ε*(n:ℝ)^2 +
        ((badPairs Y Z (γ*n) (near X Z y)).card:ℝ) := by
    have hs : near X Z y ⊆ X := filter_subset _ _
    rcases lt_or_ge ((near X Z y).card:ℝ) (ε*n) with hl | hl
    · have h' := mul_le_mul_of_nonneg_left hl.le (show 0 ≤ η*(n:ℝ) by positivity)
      nlinarith
    · have h' := mul_le_mul_of_nonneg_left
        (show ((near X Z y).card:ℝ) ≤ n by exact_mod_cast (card_le_card hs).trans hx)
        (show 0 ≤ η*(n:ℝ) by positivity)
      linarith [h (near X Z y) hs hl,show 0 ≤ η*ε*(n:ℝ)^2 by positivity]
  have hs := sum_le_sum hb
  rw [← mul_sum,links_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have ha := mul_le_mul_of_nonneg_left hd (show 0 ≤ η*(n:ℝ) by positivity)
  have hc := (poor_sum X Y Z (show 0 ≤ γ*n by positivity)).trans
    (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have he := mul_le_mul_of_nonneg_right (show (Y.card:ℝ) ≤ n by exact_mod_cast hy)
    (show 0 ≤ η*ε*(n:ℝ)^2 by positivity)
  have hf := mul_lt_mul_of_pos_right ht (show 0 < (n:ℝ)^3 by positivity)
  linarith

def partners (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x : G) :=
  B.filter (poor Y Z γ x)

def clean (Y Z : Finset G) (γ : ℝ) (B : Finset G) :=
  B.filter fun x => ((partners Y Z γ B x).card:ℝ) ≤ B.card/4

theorem clean_card (hc : ((badPairs Y Z γ B).card:ℝ) ≤ (B.card:ℝ)^2 / 16) :
    (B.card:ℝ)/2 ≤ (clean Y Z γ B).card := by
  have he : ∑ x ∈ B, (partners Y Z γ B x).card = (badPairs Y Z γ B).card := by
    simp only [partners,badPairs,card_filter,sum_product]
  have hh (x : G) (hx : x ∈ B) :
      (B.card:ℝ) / 4 ≤ (partners Y Z γ B x).card +
        (if x ∈ clean Y Z γ B then (B.card:ℝ)/4 else 0) := by
    split_ifs with h
    · linarith
    · simp [clean,hx] at h
      linarith
  have hs := sum_le_sum hh
  have ht : B.filter (· ∈ clean Y Z γ B) = clean Y Z γ B := by ext; simp [clean]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum,he,
    ← sum_filter,ht,sum_const,nsmul_eq_mul] at hs
  by_contra! h
  have hb : (0:ℝ) < B.card := by linarith
  nlinarith

def bridges (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x u : G) :=
  B \ (partners Y Z γ B x ∪ partners Y Z γ B u)

theorem bridges_card {x u : G} (hx : x ∈ clean Y Z γ B) (hu : u ∈ clean Y Z γ B) :
    (B.card:ℝ)/2 ≤ (bridges Y Z γ B x u).card := by
  let S := partners Y Z γ B x
  let T := partners Y Z γ B u
  have hs : B.card ≤ (B \ (S ∪ T)).card + (S.card + T.card) := by
    calc
      _ ≤ ((B \ (S ∪ T)) ∪ (S ∪ T)).card :=
        card_le_card (by intro a ha; simp [ha])
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have ht : (B.card:ℝ) ≤ (bridges Y Z γ B x u).card +
      (((partners Y Z γ B x).card:ℝ) + (partners Y Z γ B u).card) := by exact_mod_cast hs
  linarith [(mem_filter.mp hx).2,(mem_filter.mp hu).2]

theorem popular (hδ : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hd : δ*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ B ⊆ X, (δ/4)*n ≤ (clean Y Z (((δ/4)^3/4)*n) B).card ∧ (δ/4)*n ≤ (B.card:ℝ)/2 := by
  let r := δ/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨B,hB,hb,hc⟩ := good_near (ε := 2*r) (η := r^2/4) (γ := r^3/4)
    (by positivity) (by positivity) (by positivity) (by nlinarith [show 0 < r^3 by positivity])
    hn hx hy (by unfold r; linarith :
      2*(2*r)*(n:ℝ)^2 ≤ (links X Y Z).card)
  have he : r^2/4*(n:ℝ)^2 ≤ (B.card:ℝ)^2/16 := by
    have := pow_le_pow_left₀ (by positivity) hb 2
    linarith
  have hl : r*n ≤ (B.card:ℝ)/2 := by linarith
  exact ⟨B,hB,hl.trans (clean_card (hc.trans he)),hl⟩

end FourLines.Additive
end
end SourcePopular

section SourceDifference

open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}

def paths (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x u : G) :=
  (bridges Y Z γ B x u).sigma
    (fun z => common Y Z x z ×ˢ common Y Z u z)

theorem paths_card (hγ : 0 ≤ γ) {x u : G} (hx : x ∈ clean Y Z γ B)
    (hu : u ∈ clean Y Z γ B) :
    (B.card:ℝ)/2*γ^2 ≤ (paths Y Z γ B x u).card := by
  rw [paths,card_sigma,Nat.cast_sum]
  refine le_trans (mul_le_mul_of_nonneg_right (bridges_card hx hu) (sq_nonneg γ)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hb,hp⟩ := mem_sdiff.mp hz
  have ht : γ ≤ ((common Y Z x z).card:ℝ) := le_of_not_gt (fun h =>
    hp (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,h⟩))))
  have ht' : γ ≤ ((common Y Z u z).card:ℝ) := le_of_not_gt (fun h =>
    hp (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb,h⟩))))
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul ht ht' hγ (by positivity)

def delta (t : G × G × G × G) := t.1 - t.2.1 + t.2.2.1 - t.2.2.2

def pack (x u : G) (q : Σ _ : G, G × G) : G × G × G × G :=
  (x + q.2.1, q.1 + q.2.1, q.1 + q.2.2, u + q.2.2)

omit [DecidableEq G] in
theorem pack_inj (x u : G) : Function.Injective (pack x u) := by
  rintro ⟨z,y,v⟩ ⟨z',y',v'⟩ h
  simp only [pack,Prod.mk.injEq,add_right_inj] at h
  obtain ⟨rfl,hz,_,rfl⟩ := h
  rw [add_right_cancel hz]

theorem pack_into {x u : G} :
    (paths Y Z γ B x u).card ≤
      ((Z ×ˢ Z ×ˢ Z ×ˢ Z).filter fun t => delta t = x-u).card := by
  refine card_le_card_of_injOn (pack x u) ?_ (pack_inj x u).injOn
  rintro ⟨z,y,v⟩ h
  obtain ⟨_,hp⟩ := mem_sigma.mp h
  obtain ⟨hy,hv⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := (mem_filter.mp hy).2
  obtain ⟨hc,hd⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_product.mpr ⟨hd,hc⟩⟩⟩,
    by simp only [delta,pack]; abel⟩

theorem differences_card (hγ : 0 ≤ γ) (he : A = clean Y Z γ B) :
    ((A-A).card:ℝ) * ((B.card:ℝ)/2*γ^2) ≤ (Z.card:ℝ)^4 := by
  let T := Z ×ˢ Z ×ˢ Z ×ˢ Z
  have hs : ∑ d ∈ A-A, (T.filter fun t => delta t = d).card ≤ T.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun d => ((T.filter fun t => delta t = d).card:ℝ)) ?_) ?_
  · intro d hd
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_sub.mp hd
    rw [he] at hx hu
    exact (paths_card hγ hx hu).trans (Nat.cast_le.mpr pack_into)
  · rw [← Nat.cast_sum]
    refine le_trans (Nat.cast_le.mpr hs) ?_
    unfold T
    simp only [card_product,Nat.cast_mul]
    exact le_of_eq (by ring)

theorem difference_growth (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hz : Z.card ≤ n) (ha : r*n ≤ (A.card:ℝ)) (hb : r*n ≤ (B.card:ℝ)/2)
    (he : A = clean Y Z (s*n) B) :
    ((A-A).card:ℝ) ≤ (1/(r^2*s^2))*(A.card:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj : (Z.card:ℝ)^4 ≤ (n:ℝ)^4 := by gcongr
  have hg := differences_card (by positivity) he
  have hu : ((A-A).card:ℝ)*(r*n*(s*n)^2) ≤ (n:ℝ)^4 :=
    le_trans (by gcongr) (hg.trans hj)
  apply le_of_mul_le_mul_right _ (show 0 < r*n*(s*n)^2 by positivity)
  refine hu.trans ?_
  calc
    _ = (1/(r^2*s^2)*(r*n))*(r*n*(s*n)^2) := by field_simp
    _ ≤ _ := by gcongr

def growth (δ : ℝ) := max 1 (1/((δ/4)^2*((δ/4)^3/4)^2))

theorem small_growth (hδ : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hz : Z.card ≤ n) (hd : δ*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ A ⊆ X, (δ/4)*n ≤ (A.card:ℝ) ∧ ((A-A).card:ℝ) ≤ growth δ*A.card := by
  obtain ⟨B,hB,ha,hb⟩ := popular hδ hn hx hy hd
  refine ⟨_,(filter_subset _ _).trans hB,ha,?_⟩
  exact (difference_growth (δ/4) ((δ/4)^3/4) (by positivity) (by positivity) hn hz ha hb rfl).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FourLines.Additive
end
end SourceDifference

section SourceMultiples

open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}

theorem difference_cover (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (l : ℕ) (j : Fin l) :
    ∃ F : Finset G, F.card ≤ ⌈K^l⌉₊ ∧ ∀ x : A, ∃ t : F, j.val • x.val - t.val ∈ A-A := by
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hr := (div_le_iff₀ hn).mpr h
  have hp := NNRat.cast_mono (K := ℝ) (pluennecke_ruzsa_inequality_nsmul_sub ha A (j.val+1))
  push_cast at hp
  have he : (((j.val • A)+A).card:ℝ) ≤ K^l*A.card := by
    rw [← succ_nsmul]
    exact hp.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hr _).trans (pow_le_pow_right₀ hK j.isLt))
        hn.le)
  obtain ⟨F,_,hf,hs⟩ := ruzsa_covering_add ha he
  refine ⟨F,Nat.cast_le.mp (hf.trans (Nat.le_ceil _)),?_⟩
  intro x
  obtain ⟨t,ht,u,hu,hu'⟩ := mem_add.mp (hs (nsmul_mem_nsmul x.property))
  exact ⟨⟨t,ht⟩,by simp only [← hu',add_sub_cancel_left]; exact hu⟩

theorem pair_diff {x y t : G} (hx : x-t ∈ A-A) (hy : y-t ∈ A-A) :
    x-y ∈ (2:ℕ) • A - (2:ℕ) • A := by
  obtain ⟨a,ha,b,hb,hx⟩ := mem_sub.mp hx
  obtain ⟨c,hc,d,hd,hy⟩ := mem_sub.mp hy
  rw [two_nsmul]
  refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,ha,_,hd,rfl⟩,_,mem_add.mpr ⟨_,hc,_,hb,rfl⟩,?_⟩
  calc
    _ = (a-b) - (c-d) := by abel
    _ = x-y := by rw [hx,hy]; abel

theorem progression (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (l : ℕ) (hl : ⌈K^l⌉₊ ^ l < A.card) :
    ∃ d : G, d ≠ 0 ∧ ∀ j < l, j • d ∈ (2:ℕ) • A - (2:ℕ) • A := by
  choose F hf ht using difference_cover ha hK h l
  choose f hmem using ht
  have hc : Fintype.card ((j : Fin l) → ↥(F j)) < Fintype.card A := by
    rw [Fintype.card_pi,Fintype.card_coe]
    simp_rw [Fintype.card_coe]
    refine lt_of_le_of_lt ?_ hl
    have := prod_le_prod' (s := (univ : Finset (Fin l))) (fun j _ => hf j)
    simpa using this
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : A => fun j => f j x) hc
  refine ⟨x.val-y.val,sub_ne_zero.mpr (fun h => hne (Subtype.ext h)),?_⟩
  intro i hi
  let j : Fin l := ⟨i,hi⟩
  have hxy : f j x = f j y := congrFun he j
  have hy := hmem j y
  rw [← hxy] at hy
  rw [smul_sub]
  exact pair_diff (hmem j x) hy

end FourLines.Additive
end
end SourceMultiples

section SourceRestriction

open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}

def Thin (A : Finset G) (k : ℕ) :=
  ∀ x d : G, d ≠ 0 → ∀ S : Finset ℕ, (∀ j ∈ S, x - j • d ∈ A) → S.card ≤ k

omit [DecidableEq G] in
theorem Thin.mono (h : Thin X k) (ha : A ⊆ X) : Thin A k :=
  fun x d hd S hs => h x d hd S (fun j hj => ha (hs j hj))

theorem fibre_card (ha : Thin A k) (l : ℕ) {d : G} (hd : d ≠ 0) (x : G) :
    ((A ×ˢ range l).filter (fun t => t.1 + t.2 • d = x)).card ≤ k := by
  let T := (A ×ˢ range l).filter (fun t => t.1 + t.2 • d = x)
  have he : Set.InjOn Prod.snd (T : Set (G × ℕ)) := by
    rintro ⟨a,j⟩ h ⟨b,i⟩ h' (hij : j = i)
    subst i
    have hu : a + j • d = x := (mem_filter.mp h).2
    have hv : b + j • d = x := (mem_filter.mp h').2
    exact Prod.ext (add_right_cancel (hu.trans hv.symm)) rfl
  change T.card ≤ k
  rw [← card_image_of_injOn he]
  refine ha x d hd _ ?_
  intro j hj
  obtain ⟨⟨a,i⟩,ht,rfl⟩ := mem_image.mp hj
  have hx : a + i • d = x := (mem_filter.mp ht).2
  rw [← hx,add_sub_cancel_right]
  exact (mem_product.mp (mem_filter.mp ht).1).1

theorem add_progression (ha : Thin A k) {d : G} (hd : d ≠ 0) {l : ℕ}
    (hp : ∀ j < l, j • d ∈ (2:ℕ) • A - (2:ℕ) • A) :
    A.card * l ≤ k * ((3:ℕ) • A - (2:ℕ) • A).card := by
  have ht (t : G × ℕ) (ht : t ∈ A ×ˢ range l) :
      t.1 + t.2 • d ∈ (3:ℕ) • A - (2:ℕ) • A := by
    obtain ⟨ha,hj⟩ := mem_product.mp ht
    obtain ⟨u,hu,v,hv,he⟩ := mem_sub.mp (hp _ (mem_range.mp hj))
    rw [show (3:ℕ) • A = (2:ℕ) • A + A from succ_nsmul A 2]
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hu,_,ha,rfl⟩,_,hv,by rw [← he]; abel⟩
  have hh := card_le_mul_card_image_of_maps_to ht k (fun x _ => fibre_card ha l hd x)
  simpa only [card_product,card_range] using hh

theorem bounded (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (ht : Thin A k) {l : ℕ} (hl : (k:ℝ)*K^5 < l) :
    A.card ≤ ⌈K^l⌉₊ ^ l := by
  by_contra! hsize
  obtain ⟨d,hd,hp⟩ := progression ha hK h l hsize
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hh : (A.card:ℝ)*l ≤ (k:ℝ)*((3:ℕ) • A - (2:ℕ) • A).card :=
    by exact_mod_cast add_progression ht hd hp
  have hg := NNRat.cast_mono (K := ℝ)
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A 3 2)
  push_cast at hg
  have hu : (((3:ℕ) • A - (2:ℕ) • A).card:ℝ) ≤ K^5 * A.card :=
    hg.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn).mpr h) 5) hn.le)
  linarith [hh.trans (mul_le_mul_of_nonneg_left hu (by positivity)),
    mul_lt_mul_of_pos_left hl hn]

theorem restriction (k : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y Z : Finset G),
      X.card ≤ n → Y.card ≤ n → Z.card ≤ n → Thin X k →
      ((links X Y Z).card:ℝ) < δ*(n:ℝ)^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((k:ℝ)*(growth δ)^5)
  let b := ⌈(growth δ)^l⌉₊ ^ l
  obtain ⟨N,hN⟩ := exists_nat_gt ((b:ℝ)/(δ/4))
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  intro n hn G _ _ X Y Z hx hy hz ht
  by_contra! h
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hlo,hhi⟩ := small_growth hδ hn' hx hy hz h
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have ha : A.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0 < δ/4*n by positivity).trans_le hlo))
  have hs : A.card ≤ b := bounded ha (le_max_left _ _) hhi (ht.mono hA) hl
  have hn0 : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hc := (div_lt_iff₀ (by positivity)).mp (hN.trans_le hn0)
  linarith [show (A.card:ℝ) ≤ b by exact_mod_cast hs]

end FourLines.Additive
end
end SourceRestriction

section SourcePencils

open Finset Filter EuclideanGeometry Erdos102
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

abbrev V := ℝ × (EuclideanSpace ℝ (Fin 2))

def point (x : V) : (EuclideanSpace ℝ (Fin 2)) := x.1⁻¹ • x.2

def represent (w : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) : V := (w,w • p)

variable {a b c d : V} {s t : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))} {X : Finset V} {k : ℕ}

theorem point_rep (hs : s ≠ 0) (p : (EuclideanSpace ℝ (Fin 2))) : point (represent s p) = p := by
  simp [point,represent,smul_smul,hs]

theorem point_mem (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (he : c = s • a + t • b) : point c ∈ line[ℝ,point a,point b] := by
  have he₁ : c.1 = s*a.1 + t*b.1 := by rw [he]; rfl
  have he₂ : c.2 = s • a.2 + t • b.2 := by rw [he]; rfl
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t*b.1/c.1,?_⟩
  have h₁ : (1-t*b.1/c.1)*a.1⁻¹ = c.1⁻¹*s := by field_simp; linarith
  have h₂ : (t*b.1/c.1)*b.1⁻¹ = c.1⁻¹*t := by field_simp
  rw [AffineMap.lineMap_apply_module,point,point,point,he₂,smul_add]
  simp only [smul_smul,h₁,h₂]

theorem same_progression (x d : V) {i j : ℕ} (hne : i ≠ j) (l : ℕ) :
    ∃ s t : ℝ, x-l • d = s • (x-i • d) + t • (x-j • d) := by
  let t := ((l:ℝ)-i)/((j:ℝ)-i)
  have he : t*((j:ℝ)-i) = (l:ℝ)-i :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
  refine ⟨1-t,t,?_⟩
  have ht : (l:ℝ) = (1-t)*i + t*j := by linarith
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  rw [ht]
  module

structure Represents (P : Finset (EuclideanSpace ℝ (Fin 2))) (X : Finset V) : Prop where
  regular : ∀ x ∈ X, x.1 ≠ 0
  hit : ∀ x ∈ X, point x ∈ P
  inj : Set.InjOn point ↑X

theorem Represents.thin (h : Represents P X) (hk : maxCollinear P ≤ k) :
    Thin X (k+1) := by
  intro x d hd S hs
  rcases le_or_gt S.card 1 with hm | hm
  · omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hm
  let f (l : ℕ) : V := x-l • d
  let g (l : ℕ) := point (f l)
  have hinj : Set.InjOn g ↑S := by
    intro i hi j hj he
    have hu := sub_right_inj.mp (h.inj (hs i hi) (hs j hj) he)
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_left_inj hd] at hu
    exact_mod_cast hu
  let L := line[ℝ,g i,g j]
  have hl : IsLine L :=
    Plane.isLine_join (fun he => hij (hinj hi hj he))
  have hm : S.card ≤ pointsOn P L := by
    unfold pointsOn
    refine card_le_card_of_injOn g ?_ hinj
    intro l hl
    obtain ⟨s,t,he⟩ := same_progression x d hij l
    exact mem_filter.mpr ⟨h.hit _ (hs _ hl),point_mem (h.regular _ (hs _ hi))
      (h.regular _ (hs _ hj)) (h.regular _ (hs _ hl)) he⟩
  exact ((le_maxCollinear_iff _ _).mpr ⟨L,hl,hm⟩).trans (hk.trans (Nat.le_succ _))

def reps (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) :=
  (P.filter (fun p => w p ≠ 0)).image (fun p => represent (w p) p)

theorem represents (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) : Represents P (reps P w) := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [point_rep (mem_filter.mp hp).2]
    exact (mem_filter.mp hp).1
  · intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [point_rep (mem_filter.mp hp).2,point_rep (mem_filter.mp hq).2] at he
    rw [he]

theorem reps_card (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) : (reps P w).card ≤ P.card :=
  card_image_le.trans (card_filter_le _ _)

theorem reps_mem {p : (EuclideanSpace ℝ (Fin 2))} {w : (EuclideanSpace ℝ (Fin 2)) → ℝ} (hp : p ∈ P) (hw : w p ≠ 0) :
    represent (w p) p ∈ reps P w :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hw⟩,rfl⟩

theorem rep_smul (t : ℝ) (s : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) :
    t • represent s p = represent (t*s) p := by
  simp [represent,Prod.smul_mk,smul_smul]

end FourLines.Homogeneous
end
end SourcePencils

section SourceWeights

open Finset Filter EuclideanGeometry Erdos102
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

variable {ι : Type*} {x y z : ι → V} {E : Finset ι} {t u : ℝ} {k n : ℕ} {δ : ℝ}

def compatible (x y z : ι → V) (e : ι) (q : ℝ × ℝ) :=
  q.1 ≠ 0 ∧ x e + q.1 • y e = q.2 • z e

theorem count_subset {D : Finset ι} {q : ℝ × ℝ} (hd : D ⊆ E)
    (hi : Set.InjOn (fun e => (x e,y e)) ↑E)
    (he : ∀ e ∈ D, compatible x y z e q) :
    D.card ≤ (links (E.image x) ((E.image y).image (q.1 • ·))
      ((E.image z).image (q.2 • ·))).card := by
  refine card_le_card_of_injOn (fun e => (x e,q.1 • y e)) ?_ ?_
  · intro e hu
    have hh := hd hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem x hh,
      mem_image_of_mem _ (mem_image_of_mem y hh)⟩,
      (he e hu).2.symm ▸ (mem_image_of_mem _ (mem_image_of_mem z hh))⟩
  · intro e hu e' hu' heq
    have hh : q.1 • y e = q.1 • y e' := congrArg Prod.snd heq
    have hx : x e = x e' := congrArg Prod.fst heq
    exact hi (hd hu) (hd hu') (Prod.ext hx
      (smul_right_injective V (he _ hu).1 hh))

theorem finite_coefficients (k : ℕ) (hδ : 0 < δ) (F : Finset (ℝ × ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (E : Finset ι) (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (x y z : ι → V), (E.image x).card ≤ n → (E.image y).card ≤ n →
      (E.image z).card ≤ n → Represents P (E.image x) → maxCollinear P ≤ k →
      Set.InjOn (fun e => (x e,y e)) ↑E → (∀ e ∈ E, ∃ q ∈ F, compatible x y z e q) →
      (E.card:ℝ) < δ*(n:ℝ)^2 := by
  let η := δ / (F.card+1:ℝ)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [restriction (k+1) hη,eventually_gt_atTop 0] with n hn hn'
  intro ι E P x y z hx hy hz hp hk hi hh
  let D (q : ℝ × ℝ) := E.filter (fun e => compatible x y z e q)
  have hD (q : ℝ × ℝ) (_ : q ∈ F) : ((D q).card:ℝ) ≤ η*(n:ℝ)^2 := by
    have h' := count_subset (D := D q) (q := q) (z := z) (filter_subset _ _) hi
      (fun e he => (mem_filter.mp he).2)
    exact (Nat.cast_le.mpr h').trans ((hn (E.image x) _ _ hx
      (card_image_le.trans hy) (card_image_le.trans hz) (hp.thin hk)).le)
  have he : E ⊆ F.biUnion D := by
    intro e he
    obtain ⟨q,hq,hu⟩ := hh _ he
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨he,hu⟩⟩
  have hc : (E.card:ℝ) ≤ ∑ q ∈ F, ((D q).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)
  have hb := hc.trans (sum_le_sum hD)
  rw [sum_const,nsmul_eq_mul] at hb
  have hh' : η * (F.card+1:ℝ) = δ := div_mul_cancel₀ _ (by positivity)
  have hl := congrArg (fun r : ℝ => r*(n:ℝ)^2) hh'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  linarith [show 0 < η*(n:ℝ)^2 by positivity]

end FourLines.Homogeneous
end
end SourceWeights

section SourceReal

open Finset Filter EuclideanGeometry Erdos102
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

def RepresentsLabels (L : Finset (EuclideanSpace ℝ (Fin 2))) (m h : (EuclideanSpace ℝ (Fin 2)) → ℝ) :=
  ∃ x y z : V, ∀ i ∈ L, ∃ t : ℝ, t ≠ 0 ∧ represent t i = x + m i • y + h i • z

variable {F : Family} {k : ℕ} {a L δ : ℝ}

structure FiniteRank.GraphPatch.Real (P : GraphPatch F L a) (k : ℕ) : Prop where
  straight : P.Straight
  cap : maxCollinear F.points ≤ k
  projects : RepresentsLabels P.labels (fun i => P.slope i 0) (fun i => P.graph i 0)

def FiniteRank.Patches.Real (S : Patches L a δ) (k : ℕ) :=
  ∀ n : ℕ, (S.patch n).Real k

theorem collinear_le {P R : Finset (EuclideanSpace ℝ (Fin 2))} (h : R ⊆ P) :
    maxCollinear R ≤ maxCollinear P := by
  obtain ⟨L,hl,hh⟩ := (le_maxCollinear_iff R _).mp (le_refl _)
  exact (le_maxCollinear_iff P _).mpr ⟨L,hl,hh.trans (card_le_card (filter_subset_filter _ h))⟩

namespace Bands.Board
variable {P : Board} {p t : ℝ}

structure Real (P : Board) (k : ℕ) : Prop where
  cap : maxCollinear P.labels ≤ k
  projects : RepresentsLabels P.labels P.m P.h

theorem Real.reflect (h : P.Real k) : P.reflect.Real k := by
  obtain ⟨x,y,z,hh⟩ := h.projects
  refine ⟨h.cap,x,-y,z,?_⟩
  intro i hi
  obtain ⟨w,hw,he⟩ := hh _ hi
  refine ⟨w,hw,?_⟩
  simp only [Board.reflect,neg_smul,smul_neg,neg_neg,he]

theorem Real.chart (h : P.Real k) (p : ℝ) (ht : 0 < t) : (P.chart p ht).Real k := by
  obtain ⟨x,y,z,hh⟩ := h.projects
  refine ⟨(collinear_le (filter_subset _ _)).trans h.cap,(-t) • y,x+p • y,z,?_⟩
  intro i hi
  obtain ⟨hi',h₀⟩ := mem_filter.mp hi
  obtain ⟨w,hw,he⟩ := hh _ hi'
  let u := -t / (P.m i - p)
  have hn := (ht.trans_le h₀).ne'
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht.ne') hn
  refine ⟨u*w,mul_ne_zero hu hw,?_⟩
  rw [← rep_smul,he]
  have hm : u * P.m i = -t + u*p := by unfold u; field_simp; ring
  have hh' : (P.chart p ht).h i = u * P.h i := (div_mul_eq_mul_div _ _ _).symm
  change _ = _ + u • _ + _ • _
  rw [hh',smul_add,smul_add,smul_smul,smul_smul,hm]
  module

theorem Real.patch {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E : Finset (EuclideanSpace ℝ (Fin 2))} (h : P.Real k)
    (u : P.Marked E A B C D) (hL : 0 ≤ L) (ha : 0 < a) (ht : u.arrangement.Transverse L a) :
    (u.arrangement.patch hL ha ht).Real k := by
  obtain ⟨x,y,z,hh⟩ := h.projects
  refine ⟨u.arrangement.straight hL ha ht,h.cap,x,y,u.arrangement.radius • z,?_⟩
  intro i hi
  obtain ⟨w,hw,he⟩ := hh _ hi
  refine ⟨w,hw,?_⟩
  change _ = x + P.m i • y + (P.m i * 0 + P.h i/u.arrangement.radius) •
    u.arrangement.radius • z
  rw [mul_zero,zero_add,smul_smul,div_mul_cancel₀ _ u.arrangement.radius_pos.ne',he]

end Bands.Board

theorem Plane.dual_real {P : Finset (EuclideanSpace ℝ (Fin 2))} (hk : maxCollinear P ≤ k) (t : ℝ) :
    (Plane.dual P t).Real k := by
  refine ⟨hk,(1,0),(0,EuclideanSpace.single 0 1),
    (0,EuclideanSpace.single 1 1 - t • EuclideanSpace.single 0 1),?_⟩
  intro i _
  refine ⟨1,one_ne_zero,Prod.ext ?_ ?_⟩
  · simp [represent]
  apply Plane.point_eq
  · simp [represent,Plane.dual,Plane.slope]
    ring
  · simp [represent,Plane.dual,Plane.slope]

end FourLines
end
end SourceReal

section SourceChart

open Finset Filter EuclideanGeometry Erdos102
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

def Exclude (k : ℕ) (r : ℝ) : Prop :=
  ∀ {L a δ : ℝ} (S : Patches L a δ), S.Real k →
    (∀ n, ∀ e ∈ (S.fam n).centers, (S.patch n).ratio e = r) → False

variable {k n : ℕ} {r L a δ : ℝ}

theorem Exclude.bounded (h : Exclude k r) (L a : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ F : Family, ∀ P : GraphPatch F L a, P.Real k →
      (∀ e ∈ F.centers, P.ratio e = r) → N ≤ F.points.card →
      δ * (F.points.card:ℝ)^2 ≤ F.centers.card → False := by
  by_contra! hh
  obtain ⟨S,hs⟩ := patches_of_arbitrary_with
    (L := L) (a := a)
    (fun {F} P => P.Real k ∧ ∀ e ∈ F.centers, P.ratio e = r) hd (by
      intro N
      obtain ⟨F,P,hp,hq,hn,he⟩ := hh N
      exact ⟨F,P,⟨hp,hq⟩,hn,he.1⟩)
  exact h S (fun n => (hs n).1) (fun n => (hs n).2)

namespace Bands.Board
variable {A B C D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {E R S T : Finset (EuclideanSpace ℝ (Fin 2))} {d η ε : ℝ}
variable {P : Board}

def TooDense (n : ℕ) (d δ : ℝ) (k : ℕ) (r : ℝ) : Prop :=
  ∀ (P : Board), P.Real k → P.labels.card ≤ n → ∀ E A B C D, P.Marked E A B C D →
    P.Gaps E A B C D d → Many n δ E → (∀ e ∈ E, P.ratio A B C D e = r) → False

theorem gaps_excluded (h0 : Exclude k r) (d δ : ℝ) (hg : 0 < d) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, TooDense n d δ k r := by
  let β := trim (twice δ)
  have hβ : 0 < β := trim_pos (twice_pos hd)
  obtain ⟨N,hh⟩ := h0.bounded (1+1) (min (d/2) 1) hβ
  obtain ⟨M,hm⟩ := exists_nat_gt ((N:ℝ)^2/β)
  filter_upwards [Filter.eventually_ge_atTop (M+1)] with n hn
  intro P hp hc E A B C D h hgap hm' hq
  have hn0 : 0 < n := by omega
  obtain ⟨S,hs,hS,h₁,h₂,h₃⟩ := h.select hd hg hn0 hc hm' hgap
  have u := h.mono hs
  have hv := u.transverse hgap.bound h₁ h₂ h₃
  have he : N ≤ P.labels.card := by
    have hl : (N:ℝ)^2 ≤ β*(n:ℝ)^2 := by
      have hh := (div_lt_iff₀ hβ).mp hm
      have hmn : (M:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith only [hh,mul_le_mul_of_nonneg_right
        (hmn.trans (le_self_pow₀ hn' (show 2 ≠ (0:ℕ) by decide))) hβ.le]
    have hu := hl.trans (le_trans hS u.count)
    by_contra! hne
    exact hu.not_gt (pow_lt_pow_left₀ (Nat.cast_lt.mpr hne) (Nat.cast_nonneg _) (show (2 : ℕ) ≠ 0 by decide))
  have hd' : β * (P.labels.card:ℝ)^2 ≤ S.card :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hc) 2) hβ.le) hS
  have hg' := half_pos hg
  exact hh (P.family S A B C D) (u.arrangement.patch zero_le_one hg' hv)
    (hp.patch u zero_le_one hg' hv) (fun z hz => (u.ratio hz).trans (hq _ (hs hz))) he hd'

theorem Marked.balanced_excluded (h : P.Marked E A B C D) (hp : P.Real k)
    (he : 0 < η) (hη : η ≤ 1) (hd : 0 < δ) (hn : 0 < P.labels.card)
    (hm : Many P.labels.card δ E) (ho : ∀ i ∈ E, P.Balanced A B C D η i)
    (hq : ∀ i ∈ E, P.ratio A B C D i = r)
    (hh : TooDense P.labels.card (margin η) (trim (twice δ)) k r) : False := by
  obtain ⟨S,hs,hS,p,t,ht,hg⟩ := h.select_scale he hη hd hn hm ho
  obtain ⟨h₁,h₂,h₃⟩ := (h.mono hs).change he ht hg
  exact hh _ (hp.chart _ ht) (P.chart_labels _ ht) S _ _ _ _ h₁ h₂ hS
    (fun z hz => (h₃ z hz).trans (hq _ (hs hz)))

theorem excluded (h0 : Exclude k r) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Board, P.Real k → P.labels.card = n →
      ∀ E A B C D, P.Marked E A B C D → Many n δ E →
        (∀ i ∈ E, P.ratio A B C D i = r) → False := by
  obtain ⟨η,he,hη,N,g⟩ := region δ hd
  have hf := half_pos (spread_pos hd)
  have hh := gaps_excluded h0 _ _ (margin_pos he) (trim_pos (twice_pos hf))
  filter_upwards [hh,Filter.eventually_ge_atTop (N+1)] with n hH hn
  intro P hp hc E A B C D h hm hq
  subst n
  have hn0 : 0 < P.labels.card := by omega
  obtain ⟨R,hr,h₀,h₁⟩ := g P (by omega) _ _ _ _ _ h hm
  obtain ⟨S,hs,h₂,h₃⟩ := balanced h₁ h₀
  have sub := hs.trans hr
  rcases h₃ with ho|ho
  · exact (h.mono sub).balanced_excluded hp he hη hf hn0 h₂ ho
      (fun z hz => hq _ (sub hz)) hH
  · exact (h.mono sub).reflect.balanced_excluded hp.reflect he hη hf hn0 h₂ ho
      (fun z hz => (ratio_reflect _ _ _ _ _ _).trans (hq _ (sub hz))) hH

end Bands.Board

theorem from_charts (h : ∀ (k : ℕ) (r : ℝ), IsAlgebraic ℚ r → 0 < r → r < 1 → Exclude k r) :
    Plane.SingleRatio := by
  intro k r ha hb hc δ hd
  filter_upwards [Bands.Board.excluded (h k r ha hb hc) δ hd] with n hn
  intro P hp hk
  by_contra! hm
  obtain ⟨t,ht⟩ := Plane.generic P
  obtain ⟨E,he,hg⟩ := Plane.rows_of_lines (p := fun s => s = r)
    (F := Plane.supports P r) ht (fun L hL => ⟨r,Plane.mem_supports.mp hL,rfl⟩)
  obtain ⟨A,B,C,D,hM,hq⟩ := Plane.marks_of_rows hg
  exact hn (Plane.dual P t) (Plane.dual_real hk t) hp E A B C D hM (by unfold Bands.Many; rwa [he]) hq

end FourLines
end
end SourceChart

section SourceEmbedding

open Finset Filter EuclideanGeometry Erdos102
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

namespace FiniteRank
open Arrays

variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}

structure Model (A : Site → Fin 4 → Label) (m : Label → ℝ) (k : ℕ) (R : Label → V) : Prop where
  regular : ∀ i, (R i).1 ≠ 0
  faithful : Function.Injective (point ∘ R)
  bound : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), maxCollinear P ≤ k ∧ ∀ i, point (R i) ∈ P
  pairs : ∀ i j : Fin 4, i ≠ j → Function.Injective fun e => (A e i,A e j)
  linear : ∀ e r, R (A e r) =
    (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1)

theorem GraphPatch.unique_pair {P : GraphPatch F L a} (hp : P.Straight)
    {e f : (EuclideanSpace ℝ (Fin 2))} (he : e ∈ F.centers) (hf : f ∈ F.centers)
    {i j : Fin 4} (hi : i ≠ j) (hu : port F i e = port F i f) (hv : port F j e = port F j f) :
    e = f := by
  have hh (z) (hz : z ∈ F.centers) (i : Fin 4) :
      (P.loc z).2 = P.slope (port F i z) 0 * (P.loc z).1 + P.graph (port F i z) 0 := by
    obtain ⟨hl,ht⟩ := P.through z hz i
    exact ht.symm.trans (hp _ hl _ (P.horiz _ hz)).2
  have h₁ := hh e he i
  have h₂ := hh e he j
  rw [hu] at h₁
  rw [hv] at h₂
  have ht := P.pos.trans_le (P.transverse f hf f hf i j hi)
  rw [(hp _ (P.through f hf i).1 _ (P.horiz _ hf)).1,
      (hp _ (P.through f hf j).1 _ (P.horiz _ hf)).1] at ht
  have hx : (P.loc e).1 = (P.loc f).1 := by
    apply mul_left_cancel₀ (abs_pos.mp ht)
    linear_combination -h₁ + h₂ + hh f hf i - hh f hf j
  exact P.inj he hf (Prod.ext hx (by rw [h₁,hx,hh f hf i]))

theorem Blowup.unique_pair (B : Blowup S A X m) (hs : ∀ n, (S.patch n).Straight)
    {i j : Fin 4} (hi : i ≠ j) : Function.Injective fun e => (A e i,A e j) := by
  intro e f heq
  by_contra hn
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    ((B.sepSite e f hn).and ((B.site e).and ((B.site f).and ((B.through e i).and
      ((B.through e j).and ((B.through f i).and (B.through f j))))))).exists
  apply h₀
  exact GraphPatch.unique_pair (hs n) h₁ h₂ hi
    (by rw [h₃,h₅,show A e i = A f i from congrArg Prod.fst heq])
    (by rw [h₄,h₆,show A e j = A f j from congrArg Prod.snd heq])

theorem combo (ht : ∀ e, Function.Injective (m ∘ A e)) (x y z : V)
    {u v w : Label → ℝ} (hu : u ∈ redrawings A m) (hv : v ∈ redrawings A m)
    (hw : w ∈ redrawings A m)
    (hr : ∀ i, R i = u i • x + v i • y + w i • z) (e : Site) (r : Fin 4) :
    R (A e r) = (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1) := by
  rw [hr,hr,hr,weight_eq ht hu,weight_eq ht hv,weight_eq ht hw]
  module

theorem Blowup.frame_coefs (B : Blowup S A X m) (n : ℕ)
    (hb : Liftable A m (B.newM n) (B.newH n)) (x y z : V)
    (f : Label → V)
    (hf : ∀ l, f l = x + (S.patch n).slope (B.i l n) 0 • y +
      (S.patch n).graph (B.i l n) 0 • z) :
    ∃ b ∈ redrawings A m, (∀ l, b l ≠ 0) ∧
      B.newM n*b ∈ redrawings A m ∧ B.newH n*b ∈ redrawings A m ∧ ∀ l, b l • f l =
      b l • (x + (B.origin n).2 • z) +
      (B.newM n*b) l • (y - (B.origin n).1 • z) +
      (B.newH n*b) l • (B.scale n • z) := by
  obtain ⟨u,hu,hn,hm,hh⟩ := hb
  refine ⟨u,hu,hn,hm,hh,?_⟩
  intro l
  have he : (S.patch n).graph (B.i l n) 0 =
      B.newH n l * B.scale n - B.newM n l * (B.origin n).1 + (B.origin n).2 := by
    rw [newH,div_mul_cancel₀ _ (B.positive _).ne',newM]
    ring
  rw [hf,he,Pi.mul_apply,Pi.mul_apply,show (S.patch n).slope (B.i l n) 0 = B.newM n l from rfl]
  module

theorem Blowup.model [Fintype Site] [Fintype Label] (B : Blowup S A X m)
    (hr : S.Real k) (hu : ∀ i, ∃ e r, A e r = i) (hi : Incident A X m h)
    (hg : GeneratedOne A X m h) (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∃ R : Label → V, Model A m k R := by
  have hs : ∀ n, (S.patch n).Straight := fun n => (hr n).straight
  have hl := exact_projection hi hg B.newX B.newM B.newH B.loc
    (B.newM_limit hs hu) (B.newH_limit hs hu hi) (B.realized hs)
  have he : ∀ᶠ n in U, Function.Injective (fun i => B.i i n) := by
    have hh (i j) : ∀ᶠ n in U, B.i i n = B.i j n → i = j := by
      by_cases h : i = j
      · exact .of_forall fun _ _ => h
      · exact (B.sepLabel i j h).mono fun _ hn he => (hn he).elim
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with n hn
    exact fun i j => hn i j
  obtain ⟨n,hL,hj,hl⟩ := (hl.and (he.and (eventually_all.mpr B.label))).exists
  obtain ⟨x,y,z,hh⟩ := (hr n).projects
  choose t hn he using (fun i => hh _ (hl i))
  let f (i : Label) := represent (t i) (B.i i n)
  obtain ⟨b,hb,hb',hm,hh',hb''⟩ := B.frame_coefs n hL x y z f he
  let R (i : Label) := b i • f i
  have hp (i : Label) : point (R i) = B.i i n := by
    unfold R f
    rw [rep_smul,
      point_rep (mul_ne_zero (hb' _) (hn _))]
  refine ⟨R,fun i => mul_ne_zero (hb' _) (hn _),?_,⟨(S.fam n).points,(hr n).cap,?_⟩,
    fun _ _ he => B.unique_pair hs he,combo ht _ _ _ hb hm hh' hb''⟩
  · intro i j h
    apply hj
    exact (hp i).symm.trans (h.trans (hp j))
  · intro i
    rw [hp]
    exact (S.patch n).subset (hl i)

end FiniteRank
end FourLines
end
end SourceEmbedding
