import Mathlib
open Finset
namespace GridBound

open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
abbrev G (I J : Type) := I × J
def R (x y : G I J) := x.1 < y.1 ∧ x.2 < y.2
def sep (X Y : Finset (G I J)) := ∀ x ∈ X, ∀ y ∈ Y, ¬ R x y
variable {a b c d : G I J → ℚ}
def T {α : Type} [Fintype α] (f : α → ℚ) := ∑ x, f x
structure Q (a b c d : G I J → ℚ) : Prop where
  ha : ∀ x, 0 ≤ a x
  hb : ∀ x, 0 ≤ b x
  hc : ∀ x, 0 ≤ c x
  hd : ∀ x, 0 ≤ d x
  mul : ∀ x y, R x y → a x * b y ≤ c (y.1,x.2) * d (x.1,y.2)
  eq : T a = T b
  cut : ∀ X Y, sep X Y → ∑ x ∈ X, a x + ∑ y ∈ Y, b y ≤ T a

def bad (a b c d : G I J → ℚ) := Q a b c d ∧ T c * T d < T a * T b
def size {α : Type} [Fintype α] (f : α → ℚ) := (univ.filter fun x => 0 < f x).card
def minimal (a b c d : G I J → ℚ) := bad a b c d ∧
  ∀ a' b' c' d' : G I J → ℚ, bad a' b' c' d' → size d ≤ size d'

variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def part (f : α → ℚ) (X : Finset α) (x : α) := if x ∈ X then f x else 0
lemma ps (f : α → ℚ) (X U : Finset α) : ∑ x ∈ U, part f X x = ∑ x ∈ U ∩ X, f x := by
  rw [← filter_mem_eq_inter, sum_filter]; rfl
lemma pt (f : α → ℚ) (X : Finset α) : T (part f X) = ∑ x ∈ X, f x := by
  unfold T; rw [ps, univ_inter]
lemma pc (f : α → ℚ) (X : Finset α) : T (part f X) + T (part f Xᶜ) = T f := by
  rw [pt,pt]; exact sum_add_sum_compl _ _
lemma pn {f : α → ℚ} (hf : ∀ x, 0 ≤ f x) (X : Finset α) (x : α) : 0 ≤ part f X x := by
  unfold part; split <;> simp [hf]
lemma tn {f : α → ℚ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ T f := sum_nonneg fun x _ => hf x
lemma smaller {f : α → ℚ} {X : Finset α} (h : 0 < T (part f Xᶜ)) : size (part f X) < size f := by
  rw [pt] at h
  obtain ⟨x,hx,hp⟩ : ∃ x ∈ Xᶜ, 0 < f x := by
    by_contra! e
    exact h.not_ge (sum_nonpos e)
  apply card_lt_card
  constructor
  · intro i hi
    have u := (mem_filter.mp hi).2
    unfold part at u
    split at u
    · exact mem_filter.mpr ⟨mem_univ _,u⟩
    · exact (lt_irrefl _ u).elim
  · intro e
    have := (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ x,hp⟩))).2
    simp [part,mem_compl.mp hx] at this

lemma near (h : Q a b c d) {x} (hx : 0 < a x) : ∃ y, 0 < b y ∧ R x y := by
  by_contra! e
  let Y := univ.filter (fun y => 0 < b y)
  have t := h.cut {x} Y (by
    intro i hi y hy
    rw [mem_singleton.mp hi]
    exact e y (mem_filter.mp hy).2)
  have z : ∑ y ∈ Y, b y = T b := by
    apply sum_subset (subset_univ _)
    intro i hi ni
    exact le_antisymm (le_of_not_gt fun g => ni (mem_filter.mpr ⟨hi,g⟩)) (h.hb _)
  rw [sum_singleton,z,h.eq] at t
  linarith

lemma dp (h : Q a b c d) (p : 0 < T a) : 0 < T d := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < a x := by
    by_contra! e
    exact p.not_ge (sum_nonpos fun i _ => e i)
  obtain ⟨y,hy,r⟩ := near h hx
  have g := (mul_pos hx hy).trans_le (h.mul x y r)
  exact sum_pos' (fun i _ => h.hd i) ⟨_,mem_univ _,pos_of_mul_pos_right g (h.hc _)⟩

lemma join {u v w z r s : ℚ} (p : 0 ≤ w) (q : 0 ≤ z) (l : 0 ≤ r) (k : 0 ≤ s)
    (a1 : u*u ≤ w*r) (a2 : v*v ≤ z*s) : (u+v)*(u+v) ≤ (w+z)*(r+s) := by
  have f := mul_le_mul a1 a2 (mul_self_nonneg v) (mul_nonneg p l)
  by_contra! h
  have e : w*s+z*r < 2*u*v := by linarith
  have j := mul_self_lt_mul_self (add_nonneg (mul_nonneg p k) (mul_nonneg q l)) e
  nlinarith only [j,f,sq_nonneg (w*s-z*r)]

lemma parts {X Y C E : Finset (G I J)} (h : Q a b c d)
    (r : ∀ x ∈ X, ∀ y ∈ Y, R x y → (y.1,x.2) ∈ C ∧ (x.1,y.2) ∈ E)
    (e : T (part a X) = T (part b Y))
    (s : ∀ U V, sep U V → (∑ x ∈ U ∩ X, a x) + ∑ y ∈ V ∩ Y, b y ≤ T (part a X)) :
    Q (part a X) (part b Y) (part c C) (part d E) := by
  refine ⟨pn h.ha _,pn h.hb _,pn h.hc _,pn h.hd _,?_,e,?_⟩
  · intro x y g
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ Y
      · obtain ⟨i,j⟩ := r x hx y hy g
        simpa [part,hx,hy,i,j] using h.mul x y g
      rw [show part b Y y = 0 by simp [part,hy],mul_zero]
      exact mul_nonneg (pn h.hc _ _) (pn h.hd _ _)
    rw [show part a X x = 0 by simp [part,hx],zero_mul]
    exact mul_nonneg (pn h.hc _ _) (pn h.hd _ _)
  · intro U V g
    rw [ps,ps]
    exact s U V g


lemma su (f : α → ℚ) (X U : Finset α) :
    ∑ x ∈ U ∪ X, f x = (∑ x ∈ U ∩ Xᶜ, f x) + ∑ x ∈ X, f x := by
  rw [show U ∪ X = U ∩ Xᶜ ∪ X by ext;simp;tauto,sum_union (disjoint_left.mpr fun i u v => mem_compl.mp (mem_inter.mp u).2 v)]

lemma tight (l : minimal a b c d) (X Y : Finset (G I J)) (s : sep X Y)
    (e : (∑ x ∈ X, a x) + ∑ y ∈ Y, b y = T a)
    (p : 0 < ∑ x ∈ X, a x) (q : 0 < ∑ y ∈ Y, b y) : False := by
  have h := l.1.1
  let C := univ.filter (fun z : G I J => ∃ x ∈ X, x.1 < z.1 ∧ x.2 = z.2)
  let E := univ.filter (fun z : G I J => ∃ x ∈ X, x.2 < z.2 ∧ x.1 = z.1)
  rw [← pt,← pt] at e
  rw [← pt] at p q
  have l1 : Q (part a X) (part b Yᶜ) (part c C) (part d E) := by
    apply parts h
    · intro x hx y _ g
      exact ⟨mem_filter.mpr ⟨mem_univ _,x,hx,g.1,rfl⟩,mem_filter.mpr ⟨mem_univ _,x,hx,g.2,rfl⟩⟩
    · linarith [pc b Y,h.eq]
    intro U V t
    have u := h.cut (U ∩ X) (V ∪ Y) (by
      intro x hx y hy
      rcases mem_union.mp hy with hy|hy
      · exact t x (mem_inter.mp hx).1 y hy
      exact s x (mem_inter.mp hx).2 y hy)
    rw [su,← pt b Y] at u
    linarith
  have l2 : Q (part a Xᶜ) (part b Y) (part c Cᶜ) (part d Eᶜ) := by
    apply parts h
    · intro x _ y hy g
      constructor
      · apply mem_compl.mpr
        intro t
        obtain ⟨z,hz,r,w⟩ := (mem_filter.mp t).2
        exact s z hz y hy ⟨r,w.trans_lt g.2⟩
      apply mem_compl.mpr
      intro t
      obtain ⟨z,hz,r,w⟩ := (mem_filter.mp t).2
      exact s z hz y hy ⟨w.trans_lt g.1,r⟩
    · linarith [pc a X]
    intro U V t
    have u := h.cut (U ∪ X) (V ∩ Y) (by
      intro x hx y hy
      rcases mem_union.mp hx with hx|hx
      · exact t x hx y (mem_inter.mp hy).1
      exact s x hx y (mem_inter.mp hy).2)
    rw [su,← pt a X] at u
    linarith [pc a X]
  have aux {a' b' c' d' : G I J → ℚ} (g : Q a' b' c' d') (k : size d' < size d) :
      T a' * T a' ≤ T c' * T d' := by
    by_contra! v
    exact k.not_ge (l.2 _ _ _ _ ⟨g,by rwa [← g.eq]⟩)
  have u := aux l1 (smaller (dp l2 (l2.eq.symm ▸ q)))
  have v := aux l2 (smaller (by rw [compl_compl];exact dp l1 p))
  have w := join (tn l1.hc) (tn l2.hc) (tn l1.hd) (tn l2.hd) u v
  rw [pc,pc,pc] at w
  exact l.1.2.not_ge (by rwa [← h.eq])


def bump (j k : J) (t : ℚ) (f : G I J → ℚ) (x : G I J) :=
  f x + t * ((if x.2 = k then f (x.1,j) else 0) - (if x.2 = j then f (x.1,j) else 0))

lemma totalB (j k : J) (t : ℚ) (f : G I J → ℚ) : T (bump j k t f) = T f := by
  unfold T bump
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [sum_add_distrib,← mul_sum,sum_sub_distrib]

lemma bn {f : G I J → ℚ} (h : ∀ x, 0 ≤ f x) {j k : J} (r : j < k)
    {t : ℚ} (u : 0 ≤ t) (v : t ≤ 1) (x : G I J) : 0 ≤ bump j k t f x := by
  obtain ⟨i,l⟩ := x
  by_cases e : l = j
  · subst l
    simp [bump,r.ne]
    nlinarith [h (i,j)]
  simp only [bump,e,↓reduceIte,sub_zero]
  split
  · exact add_nonneg (h _) (mul_nonneg u (h _))
  · simpa using h (i,l)

lemma bm (h : Q a b c d) {j k : J} (r : j < k)
    {t : ℚ} (u : 0 ≤ t) (v : t ≤ 1) (x y : G I J) (g : R x y) :
    bump j k t a x * b y ≤ bump j k t c (y.1,x.2) * d (x.1,y.2) := by
  have z := h.mul x y g
  obtain ⟨i,l⟩ := x
  by_cases e : l = j
  · subst l
    simpa [bump,r.ne,sub_mul,mul_assoc,sub_eq_add_neg,add_mul] using mul_le_mul_of_nonneg_left z (sub_nonneg.mpr v)
  by_cases f : l = k
  · subst l
    have w := h.mul (i,j) y ⟨g.1,r.trans g.2⟩
    simpa [bump,e,add_mul,mul_assoc] using add_le_add z (mul_le_mul_of_nonneg_left w u)
  simpa [bump,e,f] using z

def slope (j k : J) (a : G I J → ℚ) (X : Finset (G I J)) :=
  ∑ x ∈ X, ((if x.2 = k then a (x.1,j) else 0) - (if x.2 = j then a (x.1,j) else 0))

lemma sb (j k : J) (t : ℚ) (a : G I J → ℚ) (X : Finset (G I J)) :
    ∑ x ∈ X, bump j k t a x = (∑ x ∈ X, a x) + t * slope j k a X := by
  unfold slope bump; rw [sum_add_distrib,mul_sum]


lemma missing {f : α → ℚ} (hf : ∀ x, 0 ≤ f x) {X : Finset α} {x}
    (hx : 0 < f x) (ne : x ∉ X) : ∑ i ∈ X, f i < T f := by
  have e := single_le_sum (f:=f) (fun i _ => hf i) (mem_compl.mpr ne)
  have w := pc f X
  rw [pt,pt] at w
  linarith

lemma posmem {f : α → ℚ} {X : Finset α} (t : 0 < ∑ i ∈ X, f i) : ∃ i ∈ X, 0 < f i := by
  by_contra! h
  exact t.not_ge (sum_nonpos h)

lemma move (l : minimal a b c d) {j k : J} (r : j < k)
    (good : ∀ i, 0 < a (i,j) → ∃ y, 0 < b y ∧ R (i,k) y) :
    minimal (bump j k 1 a) b (bump j k 1 c) d := by
  have h := l.1.1
  let S := univ.filter fun z : Finset (G I J) × Finset (G I J) =>
    sep z.1 z.2 ∧ 0 < slope j k a z.1
  let F := fun z : Finset (G I J) × Finset (G I J) =>
    (T a - (∑ i ∈ z.1, a i) - ∑ i ∈ z.2, b i) / slope j k a z.1
  let U := insert 1 (S.image F)
  let t := U.min' (insert_nonempty _ _)
  have tv : t ≤ 1 := min'_le _ _ (mem_insert_self _ _)
  have tm : t ∈ U := min'_mem _ _
  have tu : 0 ≤ t := by
    rcases mem_insert.mp tm with e|e
    · rw [e];norm_num
    obtain ⟨⟨X,Y⟩,m,f⟩ := mem_image.mp e
    rw [← f]
    obtain ⟨g,u⟩ := (mem_filter.mp m).2
    exact div_nonneg (by linarith [h.cut _ _ g]) u.le
  have q : Q (bump j k t a) b (bump j k t c) d := by
    refine ⟨bn h.ha r tu tv,h.hb,bn h.hc r tu tv,h.hd,bm h r tu tv,by rw [totalB,h.eq],?_⟩
    intro X Y g
    rw [totalB,sb]
    by_cases u : 0 < slope j k a X
    · have w : t ≤ F (X,Y) := min'_le _ _ (mem_insert_of_mem
        (mem_image_of_mem F (mem_filter.mpr ⟨mem_univ _,g,u⟩)))
      have v := (le_div_iff₀ u).mp w
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos tu (le_of_not_gt u),h.cut X Y g]
  have lm : minimal (bump j k t a) b (bump j k t c) d :=
    ⟨⟨q,by rw [totalB,totalB];exact l.1.2⟩,l.2⟩
  by_cases ne : t = 1
  · rwa [ne] at lm
  have e := (mem_insert.mp tm).resolve_left ne
  obtain ⟨⟨X,Y⟩,m,f⟩ := mem_image.mp e
  obtain ⟨g,u⟩ := (mem_filter.mp m).2
  change sep X Y at g
  change 0 < slope j k a X at u
  have w := (div_eq_iff u.ne').mp f
  dsimp only at w
  have eq : (∑ x ∈ X, bump j k t a x) + ∑ y ∈ Y, b y = T (bump j k t a) := by
    rw [sb,totalB];linarith
  apply (tight lm X Y g eq _ _).elim
  · obtain ⟨x,hx,p⟩ := posmem u
    have e1 : x.2 = k := by
      by_contra n
      simp only [n,↓reduceIte] at p
      split at p <;> linarith [h.ha (x.1,j)]
    rw [ite_eq_left e1,ite_eq_right (e1 ▸ r.ne' : x.2 ≠ j),sub_zero] at p
    obtain ⟨y,hy,v⟩ := good x.1 p
    have z := missing h.hb hy (fun i => g x hx y i (by simpa [← e1] using v))
    linarith [q.eq]
  have z := sum_le_sum_of_subset_of_nonneg (f:=bump j k 1 a) (subset_univ X)
    (fun i _ _ => bn h.ha r zero_le_one le_rfl i)
  change _ ≤ T _ at z
  rw [totalB,sb] at z
  rw [totalB,sb] at eq
  linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne tv ne) u]


def tr (f : G I J → ℚ) (x : G Jᵒᵈ Iᵒᵈ) := f (x.2,x.1)
lemma st (f : G I J → ℚ) (X : Finset (G Jᵒᵈ Iᵒᵈ)) :
    ∑ x ∈ X, tr f x = ∑ x ∈ X.image Prod.swap, f x :=
  (sum_image (f:=f) Prod.swap_injective.injOn).symm
lemma tt (f : G I J → ℚ) : T (tr f) = T f := by
  unfold T
  rw [st,show (univ : Finset (G Jᵒᵈ Iᵒᵈ)).image Prod.swap = univ by
    exact image_univ_of_surjective Prod.swap_surjective]
  rfl
lemma ts (f : G I J → ℚ) : size (tr f) = size f := by
  unfold size
  have inj : Function.Injective (fun z : G Jᵒᵈ Iᵒᵈ => ((z.2,z.1) : G I J)) := Prod.swap_injective
  rw [← card_image_of_injective _ inj]
  congr 1
  ext x
  rw [mem_image,mem_filter]
  exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨mem_univ _,(mem_filter.mp h).2⟩,fun h => ⟨x.swap,mem_filter.mpr ⟨mem_univ _,h.2⟩,rfl⟩⟩
lemma tb (l : bad a b c d) : bad (tr b) (tr a) (tr c) (tr d) := by
  have h := l.1
  refine ⟨⟨fun x => h.hb _,fun x => h.ha _,fun x => h.hc _,fun x => h.hd _,?_,by rw [tt,tt,h.eq],?_⟩,?_⟩
  · intro x y r
    rw [mul_comm]
    exact h.mul y.swap x.swap ⟨r.2,r.1⟩
  · intro X Y g
    rw [st,st,tt,add_comm,← h.eq]
    apply h.cut
    intro x hx y hy r
    obtain ⟨i,u,rfl⟩ := mem_image.mp hx
    obtain ⟨j,v,rfl⟩ := mem_image.mp hy
    exact g j v i u ⟨r.2,r.1⟩
  rw [tt,tt,tt,tt,mul_comm (T b)]
  exact l.2
lemma tm (l : minimal a b c d) : minimal (tr b) (tr a) (tr c) (tr d) := by
  refine ⟨tb l.1,?_⟩
  intro u v w z e
  rw [ts]; exact (l.2 _ _ _ _ (tb e)).trans_eq (ts z)

lemma rightmost (l : minimal a b c d) {y : G I J} (hy : 0 < b y)
    (my : ∀ z, 0 < b z → z.1 ≤ y.1) {j k : J} (r : j < k) (s : k < y.2) :
    minimal (bump j k 1 a) b (bump j k 1 c) d := by
  apply move l r
  intro i p
  obtain ⟨z,v,g⟩ := near l.1.1 p
  exact ⟨y,hy,g.1.trans_le (my z v),s⟩


def score (x y : G I J) := (univ.filter (fun t => x.2 ≤ t)).card + (univ.filter (fun t => t ≤ y.1)).card
def Low (a : G I J → ℚ) (x : G I J) := 0 < a x ∧ ∀ z, 0 < a z → x.2 ≤ z.2
def High (b : G I J → ℚ) (y : G I J) := 0 < b y ∧ ∀ z, 0 < b z → z.1 ≤ y.1
lemma pick (l : minimal a b c d) : (∃ x, Low a x) ∧ (∃ y, High b y) := by
  have h := l.1.1
  have p : 0 < T a := by
    by_contra! t
    have z := le_antisymm t (tn h.ha)
    have w := l.1.2
    rw [z,zero_mul] at w
    exact w.not_ge (mul_nonneg (tn h.hc) (tn h.hd))
  obtain ⟨x,_,u⟩ := posmem p
  rw [h.eq] at p
  obtain ⟨y,_,v⟩ := posmem p
  obtain ⟨i,m,r⟩ := exists_min_image (univ.filter fun x => 0 < a x) Prod.snd
    ⟨x,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  obtain ⟨j,n,s⟩ := exists_max_image (univ.filter fun y => 0 < b y) Prod.fst
    ⟨y,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  exact ⟨⟨i,(mem_filter.mp m).2,fun z hz => r z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩,
    ⟨j,(mem_filter.mp n).2,fun z hz => s z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩⟩

def Best (a b c d : G I J → ℚ) (x y : G I J) := minimal a b c d ∧ Low a x ∧ High b y ∧
  ∀ (a' b' c' d' : G I J → ℚ) x' y', minimal a' b' c' d' → Low a' x' → High b' y' →
    score x y ≤ score x' y'

lemma flipBest {x y} (l : Best a b c d x y) : Best (tr b) (tr a) (tr c) (tr d) y.swap x.swap := by
  refine ⟨tm l.1,⟨l.2.2.1.1,fun z => l.2.2.1.2 z.swap⟩,⟨l.2.1.1,fun z => l.2.1.2 z.swap⟩,?_⟩
  intro u v w z i j m n o
  have e := l.2.2.2 (tr v) (tr u) (tr w) (tr z) j.swap i.swap (tm m)
    ⟨o.1,fun t => o.2 t.swap⟩ ⟨n.1,fun t => n.2 t.swap⟩
  unfold score
  rw [add_comm,add_comm (univ.filter (fun t => i.2 ≤ t)).card]
  exact e

lemma top {x y} (l : Best a b c d x y) {z} (p : 0 < b z) (g : y.1 ≤ z.1)
    (k : J) (r : x.2 < k) : z.2 ≤ k := by
  by_contra! e
  have m := rightmost l.1 p (fun w u => (l.2.2.1.2 w u).trans g) r e
  obtain ⟨i,hi⟩ := (pick m).1
  have w : x.2 < i.2 := by
    have u := hi.1
    by_contra! v
    have a1 := v.trans_lt r
    by_cases h : i.2 = x.2
    · simp [bump,a1.ne,← h] at u
    simp [bump,a1.ne,h] at u
    exact h (le_antisymm v (l.2.1.2 i u))
  have ss := l.2.2.2 _ _ _ _ i y m hi l.2.2.1
  have vv : (univ.filter (fun t => i.2 ≤ t)).card < (univ.filter (fun t => x.2 ≤ t)).card := by
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,w.le.trans (mem_filter.mp hk).2⟩,?_⟩
    intro b
    exact w.not_ge (mem_filter.mp (b (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))).2
  unfold score at ss
  omega


lemma pair {x y} (l : Best a b c d x y) : R x y := by
  obtain ⟨z,hz,r⟩ := near l.1.1.1 l.2.1.1
  obtain ⟨w,hw,s⟩ := near (tm l.1).1.1 (x:=y.swap) l.2.2.1.1
  exact ⟨r.1.trans_le (l.2.2.1.2 z hz),(l.2.1.2 w.swap hw).trans_lt s.1⟩

lemma uniq {x y} (l : Best a b c d x y) {z} (p : 0 < b z) (g : R x z) : z = y := by
  have u : y.1 ≤ z.1 := by
    by_contra! w
    exact g.1.not_ge (top (flipBest l) (z:=x.swap) l.2.1.1 le_rfl z.1 w)
  exact Prod.ext (le_antisymm (l.2.2.1.2 z p) u)
    (le_antisymm (top l p u _ (pair l).2) (top l l.2.2.1.1 le_rfl _ g.2))

lemma ax {x y} (l : Best a b c d x y) :
    a x ≤ b y ∧ (b y ≤ a x → T b ≤ b y) := by
  let Y := ({y}ᶜ : Finset (G I J)).filter fun z => 0 < b z
  have h := l.1.1.1
  have s : sep {x} Y := by
    intro i hi z hz
    rw [mem_singleton.mp hi]
    obtain ⟨u,p⟩ := mem_filter.mp hz
    exact fun g => mem_compl.mp u (mem_singleton.mpr (uniq l p g))
  have w : b y + ∑ z ∈ Y, b z = T b := by
    have u := pc b {y}
    rw [pt,pt,sum_singleton] at u
    rw [← u]
    congr 1
    apply sum_subset (filter_subset _ _)
    intro i hi ni
    exact le_antisymm (le_of_not_gt fun g => ni (mem_filter.mpr ⟨hi,g⟩)) (h.hb _)
  have v := h.cut _ _ s
  rw [sum_singleton,h.eq] at v
  refine ⟨by linarith,?_⟩
  intro e
  by_contra! g
  apply tight l.1 _ _ s
  · rw [sum_singleton,h.eq];linarith
  · rw [sum_singleton];exact l.2.1.1
  linarith

lemma impossible {x y} (l : Best a b c d x y) : False := by
  have h := l.1.1.1
  have e : b y ≤ a x := (ax (flipBest l)).1
  have u := (ax l).2 e
  have v := h.eq.le.trans (u.trans e)
  have w := h.mul x y (pair l)
  have j : c (y.1,x.2) ≤ T c := single_le_sum (fun i _ => h.hc i) (mem_univ _)
  have k : d (x.1,y.2) ≤ T d := single_le_sum (fun i _ => h.hd i) (mem_univ _)
  exact l.1.1.2.not_ge ((mul_le_mul v u (tn h.hb) (h.ha _)).trans
    (w.trans (mul_le_mul j k (h.hd _) (tn h.hc))))

lemma doneQ (h : Q a b c d) : T a * T b ≤ T c * T d := by
  by_contra! e
  have m : ∃ n : ℕ, ∃ a b c d : G I J → ℚ, bad a b c d ∧ size d = n :=
    ⟨_,a,b,c,d,⟨h,e⟩,rfl⟩
  obtain ⟨u,v,w,z,g,k⟩ := Nat.find_spec m
  have l : minimal u v w z := ⟨g,fun i j r s t => k.le.trans (Nat.find_min' m ⟨i,j,r,s,t,rfl⟩)⟩
  obtain ⟨⟨x,p⟩,⟨y,q⟩⟩ := pick l
  have n : ∃ t : ℕ, ∃ (a b c d : G I J → ℚ) (x y : G I J),
      minimal a b c d ∧ Low a x ∧ High b y ∧ score x y = t :=
    ⟨_,u,v,w,z,x,y,l,p,q,rfl⟩
  obtain ⟨a',b',c',d',x',y',l',p',q',t⟩ := Nat.find_spec n
  exact impossible (a:=a') (b:=b') (c:=c') (d:=d') (x:=x') (y:=y')
    ⟨l',p',q',fun i j r s f g u v w => t.le.trans (Nat.find_min' n ⟨i,j,r,s,f,g,u,v,w,rfl⟩)⟩
end GridBound


theorem Conjectures.CaccettaHaggkvist.CssFourFunctionsInequality : (by
  classical
  exact ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    let Grid : Type := Fin m × Fin n
    let SumOn : (Grid → ℚ) → Finset Grid → ℚ := fun f S => ∑ x ∈ S, f x
    let Dom : Grid → Grid → Prop := fun x y => x.1.val < y.1.val ∧ x.2.val < y.2.val
    ∀ (a b c d : Grid → ℚ),
      (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → (∀ x, 0 ≤ c x) → (∀ x, 0 ≤ d x) →
      (∀ (i i' : Fin m) (j j' : Fin n), i.val < i'.val → j.val < j'.val →
        a (i, j) * b (i', j') ≤ c (i', j) * d (i, j')) →
      SumOn a Finset.univ = SumOn b Finset.univ →
      (∀ X Y : Finset Grid, SumOn a Finset.univ < SumOn a X + SumOn b Y →
        ∃ x ∈ X, ∃ y ∈ Y, Dom x y) →
      SumOn a Finset.univ * SumOn b Finset.univ ≤ SumOn c Finset.univ * SumOn d Finset.univ) := by
  classical
  intro m n _ _
  dsimp only
  intro a b c d ha hb hc hd h e g
  apply GridBound.doneQ (a:=a) (b:=b) (c:=c) (d:=d)
  refine ⟨ha,hb,hc,hd,?_,e,?_⟩
  · intro x y r
    exact h _ _ _ _ r.1 r.2
  intro X Y s
  by_contra! t
  obtain ⟨x,hx,y,hy,r⟩ := g X Y t
  exact s x hx y hy r
