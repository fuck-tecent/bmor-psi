import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace RingCut
variable {V : Type}
abbrev Rel (V : Type) := V → V → Prop
def circ (p : V → ℤ) (x y z : V) :=
  (p x < p y ∧ p y < p z) ∨ (p y < p z ∧ p z < p x) ∨ (p z < p x ∧ p x < p y)
structure Valid (S : Finset V) (p : V → ℤ) (A : Rel V) : Prop where
  inj : Set.InjOn p (S : Set V)
  loop : ∀ x ∈ S, ¬ A x x
  asym : ∀ x ∈ S, ∀ y ∈ S, A x y → ¬ A y x
  tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A x y → A y z → ¬ A z x
  arc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, circ p x y z → A x z → A x y ∧ A y z
variable {S : Finset V} {p : V → ℤ} {A : Rel V}
def Same (S : Finset V) (p q : V → ℤ) :=
  Set.InjOn q (S : Set V) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, circ p x y z ↔ circ q x y z
def before (p : V → ℤ) (a : ℤ) (x : V) := p x ≤ a

variable {q r : V → ℤ}
lemma Same.trans (h : Same S p q) (g : Same S q r) : Same S p r :=
  ⟨g.1,fun x i y j z k => (h.2 x i y j z k).trans (g.2 x i y j z k)⟩
lemma Valid.change (h : Valid S p A) (g : Same S p q) : Valid S q A :=
  ⟨g.1,h.loop,h.asym,h.tri,fun x i y j z k e => h.arc x i y j z k ((g.2 x i y j z k).mpr e)⟩
lemma Valid.sub (h : Valid S p A) {U : Finset V} (u : U ⊆ S) : Valid U p A :=
  ⟨fun _ i _ j => h.inj (u i) (u j),fun x i => h.loop x (u i),fun x i y j => h.asym x (u i) y (u j),
    fun x i y j z k => h.tri x (u i) y (u j) z (u k),
    fun x i y j z k => h.arc x (u i) y (u j) z (u k)⟩
def rot (p : V → ℤ) (a b : ℤ) (x : V) := if p x ≤ a then p x + b else p x
lemma rotate (h : Valid S p A) (a : ℤ) :
    ∃ q, Same S p q ∧ ∀ x ∈ S, ∀ y ∈ S,
      (q x < q y ↔ (p x ≤ a ∧ p y ≤ a ∧ p x < p y) ∨
      (a < p x ∧ a < p y ∧ p x < p y) ∨ (a < p x ∧ p y ≤ a)) := by
  let b := 2*(S.sup fun x => (p x).natAbs : ℕ)+1
  have bd (x) (i : x ∈ S) : (p x).natAbs ≤ S.sup (fun x => (p x).natAbs) :=
    le_sup (f:=fun x => (p x).natAbs) i
  have v (x) (i : x ∈ S) (y) (j : y ∈ S) : p x < p y + (b:ℤ) := by
    unfold b;have := bd x i;have := bd y j;omega
  refine ⟨rot p a b,⟨?_,?_⟩,?_⟩
  · intro x i y j e
    apply h.inj i j
    unfold rot at e
    have := v x i y j; have := v y j x i
    split_ifs at e <;> omega
  · intro x i y j z k
    have := v x i y j; have := v y j x i
    have := v x i z k; have := v z k x i
    have := v z k y j; have := v y j z k
    unfold circ rot
    split_ifs <;> omega
  intro x i y j
  have := v x i y j;have := v y j x i
  unfold rot;split_ifs <;> omega

def fee (p : V → ℤ) (A : Rel V) (x y : V) : ℤ :=
  if A x y then (if p y < p x then 3 else 1) else 0
def cost (S : Finset V) (p : V → ℤ) (A : Rel V) (w : V → ℤ) :=
  ∑ x ∈ S, ∑ y ∈ S, w x * w y * fee p A x y
def mass (S : Finset V) (w : V → ℤ) := ∑ x ∈ S, w x
def bound (S : Finset V) (w : V → ℤ) := (mass S w)^2 - ∑ x ∈ S, (w x)^2
def OK (S : Finset V) (p : V → ℤ) (A : Rel V) (w : V → ℤ) :=
  ∃ q, Same S p q ∧ 2*cost S q A w ≤ bound S w


lemma same_refl (h : Valid S p A) : Same S p p := ⟨h.inj,by intros;rfl⟩
lemma first (h : Valid S p A) (a : V) (i : a ∈ S) :
    ∃ q, Same S p q ∧ ∀ x ∈ S, q a ≤ q x := by
  obtain ⟨q,u,v⟩ := rotate h (p a-1)
  refine ⟨q,u,fun x j => le_of_not_gt fun e => ?_⟩
  have := (v x j a i).mp e; omega

def Adj (S : Finset V) (p : V → ℤ) (x y : V) :=
  x ≠ y ∧ ∀ z ∈ S, ¬circ p x z y
lemma precede (h : Valid S p A) {x y : V} (i : x ∈ S) (j : y ∈ S)
    (e : Adj S p x y) {z} (k : z ∈ S) (m : z ≠ x) (n : z ≠ y) :
    circ p x y z := by
  have a := e.2 z k
  have b : p x ≠ p y := fun g => e.1 (h.inj i j g)
  have c : p z ≠ p x := fun g => m (h.inj k i g)
  have d : p z ≠ p y := fun g => n (h.inj k j g)
  unfold circ at *;omega

lemma align {U : Finset V} (u : U ⊆ S) (s : Same U p q) (v : Same S p r)
    {a} (i : a ∈ U) (l : ∀ x ∈ U, q a ≤ q x) (m : ∀ x ∈ U, r a ≤ r x) :
    ∀ x ∈ U, ∀ y ∈ U, q x < q y ↔ r x < r y := by
  intro x j y k
  have t := (s.2 a i x j y k).symm.trans (v.2 a (u i) x (u j) y (u k))
  have c : q x = q a ↔ r x = r a :=
    ⟨fun e => congrArg r (s.1 j i e),fun e => congrArg q (v.1 (u j) (u i) e)⟩
  have := l x j;have := l y k;have := m x j;have := m y k
  have d : q y = q a ↔ r y = r a :=
    ⟨fun e => congrArg r (s.1 k i e),fun e => congrArg q (v.1 (u k) (u i) e)⟩
  unfold circ at t;omega

lemma lift (h : Valid S p A) {U : Finset V} (u : U ⊆ S) (s : Same U p q) :
    ∃ r, Same S p r ∧ ∀ x ∈ U, ∀ y ∈ U, q x < q y ↔ r x < r y := by
  by_cases g : U.Nonempty
  · obtain ⟨a,i,l⟩ := exists_min_image U q g
    obtain ⟨r,t,m⟩ := first h a (u i)
    exact ⟨r,t,align u s t i l (fun x j => m x (u j))⟩
  exact ⟨p,same_refl h,fun x i => (g ⟨x,i⟩).elim⟩


variable {w : V → ℤ}
lemma erase_ok (h : Valid S p A) {a} (i : a ∈ S) (z : w a = 0)
    (o : OK (S.erase a) p A w) : OK S p A w := by
  obtain ⟨q,g,b⟩ := o
  obtain ⟨r,l,t⟩ := lift h (erase_subset a S) g
  refine ⟨r,l,?_⟩
  have k (f : V → ℤ) (v : f a = 0) : ∑ x ∈ S, f x = ∑ x ∈ S.erase a, f x := by
    simpa [v] using (add_sum_erase S f i).symm
  have c : cost S r A w = cost (S.erase a) q A w := by
    unfold cost
    rw [k _ (by simp [z])]
    apply sum_congr rfl
    intro x j
    rw [k _ (by simp [z])]
    apply sum_congr rfl
    intro y m
    simp only [fee,t y m x j]
  have d : bound S w = bound (S.erase a) w := by
    unfold bound mass
    rw [k _ z,k _ (by simp [z])]
  rwa [c,d]

lemma twins_order (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S)
    (adj : Adj S p x y) (s : Same (S.erase x) p q) :
    ∃ r, Same S p r ∧ r x < r y ∧
      (∀ a ∈ S.erase x, ∀ b ∈ S.erase x, q a < q b ↔ r a < r b) := by
  have jy := mem_erase.mpr ⟨adj.1.symm,j⟩
  obtain ⟨a,m,l⟩ := exists_min_image (S.erase x) q ⟨y,jy⟩
  by_cases e : a = y
  · subst a
    obtain ⟨r,t,b⟩ := first h x i
    have v : r x < r y := lt_of_le_of_ne (b y j) (fun g => adj.1 (t.1 i j g))
    refine ⟨r,t,v,align (erase_subset x S) s t jy l ?_⟩
    intro z hz
    obtain ⟨d,k⟩ := mem_erase.mp hz
    by_cases n : z = y
    · rw [n]
    have u := (t.2 x i y j z k).mp (precede h i j adj k d n)
    have := b z k
    unfold circ at u;omega
  obtain ⟨r,t,b⟩ := first h a (mem_erase.mp m).2
  have u := (t.2 x i y j a (mem_erase.mp m).2).mp
    (precede h i j adj (mem_erase.mp m).2 (mem_erase.mp m).1 e)
  have := b x i;have := b y j
  exact ⟨r,t,by unfold circ at u;omega,
    align (erase_subset x S) s t m l (fun z hz => b z (mem_erase.mp hz).2)⟩

def combo (w : V → ℤ) (x y z : V) := w z + if z = y then w x else 0

lemma splitSum (S : Finset V) (x : V) {y} (i : y ∈ S) (w : V → ℤ) (F : V → ℤ) :
    ∑ z ∈ S, combo w x y z * F z = (∑ z ∈ S, w z * F z) + w x * F y := by
  simp [combo,add_mul,sum_add_distrib,ite_mul,i]


set_option maxHeartbeats 800000 in
lemma contract (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S) (adj : Adj S p x y)
    (xy : A x y) (sub : ∀ z ∈ S, A z x → A z y)
    (pos : ∀ z ∈ S, 0 ≤ w z)
    (o : OK (S.erase x) p A (combo w x y)) : OK S p A w := by
  obtain ⟨q,g,u⟩ := o
  obtain ⟨r,t,e,l⟩ := twins_order h i j adj g
  refine ⟨r,t,?_⟩
  let U := S.erase x
  have jy : y ∈ U := mem_erase.mpr ⟨adj.1.symm,j⟩
  have b : bound U (combo w x y) = bound S w - 2*w x*w y := by
    have a : mass U (combo w x y) = mass S w := by
      unfold mass
      rw [← add_sum_erase S w i]
      simp [combo,sum_add_distrib,jy,U,add_comm]
    have z : ∑ t ∈ U, (combo w x y t)^2 =
        (∑ t ∈ U, (w t)^2) + 2*w x*w y + (w x)^2 := by
      rw [← add_sum_erase U _ jy,← add_sum_erase U (fun t => (w t)^2) jy]
      have k : ∑ t ∈ U.erase y, combo w x y t ^2 = ∑ t ∈ U.erase y, w t ^2 :=
        sum_congr rfl fun t ht => by simp [combo,(mem_erase.mp ht).1]
      rw [k];simp [combo];ring
    unfold bound
    rw [a,z,← add_sum_erase S (fun t => (w t)^2) i]
    dsimp [U];ring
  have f (z) (k : z ∈ U) : fee r A z x ≤ fee q A z y ∧
      fee r A x z ≤ fee q A y z + (if z = y then 1 else 0) := by
    obtain ⟨m,v⟩ := mem_erase.mp k
    by_cases n : z = y
    · subst z
      simp [fee,h.asym x i y j xy,xy,h.loop y j,e.not_gt]
    have d := precede h i j adj v m n
    have c := (t.2 x i y j z v).mp d
    have zx := sub z v
    have xz : A x z → A y z := fun a => (h.arc x i y j z v d a).2
    have := l y jy z k
    have := l z k y jy
    unfold circ at c
    have p1 : (q y < q z) ↔ r x < r z := by omega
    have p2 : (q z < q y) ↔ r z < r x := by omega
    simp only [fee,p1,p2,n,↓reduceIte,add_zero]
    constructor
    · by_cases a : A z x
      · simp [a,zx a]
      simp only [a,↓reduceIte];split_ifs <;> decide
    by_cases a : A x z
    · simp [a,xz a]
    simp only [a,↓reduceIte];split_ifs <;> decide
  have z (a) (k : a ∈ U) : ∑ b ∈ S, w a*w b*fee r A a b ≤
      ∑ b ∈ U, w a*combo w x y b*fee q A a b := by
    rw [← add_sum_erase S _ i]
    simp_rw [show ∀ b, w a*combo w x y b*fee q A a b = combo w x y b*(w a*fee q A a b) from
      fun _ => by ring]
    rw [splitSum U x jy,add_comm]
    apply add_le_add
    · apply sum_le_sum
      intro b j
      simp only [fee,l b j a k]
      exact le_of_eq (by ring)
    have t := mul_le_mul_of_nonneg_left (f a k).1
      (mul_nonneg (pos a (mem_erase.mp k).2) (pos x i))
    linarith
  have v : ∑ a ∈ S, w x*w a*fee r A x a ≤
      w x*w y + w x*(∑ a ∈ U, combo w x y a*fee q A y a) := by
    rw [← add_sum_erase S _ i,splitSum U x jy]
    simp only [fee,h.loop x i,h.loop y j,↓reduceIte,mul_zero,zero_add,add_zero]
    rw [mul_sum]
    rw [show w x*w y = ∑ a ∈ U, w x*w a*(if a=y then (1:ℤ) else 0) by
      simp [mul_ite,jy],← sum_add_distrib]
    apply sum_le_sum
    intro a k
    have t := mul_le_mul_of_nonneg_left (f a k).2
      (mul_nonneg (pos x i) (pos a (mem_erase.mp k).2))
    unfold fee at t
    linarith
  have d : cost S r A w ≤ w x*w y + cost U q A (combo w x y) := by
    unfold cost
    rw [← add_sum_erase S _ i]
    simp_rw [mul_assoc,← mul_sum]
    rw [splitSum U x jy]
    have z' := sum_le_sum z
    simp_rw [mul_assoc,← mul_sum] at z' v
    change _ ≤ _ at z'
    unfold U at *
    linarith
  change 2*cost U q A (combo w x y) ≤ bound U (combo w x y) at u
  rw [b] at u
  linarith


def ins (S : Finset V) (A : Rel V) (x : V) := S.filter fun z => A z x
def outs (S : Finset V) (A : Rel V) (x : V) := S.filter (A x)
lemma regular (h : Valid S p A)
    (n : ∀ x ∈ S, ∀ y ∈ S, Adj S p x y → (∀ z ∈ S, A z x → A z y) → False)
    {a} (m : a ∈ S) (l : ∀ x ∈ S, (ins S A a).card ≤ (ins S A x).card) :
    ∀ x ∈ S, (ins S A x).card = (ins S A a).card := by
  obtain ⟨q,u,b⟩ := first h a m
  by_contra! e
  obtain ⟨x,j,w⟩ := e
  let T := S.filter fun z => (ins S A z).card ≠ (ins S A a).card
  obtain ⟨y,k,f⟩ := exists_min_image T q ⟨x,mem_filter.mpr ⟨j,w⟩⟩
  obtain ⟨i,v⟩ := mem_filter.mp k
  have ay : q a < q y := lt_of_le_of_ne (b y i) (fun g => v (by rw [u.1 m i g]))
  obtain ⟨z,d,g⟩ := exists_max_image (S.filter fun t => q t < q y) q ⟨a,mem_filter.mpr ⟨m,ay⟩⟩
  obtain ⟨r,s⟩ := mem_filter.mp d
  have zt : (ins S A z).card = (ins S A a).card := by
    by_contra o
    exact s.not_ge (f z (mem_filter.mpr ⟨r,o⟩))
  have adj : Adj S p z y := by
    refine ⟨fun e => s.ne (congrArg q e),?_⟩
    intro t e c
    have o := (u.2 z r t e y i).mp c
    unfold circ at o
    have w := g t (mem_filter.mpr ⟨e,by omega⟩)
    omega
  obtain ⟨t,jt,az,by'⟩ : ∃ t ∈ S, A t z ∧ ¬A t y := by
    by_contra! c
    exact n z r y i adj c
  have sub : (ins S A y).erase z ⊆ (ins S A z).erase t := by
    intro l hl
    obtain ⟨ne,hb⟩ := mem_erase.mp hl
    obtain ⟨hl,bl⟩ := mem_filter.mp hb
    have c := precede h r i adj hl ne (by intro e; rw [e] at bl;exact h.loop _ i bl)
    exact mem_erase.mpr ⟨by rintro rfl;exact by' bl,
      mem_filter.mpr ⟨hl,(h.arc l hl z r y i (by unfold circ at *;omega) bl).1⟩⟩
  have w := card_le_card sub
  rw [card_erase_of_mem (show t ∈ ins S A z from mem_filter.mpr ⟨jt,az⟩)] at w
  have : (ins S A y).card ≤ ((ins S A y).erase z).card + 1 := by
    by_cases e : z ∈ ins S A y
    · rw [card_erase_of_mem e];omega
    rw [erase_eq_of_notMem e];omega
  have := card_pos.mpr (show (ins S A z).Nonempty from ⟨_,mem_filter.mpr ⟨jt,az⟩⟩)
  have := l y i
  omega


lemma gap (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S) (adj : Adj S p x y)
    (n : ¬A x y) (pos : ∀ z ∈ S, 0 ≤ w z) : OK S p A w := by
  obtain ⟨q,u,l⟩ := first h y j
  have v := h.change u
  have r (z) (k : z ∈ S) : q z ≤ q x := by
    by_cases m : z = x
    · rw [m]
    by_cases b : z = y
    · rw [b];exact l x i
    have t := (u.2 x i y j z k).mp (precede h i j adj k m b)
    have := l x i;have := l z k;unfold circ at t;omega
  have a (z) (k : z ∈ S) (t) (m : t ∈ S) (e : A z t) : q z < q t := by
    by_contra! f
    have o : q t < q z := lt_of_le_of_ne f (fun g => h.loop _ k (by rwa [u.1 m k g] at e))
    have d : A x t := by
      by_cases b : x = z
      · rwa [b]
      have := lt_of_le_of_ne (r z k) (fun g => b (u.1 i k g.symm))
      exact (v.arc z k x i t m (by unfold circ;omega) e).2
    apply n
    by_cases b : y = t
    · rwa [b]
    have := lt_of_le_of_ne (l t m) (fun g => b (u.1 j m g))
    have := r z k
    exact (v.arc x i y j t m (by unfold circ;omega) d).1
  refine ⟨q,u,?_⟩
  have d : bound S w = ∑ z ∈ S, ∑ t ∈ S, if z=t then 0 else w z*w t := by
    unfold bound mass
    rw [sq,sum_mul]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z k
    rw [mul_sum,← add_sum_erase S _ k,← add_sum_erase S (fun t => if z=t then 0 else w z*w t) k]
    simp only [↓reduceIte,zero_add]
    rw [show ∑ t ∈ S.erase z, (if z=t then (0:ℤ) else w z*w t) =
        ∑ t ∈ S.erase z,w z*w t by
      apply sum_congr rfl;intro t m;rw [ite_eq_right (mem_erase.mp m).1.symm]]
    ring
  have rev : cost S q A w = ∑ z ∈ S, ∑ t ∈ S, w t*w z*fee q A t z := sum_comm
  rw [d,two_mul,rev];nth_rw 1 [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z k
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t m
  by_cases b : z = t
  · subst z;simp [fee,h.loop _ m]
  rw [ite_eq_right b,mul_comm (w t)]
  by_cases e : A z t
  · simp [fee,e,h.asym z k t m e,(a z k t m e).not_gt]
  by_cases g : A t z
  · simp [fee,e,g,(a t m z k g).not_gt]
  simpa [fee,e,g] using mul_nonneg (pos z k) (pos t m)


def flow (X Y : Finset V) (A : Rel V) (w : V → ℤ) :=
  ∑ x ∈ X, ∑ y ∈ Y, if A x y then w x*w y else 0
def Optimal (S : Finset V) (p : V → ℤ) (A : Rel V) (w : V → ℤ) :=
  ∀ q, Same S p q → cost S p A w ≤ cost S q A w
lemma optimal_cut (h : Valid S p A) (o : Optimal S p A w) (a : ℤ) :
    flow (S.filter fun z => a < p z) (S.filter fun z => p z ≤ a) A w ≤
    flow (S.filter fun z => p z ≤ a) (S.filter fun z => a < p z) A w := by
  obtain ⟨q,u,t⟩ := rotate h a
  have d : cost S q A w - cost S p A w =
      2*flow (S.filter fun z => p z ≤ a) (S.filter fun z => a < p z) A w -
      2*flow (S.filter fun z => a < p z) (S.filter fun z => p z ≤ a) A w := by
    unfold cost flow
    simp only [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x i
    have e (b : Prop) [Decidable b] (f : V → ℤ) :
        (if b then ∑ y ∈ S, f y else 0) = ∑ y ∈ S, if b then f y else 0 := by
      split <;> simp_all only [sum_const_zero]
    simp only [e,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro y j
    by_cases b : A x y
    · have := t y j x i
      simp only [fee,b,↓reduceIte]
      rcases le_or_gt (p x) a with lx|lx <;> rcases le_or_gt (p y) a with ly|ly
      · simp [lx,not_lt_of_ge lx,not_lt_of_ge ly,show q y < q x ↔ p y < p x by omega]
      · simp [lx,ly,not_lt_of_ge lx,show q y < q x by omega,show ¬p y < p x by omega];ring
      · simp [lx,ly,not_le_of_gt lx,show ¬q y < q x by omega,show p y < p x by omega];ring
      simp [lx,not_le_of_gt lx,not_le_of_gt ly,show q y < q x ↔ p y < p x by omega]
    simp [fee,b]
  linarith [o q u]

lemma flow_lim {X Y U : Finset V} (x : X ⊆ S) (_y : Y ⊆ S) (p : ∀ z ∈ S, 0 ≤ w z)
    (e : ∀ z ∈ X, ∀ t ∈ Y, A z t → t ∈ U) (u : U ⊆ S) :
    flow X Y A w ≤ mass X w * mass U w := by
  unfold mass flow
  rw [sum_mul]
  apply sum_le_sum
  intro z i
  rw [mul_sum,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t j
    exact e z i t (mem_filter.mp j).1 (mem_filter.mp j).2
  exact fun t j _ => mul_nonneg (p _ (x i)) (p _ (u j))
lemma flow_min {X Y T : Finset V} (x : X ⊆ S) (y : Y ⊆ S) (p : ∀ z ∈ S, 0 ≤ w z)
    (e : ∀ z ∈ T, ∀ t ∈ Y, A z t) (u : T ⊆ X) :
    mass T w * mass Y w ≤ flow X Y A w := by
  unfold mass flow
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun z => ∑ t ∈ Y, if A z t then w z*w t else 0) u ?_)
  · apply sum_le_sum
    intro z i
    rw [mul_sum]
    apply sum_le_sum
    intro t j
    rw [ite_eq_left (e z i t j)]
  intro z i _
  apply sum_nonneg
  intro t j
  split
  · exact mul_nonneg (p _ (x i)) (p _ (y j))
  exact le_rfl
lemma flow_flip (X Y : Finset V) (A : Rel V) (w : V → ℤ) :
    flow X Y A w = flow Y X (flip A) w := by
  unfold flow
  rw [sum_comm]
  simp only [flip,mul_comm]
  rfl


def pre (S : Finset V) (p : V → ℤ) (y : V) := S.filter fun z => p z ≤ p y
def suf (S : Finset V) (p : V → ℤ) (x : V) := S.filter fun z => p x ≤ p z
lemma sides (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S) (l : p y < p x) (a : A x y) :
    ∀ z ∈ suf S p x, ∀ t ∈ pre S p y, A z t := by
  intro z u t v
  obtain ⟨k,b⟩ := mem_filter.mp u
  obtain ⟨m,c⟩ := mem_filter.mp v
  have e : A z y := by
    rcases b.eq_or_lt with r|r
    · rwa [← h.inj i k r]
    exact (h.arc x i z k y j (by unfold circ;omega) a).2
  rcases c.eq_or_lt with r|r
  · rwa [h.inj m j r]
  exact (h.arc z k t m y j (by unfold circ;omega) e).1

lemma sides_weight (h : Valid S p A) (o : Optimal S p A w) (pos : ∀ z ∈ S, 0 < w z)
    {x y} (i : x ∈ S) (j : y ∈ S) (l : p y < p x) (a : A x y) :
    mass (suf S p x) w ≤ mass (outs S A y) w ∧ mass (pre S p y) w ≤ mass (ins S A x) w := by
  have u : pre S p y ⊆ S := filter_subset _ _
  have v : suf S p x ⊆ S := filter_subset _ _
  have n := fun z (m : z ∈ S) => (pos z m).le
  have e := sides h i j l a
  constructor
  · let U := S.filter fun z => p y < p z
    have f : suf S p x ⊆ U := fun z b =>
      mem_filter.mpr ⟨v b,l.trans_le (mem_filter.mp b).2⟩
    have g : flow U (pre S p y) A w ≤ flow (pre S p y) U A w := optimal_cut h o (p y)
    have d := flow_min (filter_subset _ _) u n e f
    have b : 0 < mass (pre S p y) w := sum_pos (fun z k => pos _ (u k))
      ⟨y,mem_filter.mpr ⟨j,le_rfl⟩⟩
    apply le_of_mul_le_mul_left _ b
    rw [mul_comm]
    apply d.trans (g.trans _)
    apply flow_lim u (filter_subset _ _) n _ (filter_subset _ _)
    intro z k t m b
    refine mem_filter.mpr ⟨(mem_filter.mp m).1,?_⟩
    rcases (mem_filter.mp k).2.eq_or_lt with r|r
    · rwa [← h.inj (u k) j r]
    exact (h.arc z (u k) y j t (mem_filter.mp m).1 (Or.inl ⟨r,(mem_filter.mp m).2⟩) b).2
  let U := S.filter fun z => p z < p x
  have f : pre S p y ⊆ U := fun z b =>
    mem_filter.mpr ⟨u b,lt_of_le_of_lt (mem_filter.mp b).2 l⟩
  have g : flow (suf S p x) U A w ≤ flow U (suf S p x) A w := by
    simpa only [Int.le_sub_one_iff,Int.sub_one_lt_iff,U,suf] using optimal_cut h o (p x-1)
  rw [flow_flip (suf S p x) U A,flow_flip U (suf S p x) A] at g
  have d := flow_min (A:=flip A) (filter_subset _ _) v n (fun t m z k => e z k t m) f
  have b : 0 < mass (suf S p x) w := sum_pos (fun z k => pos _ (v k))
    ⟨x,mem_filter.mpr ⟨i,le_rfl⟩⟩
  apply le_of_mul_le_mul_left _ b
  rw [mul_comm]
  apply d.trans (g.trans _)
  apply flow_lim v (filter_subset _ _) n _ (filter_subset _ _)
  intro z k t m b
  refine mem_filter.mpr ⟨(mem_filter.mp m).1,?_⟩
  rcases (mem_filter.mp k).2.eq_or_lt with r|r
  · rw [h.inj i (v k) r];exact b
  exact (h.arc t (mem_filter.mp m).1 x i z (v k) (Or.inl ⟨(mem_filter.mp m).2,r⟩) b).1


lemma mid (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S) (l : p y < p x) (a : A x y)
    (n : ∀ z ∈ S, 0 ≤ w z) :
    mass (pre S p y) w + mass (suf S p x) w + (mass (ins S A x) w + mass (outs S A y) w) ≤ mass S w := by
  have p1 : Disjoint (pre S p y) (suf S p x) :=
    disjoint_left.mpr fun z e f => l.not_ge ((mem_filter.mp f).2.trans (mem_filter.mp e).2)
  have p2 : Disjoint (ins S A x) (outs S A y) := disjoint_left.mpr fun z e f =>
    h.tri x i y j z (mem_filter.mp e).1 a (mem_filter.mp f).2 (mem_filter.mp e).2
  have p3 : Disjoint (pre S p y ∪ suf S p x) (ins S A x ∪ outs S A y) := by
    apply disjoint_left.mpr
    intro z e f
    have xy := h.asym x i y j a
    rcases mem_union.mp e with e|e <;> obtain ⟨k,u⟩ := mem_filter.mp e
    · rcases mem_union.mp f with b|b
      · exact h.asym x i z k (sides h i j l a x (mem_filter.mpr ⟨i,le_rfl⟩) z e) (mem_filter.mp b).2
      rcases u.eq_or_lt with v|v
      · exact h.loop _ j (by have := (mem_filter.mp b).2;rwa [h.inj k j v] at this)
      exact xy (h.arc y j x i z k (by unfold circ;omega) (mem_filter.mp b).2).1
    rcases mem_union.mp f with b|b
    · rcases u.eq_or_lt with v|v
      · exact h.loop _ i (by have := (mem_filter.mp b).2;rwa [← h.inj i k v] at this)
      exact xy (h.arc z k y j x i (by unfold circ;omega) (mem_filter.mp b).2).2
    exact h.asym z k y j (sides h i j l a z e y (mem_filter.mpr ⟨j,le_rfl⟩)) (mem_filter.mp b).2
  unfold mass
  rw [← sum_union p1,← sum_union p2,← sum_union p3]
  apply sum_le_sum_of_subset_of_nonneg _ (fun z k _ => n z k)
  exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (union_subset (filter_subset _ _) (filter_subset _ _))

lemma pre_strict {x y} (_i : x ∈ S) (l : p x < p y) (j : y ∈ S) :
    (pre S p x).card < (pre S p y).card := by
  apply card_lt_card
  refine ⟨fun z m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans l.le⟩,?_⟩
  exact fun g => l.not_ge (mem_filter.mp (g (mem_filter.mpr ⟨j,le_rfl⟩))).2

lemma revcard {x} (h : Valid S p A) (i : x ∈ S) :
    (pre S p x).card + (suf S p x).card = S.card + 1 := by
  have d := card_union_add_card_inter (pre S p x) (suf S p x)
  have u : pre S p x ∪ suf S p x = S := by
    ext z;simp only [pre,suf,mem_union,mem_filter];have := le_total (p z) (p x);tauto
  have r : pre S p x ∩ suf S p x = {x} := by
    ext z
    simp only [pre,suf,mem_inter,mem_filter,mem_singleton]
    exact ⟨fun e => h.inj e.1.1 i (le_antisymm e.1.2 e.2.2),by rintro rfl;exact ⟨⟨i,le_rfl⟩,i,le_rfl⟩⟩
  rwa [u,r,card_singleton,eq_comm] at d


def rk (S : Finset V) (p : V → ℤ) (z : V) := (pre S p z).card
def rr (S : Finset V) (p : V → ℤ) (z : V) := (suf S p z).card
lemma rm (h : Valid S p A) {x} (i : x ∈ S) :
    1 ≤ rk S p x ∧ rk S p x ≤ S.card ∧ 1 ≤ rr S p x ∧ rk S p x + rr S p x = S.card+1 :=
  ⟨card_pos.mpr ⟨_,mem_filter.mpr ⟨i,le_rfl⟩⟩,card_le_card (filter_subset _ _),
   card_pos.mpr ⟨_,mem_filter.mpr ⟨i,le_rfl⟩⟩,revcard h i⟩
lemma rle (h : Valid S p A) {x y} (i : x ∈ S) (j : y ∈ S) :
    rk S p x ≤ rk S p y ↔ p x ≤ p y := by
  constructor
  · exact fun u => le_of_not_gt fun v => (pre_strict j v i).not_ge u
  intro e
  rcases e.eq_or_lt with t|t
  · rw [h.inj i j t]
  exact (pre_strict i t j).le
lemma rimage (h : Valid S p A) :
    S.image (rk S p) = Icc 1 S.card ∧ Set.InjOn (rk S p) (S : Set V) := by
  have d : Set.InjOn (rk S p) (S : Set V) := fun x i y j e =>
    h.inj i j (le_antisymm ((rle h i j).mp e.le) ((rle h j i).mp e.ge))
  refine ⟨eq_of_subset_of_card_le ?_ ?_,d⟩
  · intro a ha
    obtain ⟨x,i,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨(rm h i).1,(rm h i).2.1⟩
  rw [card_image_of_injOn d,Nat.card_Icc];omega

variable {t : ℕ}
def Reg (S : Finset V) (A : Rel V) (t : ℕ) := ∀ x ∈ S, (ins S A x).card = t
lemma cap (h : Valid S p A) (g : Reg S A t) {x} (i : x ∈ S) : t < S.card := by
  rw [← g x i]
  exact card_lt_card ⟨filter_subset _ _,fun r => h.loop x i (mem_filter.mp (r i)).2⟩

lemma back (h : Valid S p A) (g : Reg S A t) {x y} (i : x ∈ S) (j : y ∈ S) :
    A x y ∧ p y < p x ↔ rr S p x + rk S p y ≤ t+1 := by
  have m := rm h i
  have n := rm h j
  have b := cap h g i
  have w := rle h i j
  by_cases e : p y < p x
  · let P := (pre S p y).erase y
    let T := suf S p x
    have l : y ∈ pre S p y := mem_filter.mpr ⟨j,le_rfl⟩
    have c : P.card + 1 = rk S p y := card_erase_add_one l
    have d : Disjoint P T := disjoint_left.mpr fun z a b =>
      e.not_ge ((mem_filter.mp b).2.trans (mem_filter.mp (mem_erase.mp a).2).2)
    have u : (P ∪ T).card = P.card + rr S p x := card_union_of_disjoint d
    have r := g y j
    constructor
    · rintro ⟨a,_⟩
      have v : P ∪ T ⊆ ins S A y := by
        intro z f
        rcases mem_union.mp f with f|f
        · obtain ⟨k,m⟩ := mem_erase.mp f
          obtain ⟨o,v⟩ := mem_filter.mp m
          have := lt_of_le_of_ne v (fun t => k (h.inj o j t))
          exact mem_filter.mpr ⟨o,(h.arc x i z o y j (by unfold circ;omega) a).2⟩
        exact mem_filter.mpr ⟨(mem_filter.mp f).1,sides h i j e a _ f _ l⟩
      have := card_le_card v;omega
    intro z
    refine ⟨?_,e⟩
    by_contra a
    have f : ins S A y ⊂ P ∪ T := by
      constructor
      · intro v k
        obtain ⟨o,l⟩ := mem_filter.mp k
        by_cases d : p v ≤ p y
        · exact mem_union_left _ (mem_erase.mpr ⟨by intro eq;rw [eq] at l;exact h.loop _ j l,
            mem_filter.mpr ⟨o,d⟩⟩)
        apply mem_union_right
        apply mem_filter.mpr
        exact ⟨o,le_of_not_gt fun r => a (h.arc v o x i y j (by unfold circ;omega) l).2⟩
      intro f
      exact a (mem_filter.mp (f (mem_union_right _ (mem_filter.mpr ⟨i,le_rfl⟩)))).2
    have := card_lt_card f;omega
  omega


lemma outset (h : Valid S p A) (g : Reg S A t) {x} (i : x ∈ S) :
    (outs S A x).card = t := by
  obtain ⟨q,v,r⟩ := rotate h (p x)
  have k := h.change v
  have e (y) (j : y ∈ S) (n : y ≠ x) : q y < q x := by
    have w : p y ≠ p x := fun z => n (h.inj j i z)
    rw [r y j x i];omega
  have c : rr S q x = 1 := by
    have : suf S q x = {x} := by
      ext y
      simp only [suf,mem_filter,mem_singleton]
      exact ⟨fun u => by_contra fun n => (e y u.1 n).not_ge u.2,
        by rintro rfl;exact ⟨i,le_rfl⟩⟩
    rw [rr,this,card_singleton]
  have f : (outs S A x).image (rk S q) = Icc 1 t := by
    ext a
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨j,d⟩ := mem_filter.mp m
      have ne : y ≠ x := by intro z;rw [z] at d;exact h.loop _ i d
      have := (back k g i j).mp ⟨d,e y j ne⟩
      exact ⟨(rm k j).1,by omega⟩
    rintro ⟨a1,a2⟩
    have l : a ∈ S.image (rk S q) := (rimage k).1 ▸ mem_Icc.mpr ⟨a1,a2.trans (cap h g i).le⟩
    obtain ⟨z,j,rfl⟩ := mem_image.mp l
    exact ⟨z,mem_filter.mpr ⟨j,((back k g i j).mpr (by omega)).1⟩,rfl⟩
  have d : Set.InjOn (rk S q) (outs S A x : Set V) :=
    (rimage k).2.mono (show (↑(outs S A x) : Set V) ⊆ ↑S from fun _ j => (mem_filter.mp j).1)
  rw [← card_image_of_injOn d,f,Nat.card_Icc];omega

lemma boundary (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S)
    {b : ℕ} (hb : b ∈ Icc 1 t) :
    ∃ x ∈ S, ∃ y ∈ S, rr S p x = b ∧ rk S p y = t+1-b ∧ A x y ∧ p y < p x := by
  obtain ⟨u,v⟩ := mem_Icc.mp hb
  have := cap h g i
  have d (k : ℕ) (l : 1 ≤ k) (e : k ≤ S.card) : ∃ z ∈ S, rk S p z = k :=
    mem_image.mp (by rw [(rimage h).1];exact mem_Icc.mpr ⟨l,e⟩)
  obtain ⟨x,j,r⟩ := d (S.card+1-b) (by omega) (by omega)
  obtain ⟨y,k,s⟩ := d (t+1-b) (by omega) (by omega)
  have := rm h j
  exact ⟨x,j,y,k,by omega,s,(back h g j k).mpr (by omega)⟩

lemma third (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S) : 3*t+1 ≤ S.card := by
  by_cases e : t = 0
  · have := cap h g i;omega
  obtain ⟨x,j,y,k,m,n,b,l⟩ := boundary h g i (b:=1) (mem_Icc.mpr (by omega))
  have c := mid (w:=fun _ => 1) h j k l b (by intros;decide)
  simp only [mass,sum_const,nsmul_eq_mul,mul_one,outset h g k,g x j] at c
  unfold rr at m;unfold rk at n
  omega


def linear (S : Finset V) (p : V → ℤ) (A : Rel V) (w : V → ℤ) :=
  ∑ x ∈ S, ∑ y ∈ S, (w x+w y)*fee p A x y
def edge (S : Finset V) (p : V → ℤ) (w : V → ℤ) (t b : ℕ) :=
  mass (S.filter fun z => rr S p z ≤ b) w + mass (S.filter fun z => rk S p z ≤ t+1-b) w

lemma line (h : Valid S p A) (g : Reg S A t) :
    linear S p A w = 2*t*mass S w + 2*∑ b ∈ Icc 1 t, edge S p w t b := by
  have in1 (x) (i : x ∈ S) :
      ∑ y ∈ S, fee p A x y = (t:ℤ) + 2 * ((Icc 1 t).filter fun b => rr S p x ≤ b).card := by
    have l : (S.filter (fun y => A x y ∧ p y < p x)).image (rk S p) = Icc 1 (t+1-rr S p x) := by
      ext a
      rw [mem_Icc,mem_image]
      constructor
      · rintro ⟨y,m,rfl⟩
        obtain ⟨j,u⟩ := mem_filter.mp m
        have := (back h g i j).mp u
        exact ⟨(rm h j).1,by omega⟩
      rintro ⟨u,v⟩
      have := cap h g i
      obtain ⟨y,j,rfl⟩ := mem_image.mp (show a ∈ S.image (rk S p) by
        rw [(rimage h).1];exact mem_Icc.mpr (by omega))
      exact ⟨y,mem_filter.mpr ⟨j,(back h g i j).mpr (by omega)⟩,rfl⟩
    have e : ((Icc 1 t).filter fun b => rr S p x ≤ b) = Icc (rr S p x) t := by
      ext z;simp only [mem_filter,mem_Icc];have := rm h i;omega
    have z := congrArg card l
    rw [card_image_of_injOn ((rimage h).2.mono (by exact fun _ k => (mem_filter.mp k).1)),Nat.card_Icc] at z
    rw [e,Nat.card_Icc]
    have d : ∑ y ∈ S, fee p A x y =
        ((outs S A x).card : ℤ) + 2*((S.filter fun y => A x y ∧ p y < p x).card : ℤ) := by
      simp only [outs,← sum_boole,mul_sum,← sum_add_distrib]
      apply sum_congr rfl;intro y j;unfold fee;split_ifs <;> norm_num <;> tauto
    rw [d,outset h g i];omega
  have in2 (y) (j : y ∈ S) :
      ∑ x ∈ S, fee p A x y = (t:ℤ) + 2 * ((Icc 1 t).filter fun b => rk S p y ≤ t+1-b).card := by
    have l : (S.filter (fun x => A x y ∧ p y < p x)).image (rk S p) =
        Icc (S.card+rk S p y-t) S.card := by
      ext a
      rw [mem_Icc,mem_image]
      constructor
      · rintro ⟨x,m,rfl⟩
        obtain ⟨i,u⟩ := mem_filter.mp m
        have := (back h g i j).mp u
        have := rm h i
        omega
      rintro ⟨u,v⟩
      have := cap h g j
      obtain ⟨x,i,rfl⟩ := mem_image.mp (show a ∈ S.image (rk S p) by
        rw [(rimage h).1];exact mem_Icc.mpr (by omega))
      have := rm h i
      exact ⟨x,mem_filter.mpr ⟨i,(back h g i j).mpr (by omega)⟩,rfl⟩
    have e : ((Icc 1 t).filter fun b => rk S p y ≤ t+1-b) = Icc 1 (t+1-rk S p y) := by
      ext z;simp only [mem_filter,mem_Icc];have := rm h j;omega
    have z := congrArg card l
    rw [card_image_of_injOn ((rimage h).2.mono (by exact fun _ k => (mem_filter.mp k).1)),Nat.card_Icc] at z
    have d : ∑ x ∈ S, fee p A x y =
        ((ins S A y).card : ℤ) + 2*((S.filter fun x => A x y ∧ p y < p x).card : ℤ) := by
      simp only [ins,← sum_boole,mul_sum,← sum_add_distrib]
      apply sum_congr rfl;intro x i;unfold fee;split_ifs <;> norm_num <;> tauto
    rw [d,g y j,e,Nat.card_Icc];have := cap h g j;omega
  unfold linear mass edge
  simp only [add_mul,sum_add_distrib]
  rw [sum_comm (s:=S) (t:=S) (f:=fun x y => w y * fee p A x y)]
  simp only [mass,sum_filter]
  rw [sum_comm (s:=Icc 1 t),sum_comm (s:=Icc 1 t)]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib (s:=Icc 1 t),in1 x i,in2 x i]
  simp only [← sum_filter,sum_const,nsmul_eq_mul]
  ring


lemma line_bound (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S)
    (pos : ∀ x ∈ S, 0 ≤ w x)
    (ok : ∀ x ∈ S, ∀ y ∈ S, p y < p x → A x y →
      2*(mass (suf S p x) w + mass (pre S p y) w) ≤ mass S w) :
    linear S p A w ≤ ((S.card:ℤ)-1)*mass S w := by
  rw [line h g]
  have e : 2 * ∑ b ∈ Icc 1 t, edge S p w t b ≤ (t:ℤ)*mass S w := by
    rw [mul_sum,show (t:ℤ)*mass S w = ∑ _ ∈ Icc 1 t, mass S w by simp [Nat.card_Icc]]
    apply sum_le_sum
    intro b m
    obtain ⟨x,j,y,k,r,s,d,l⟩ := boundary h g i m
    have u : S.filter (fun z => rr S p z ≤ b) = suf S p x := by
      ext z
      simp only [suf,mem_filter]
      by_cases c : z ∈ S
      · have := rm h c;have := rm h j;have := rle h j c;simp only [c,true_and];omega
      simp [c]
    have v : S.filter (fun z => rk S p z ≤ t+1-b) = pre S p y := by
      ext z
      simp only [pre,mem_filter]
      by_cases c : z ∈ S
      · rw [← s,rle h c k]
      simp [c]
    rw [edge,u,v]
    exact ok x j y k l d
  have n : 3*(t:ℤ) ≤ S.card - (1:ℤ) := by have := third h g i;omega
  linarith [mul_le_mul_of_nonneg_right n (show 0 ≤ mass S w from sum_nonneg pos)]

lemma ones (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S) :
    2*cost S p A (fun _ => 1) ≤ ((S.card:ℤ)-1)*S.card := by
  have e : linear S p A (fun _ => 1) ≤ ((S.card:ℤ)-1)*mass S (fun _ => 1) := by
    apply line_bound h g i (fun _ _ => by decide)
    intro x j y k l d
    have z := (back h g j k).mp ⟨d,l⟩
    unfold rr rk at z
    have := third h g i
    simp only [mass,sum_const,nsmul_eq_mul,mul_one]
    by_cases b : t=0
    · have := rm h j;have := rm h k
      unfold rk rr at *
      omega
    omega
  simpa only [cost,linear,mass,sum_const,nsmul_eq_mul,one_mul,mul_one,one_add_one_eq_two,mul_sum] using e

lemma expCost (b c : ℤ) :
    cost S p A (fun z => b*w z+c) =
      b^2*cost S p A w + b*c*linear S p A w + c^2*cost S p A (fun _ => 1) := by
  unfold linear cost
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x i
  apply sum_congr rfl
  intro y j;ring
lemma expBound (c : ℤ) : bound S (fun z => w z+c) =
    bound S w + 2*c*((S.card:ℤ)-1)*mass S w + c^2*((S.card:ℤ)-1)*S.card := by
  unfold bound mass
  simp only [add_sq,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring


lemma fee_pos (x y : V) : 0 ≤ fee p A x y := by unfold fee;split_ifs <;> decide
lemma cost_pos (u : ∀ z ∈ S, 0 ≤ w z) : 0 ≤ cost S p A w :=
  sum_nonneg fun x i => sum_nonneg fun y j =>
    mul_nonneg (mul_nonneg (u x i) (u y j)) (fee_pos _ _)
lemma lin_pos (u : ∀ z ∈ S, 0 ≤ w z) : 0 ≤ linear S p A w :=
  sum_nonneg fun x i => sum_nonneg fun y j =>
    mul_nonneg (add_nonneg (u x i) (u y j)) (fee_pos _ _)

lemma opt (h : Valid S p A) (u : ∀ z ∈ S, 0 ≤ w z) :
    ∃ q, Same S p q ∧ Optimal S q A w := by
  have e : ∃ n : ℕ, ∃ q, Same S p q ∧ cost S q A w = (n:ℤ) :=
    ⟨_,p,same_refl h,(Int.toNat_of_nonneg (cost_pos u)).symm⟩
  obtain ⟨q,v,r⟩ := Nat.find_spec e
  refine ⟨q,v,fun t s => ?_⟩
  have d := Nat.find_min' e ⟨t,v.trans s,(Int.toNat_of_nonneg (cost_pos u)).symm⟩
  have : 0 ≤ cost S t A w := cost_pos u
  omega

lemma pert (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S)
    (u : ∀ z ∈ S, 0 ≤ w z) (good : 2*cost S p A w ≤ bound S w) :
    ∃ q, Same S p q ∧ 2*cost S q A w ≤ bound S w ∧
    linear S q A w ≤ ((S.card:ℤ)-1)*mass S w := by
  let L := linear S p A w
  let B := cost S p A (fun _ => 1)
  have lp : 0 ≤ L := lin_pos u
  have bp : 0 ≤ B := cost_pos (fun _ _ => by decide)
  let K : ℤ := S.card + L + B + 1
  have kp : 0 < K := by unfold K;omega
  have kn : (S.card:ℤ) < K := by unfold K;omega
  have kk : K*L+B < K^2 := by
    have e : L+B < K := by unfold K;omega
    nlinarith
  let W := fun x => K*w x+1
  have uw (x) (j : x ∈ S) : 0 < W x := by
    unfold W;have := mul_nonneg kp.le (u _ j);omega
  obtain ⟨q,v,o⟩ := opt h (w:=W) (fun x j => (uw x j).le)
  have r := h.change v
  refine ⟨q,v,?_,?_⟩
  · have l := o p ⟨h.inj,fun x j y k z m => (v.2 x j y k z m).symm⟩
    unfold W at l
    rw [expCost,expCost] at l
    have j : 0 ≤ linear S q A w := lin_pos u
    have m : 0 ≤ cost S q A (fun _ => 1) := cost_pos (fun _ _ => by decide)
    have e : cost S q A w ≤ cost S p A w := by
      by_contra! d
      have z := mul_le_mul_of_nonneg_left (show cost S p A w + 1 ≤ cost S q A w by omega) (sq_nonneg K)
      unfold L B at kk
      linarith [mul_nonneg kp.le j]
    omega
  apply line_bound r g i u
  intro x j y k l d
  obtain ⟨s,t'⟩ := sides_weight r o uw j k l d
  have z := mid r j k l d (w:=W) (fun x i => (uw x i).le)
  have v : 2*(mass (suf S q x) W + mass (pre S q y) W) ≤ mass S W := by linarith
  have f (T : Finset V) : mass T W = K*mass T w + T.card := by
    simp [mass,W,sum_add_distrib,mul_sum]
  rw [f,f,f] at v
  by_contra! e
  have c := mul_le_mul_of_nonneg_left
    (show mass S w + 1 ≤ 2*(mass (suf S q x) w + mass (pre S q y) w) by omega) kp.le
  linarith [Int.natCast_nonneg (suf S q x).card,Int.natCast_nonneg (pre S q y).card]


lemma addConst (h : Valid S p A) (g : Reg S A t) {a} (i : a ∈ S)
    (u : ∀ z ∈ S, 0 ≤ w z) (o : OK S p A w) {c : ℤ} (e : 0 ≤ c) :
    OK S p A (fun z => w z+c) := by
  obtain ⟨q,v,z⟩ := o
  obtain ⟨r,s,b,d⟩ := pert (h.change v) g i u z
  refine ⟨r,v.trans s,?_⟩
  have f := ones (h.change (v.trans s)) g i
  rw [expBound,show cost S r A (fun z => w z+c) = cost S r A (fun z => 1*w z+c) by simp,expCost]
  linarith [mul_le_mul_of_nonneg_left d e,mul_le_mul_of_nonneg_left f (sq_nonneg c)]

lemma main (h : Valid S p A) (u : ∀ x ∈ S, 0 ≤ w x) : OK S p A w := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases e : S.Nonempty
    · by_cases n : ∀ x ∈ S, ∀ y ∈ S, Adj S p x y → (∀ z ∈ S, A z x → A z y) → False
      · obtain ⟨a,i,m⟩ := exists_min_image S (fun x => (ins S A x).card) e
        have g := regular h n i m
        obtain ⟨b,j,l⟩ := exists_min_image S w e
        let W := fun x => w x - w b
        have p : ∀ x ∈ S, 0 ≤ W x := fun x k => sub_nonneg.mpr (l x k)
        have o := ih (S.erase b) (erase_ssubset j) (h.sub (erase_subset _ _))
          (w:=W) (fun z k => p z (mem_erase.mp k).2)
        have r := erase_ok h j (show W b = 0 by simp [W]) o
        simpa [W] using addConst h (t:=(ins S A a).card) g i p r (u b j)
      push Not at n
      obtain ⟨x,i,y,j,a,s⟩ := n
      by_cases xy : A x y
      · apply contract h i j a xy s.1 u
        apply ih _ (erase_ssubset i) (h.sub (erase_subset _ _))
        intro z k
        unfold combo
        apply add_nonneg (u z (mem_erase.mp k).2)
        split
        · exact u x i
        exact le_rfl
      exact gap h i j a xy u
    refine ⟨p,same_refl h,?_⟩
    rw [not_nonempty_iff_eq_empty.mp e]
    simp [cost,bound,mass]


variable [Fintype V]
lemma finalBound (h : Valid univ p A)
    (u : 2*cost univ p A (fun _ => 1) ≤ bound univ (fun _ : V => 1)) :
    4*(univ.filter fun z : V × V => A z.1 z.2 ∧ p z.2 < p z.1).card ≤
    (univ.filter fun z : V × V => z.1 ≠ z.2 ∧ ¬A z.1 z.2 ∧ ¬A z.2 z.1).card := by
  let arc := fun x y => if A x y then (1:ℤ) else 0
  let rev := fun x y => if A x y ∧ p y < p x then (1:ℤ) else 0
  let non := fun x y => if x ≠ y ∧ ¬A x y ∧ ¬A y x then (1:ℤ) else 0
  have c : cost univ p A (fun _ => 1) =
      (∑ x, ∑ y, arc x y) + 2*∑ x, ∑ y, rev x y := by
    unfold cost
    simp only [mul_sum,← sum_add_distrib,one_mul]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro y _
    by_cases g : A x y
    · by_cases e : p y < p x <;> norm_num [fee,arc,rev,e,g]
    simp [fee,arc,rev,g]
  have d : bound univ (fun _ : V => 1) =
      (∑ x, ∑ y, arc x y) + (∑ y, ∑ x, arc x y) + ∑ x, ∑ y, non x y := by
    have l : bound univ (fun _ : V => 1) = ∑ x : V, ∑ y : V, if x = y then 0 else (1:ℤ) := by
      have e (x y : V) : (if x=y then 0 else (1:ℤ)) = 1 - (if x=y then 1 else 0) := by split <;> norm_num
      simp [e,bound,mass,sum_sub_distrib];ring
    rw [l]
    simp only [← sum_add_distrib]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro y _
    by_cases g : x = y
    · subst x;simp [non,arc,h.loop _ (mem_univ _)]
    by_cases a : A x y
    · simp [non,arc,g,a,h.asym x (mem_univ _) y (mem_univ _) a]
    by_cases b : A y x <;> simp [non,arc,g,a,b]
  rw [sum_comm (f:=fun y x => arc x y)] at d
  have e : 4*(∑ x, ∑ y, rev x y) ≤ ∑ x, ∑ y, non x y := by linarith
  have z : 4*((univ.filter fun z : V × V => A z.1 z.2 ∧ p z.2 < p z.1).card:ℤ) ≤
      ((univ.filter fun z : V × V => z.1 ≠ z.2 ∧ ¬A z.1 z.2 ∧ ¬A z.2 z.1).card:ℤ) := by
    rw [← sum_boole,← sum_boole,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact e
  exact_mod_cast z
end RingCut
end
open Finset


theorem Conjectures.CaccettaHaggkvist.CssCircularIntervalHalfBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A =>
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
      F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let CircOrder : ℕ → ℕ → ℕ → Prop := fun i j k =>
      (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
    let CircularInt : Rel → Prop := fun A =>
      ∃ e : V ≃ Fin (Fintype.card V), ∀ u v w : V,
        CircOrder (e u).val (e v).val (e w).val → A u w → A u v ∧ A v w
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → CircularInt A →
      ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A) := by
  classical
  intro V _ _
  dsimp only
  intro A h two three ci
  obtain ⟨e,v⟩ := ci
  let p := fun x => ((e x).val:ℤ)
  have g : RingCut.Valid Finset.univ p A := by
    refine ⟨fun x _ y _ t => e.injective (Fin.ext (by unfold p at t;exact_mod_cast t)),fun x _ => h x,?_,?_,?_⟩
    · intro x _ y _ a b
      have ne : x ≠ y := by rintro rfl;exact h _ a
      apply two
      refine ⟨![x,y],?_,?_⟩
      · intro i j;fin_cases i <;> fin_cases j <;> simp [ne,ne.symm]
      intro i;fin_cases i
      · exact a
      exact b
    · intro x _ y _ z _ a b c
      have l : x ≠ y := by rintro rfl;exact h _ a
      have m : y ≠ z := by rintro rfl;exact h _ b
      have n : z ≠ x := by rintro rfl;exact h _ c
      apply three
      refine ⟨![x,y,z],?_,?_⟩
      · intro i j;fin_cases i <;> fin_cases j <;> simp [l,m,n,l.symm,m.symm,n.symm]
      intro i;fin_cases i
      · exact a
      · exact b
      exact c
    intro x _ y _ z _ l
    apply v
    unfold RingCut.circ p at l
    exact_mod_cast l
  obtain ⟨q,r,u⟩ := RingCut.main g (w:=fun _ => 1) (by intros;decide)
  let F := Finset.univ.filter fun z : V × V => A z.1 z.2 ∧ q z.2 < q z.1
  refine ⟨F,⟨fun z i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.1⟩,?_⟩,
    RingCut.finalBound (g.change r) u⟩
  rintro x m t ⟨f,a,b,c⟩
  have l (i : ℕ) (d : i < m) : q (f i) < q (f (i+1)) := by
    obtain ⟨k,n⟩ := c i d
    apply lt_of_le_of_ne (le_of_not_gt fun y => n (mem_filter.mpr ⟨mem_univ _,k,y⟩))
    intro w
    have e : f i = f (i+1) := r.1 (mem_univ _) (mem_univ _) w
    exact h _ (show A (f (i+1)) (f (i+1)) by rwa [e] at k)
  have z (i : ℕ) (d : i ≤ m) : q (f 0) ≤ q (f i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (l _ d).le
  have y := (z (m-1) (by omega)).trans_lt (l (m-1) (by omega))
  rw [Nat.sub_add_cancel t,a,b] at y
  exact lt_irrefl _ y
