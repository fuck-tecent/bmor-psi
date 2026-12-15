import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/- Based on Jian Shen, Exponents of Primitive Digraphs, chapter 8.1.
   We use the integer cap |S| + 1 - (k - 1)^2 and a disjointness count
   instead of averages with rational denominators. -/

namespace Shen
open Finset
open scoped Classical

variable {V U : Type} {S X : Finset V} {R : V → Finset V} {L k p q d i j : ℕ} {x y z : V}

def Walk (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, f (i+1) ∈ R (f i)

def Near (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ m ≤ d, Walk R m x y

def Nice (S : Finset V) (R : V → Finset V) (L : ℕ) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, (R x).Nonempty) ∧ (∀ x ∈ S, R x ⊆ S) ∧
  ∀ x ∈ S, ∀ d, 0 < d → d ≤ L → ¬ Walk R d x x

def debt (S : Finset V) (R : V → Finset V) (k : ℕ) : ℕ :=
  ∑ x ∈ S, (k - (R x).card)

def rank (S : Finset V) (R : V → Finset V) (k : ℕ) := S.card + (debt S R k - 1)

def Bound (k L : ℕ) : Prop :=
  ∀ {V : Type} (S : Finset V) (R : V → Finset V), Nice S R L → k*L < rank S R k

lemma zero (x : V) : Walk R 0 x x := ⟨fun _ => x,rfl,rfl,by simp⟩

lemma zeroEq (h : Walk R 0 x y) : x = y := by
  obtain ⟨_,hx,hy,_⟩ := h
  exact hx.symm.trans hy

lemma edge (h : y ∈ R x) : Walk R 1 x y := by
  refine ⟨fun a => if a = 0 then x else y,by simp,by simp,?_⟩
  intro a ha
  have : a = 0 := by omega
  simpa [this] using h

lemma Walk.join (h : Walk R p x y) (t : Walk R q y z) : Walk R (p+q) x z := by
  obtain ⟨f,f0,fp,fh⟩ := h
  obtain ⟨g,g0,gq,gh⟩ := t
  let u := fun i : ℕ => if i < p then f i else g (i-p)
  have lo : ∀ i ≤ p, u i = f i := by
    intro i h
    by_cases a : i < p
    · exact ite_eq_left a
    · have : i = p := by omega
      simp [u,this,g0,fp]
  have hi : ∀ i, p ≤ i → u i = g (i-p) := fun _ h => ite_eq_right (by omega)
  refine ⟨u,(lo 0 (by omega)).trans f0,by rw [hi _ (by omega),Nat.add_sub_cancel_left,gq],?_⟩
  intro i h
  by_cases a : i < p
  · rw [lo _ (by omega),lo _ (by omega)]
    exact fh _ a
  · rw [hi _ (by omega),hi _ (by omega),show i+1-p=i-p+1 by omega]
    exact gh _ (by omega)

lemma Walk.map {T : U → Finset U} (h : Walk R p x y) (f : V → U)
    (hf : ∀ a b, b ∈ R a → f b ∈ T (f a)) : Walk T p (f x) (f y) := by
  obtain ⟨g,g0,gp,gh⟩ := h
  exact ⟨fun i => f (g i),congrArg f g0,congrArg f gp,fun i hi => hf _ _ (gh i hi)⟩

lemma Walk.last (h : Walk R (d+1) x y) : ∃ z, Walk R d x z ∧ y ∈ R z := by
  obtain ⟨f,h0,hf,hw⟩ := h
  exact ⟨f d,⟨f,h0,rfl,fun i hi => hw i (by omega)⟩,hf ▸ hw d (by omega)⟩

lemma Near.inc (h : Near R i x y) (hi : i ≤ j) : Near R j x y := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a,ha.trans hi,w⟩

lemma Near.step (h : Near R i x y) (e : z ∈ R y) : Near R (i+1) x z := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a+1,by omega,w.join (edge e)⟩

lemma Near.self (R : V → Finset V) (i : ℕ) (x : V) : Near R i x x :=
  ⟨0,by omega,zero x⟩

lemma Nice.lt (h : Nice S R L) (hx : x ∈ S) (a : Near R p x y)
    (b : Near R q y x) (hl : p+q ≤ L) : x = y := by
  obtain ⟨i,hi,ai⟩ := a
  obtain ⟨j,hj,bj⟩ := b
  by_cases u : i = 0
  · subst i; exact zeroEq ai
  · exact False.elim (h.2.2.2 x hx (i+j) (by omega) (by omega) (ai.join bj))

lemma Nice.path (h : Nice S R L) (hx : x ∈ S) (d : ℕ) :
    ∃ y ∈ S, Walk R d x y := by
  induction d with
  | zero => exact ⟨x,hx,zero x⟩
  | succ d ih =>
    obtain ⟨y,hy,hw⟩ := ih
    obtain ⟨z,hz⟩ := h.2.1 _ hy
    exact ⟨z,h.2.2.1 _ hy hz,hw.join (edge hz)⟩

lemma Nice.loc (h : Nice S R L) (hx : x ∈ S) (hw : Walk R d x y) : y ∈ S := by
  induction d generalizing y with
  | zero => rwa [← zeroEq hw]
  | succ d ih =>
    obtain ⟨a,ha,ay⟩ := hw.last
    exact h.2.2.1 a (ih ha) ay

lemma Nice.growth (h : Nice S R L) : L+1 ≤ S.card := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,_,f,hf,_,hw⟩ := h.path hx L
  have ins : ∀ i ≤ L, f i ∈ S := by
    intro i hi
    exact h.loc hx (show Walk R i x (f i) from ⟨f,hf,rfl,fun j hj => hw j (by omega)⟩)
  have lt : ∀ i j : ℕ, i < j → j ≤ L → f i ≠ f j := by
    intro i j a b eq
    apply h.2.2.2 _ (ins i (by omega)) (j-i) (by omega) (by omega)
    exact ⟨fun t => f (i+t),by simp,by change f (i+(j-i)) = f i; rw [show i+(j-i) = j by omega,eq],
      fun t ht => by change f (i+(t+1)) ∈ R (f (i+t)); rw [← Nat.add_assoc];exact hw _ (by omega)⟩
  have sub : (range (L+1)).image f ⊆ S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ins i (Nat.le_of_lt_succ (mem_range.mp hi))
  have le := card_le_card sub
  rw [card_image_of_injOn,card_range] at le
  · exact le
  · intro i hi j hj he
    simp only [mem_coe,mem_range] at hi hj
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (lt i j a (by omega) he)
    · exact a
    · exact False.elim (lt j i a (by omega) he.symm)

lemma Nice.subset (h : Nice S R L) (sb : X ⊆ S) (ne : X.Nonempty)
    (pos : ∀ x ∈ X, (R x ∩ X).Nonempty) :
    Nice X (fun v => R v ∩ X) L := by
  refine ⟨ne,pos,fun _ _ => inter_subset_right,?_⟩
  intro x hx d hd hl hw
  exact h.2.2.2 x (sb hx) d hd hl
    (hw.map id (fun _ _ hh => (mem_inter.mp hh).1))

lemma smallProd {a b k : ℕ} (a1 : 1 ≤ a) (k1 : 1 ≤ k)
    (hab : a + b + 1 ≤ 2*k) :
    (a-1)*b ≤ (k-1)*(k-1) := by
  have ab : (a-1)+b ≤ 2*(k-1) := by omega
  generalize a-1 = c at *
  generalize k-1 = q at *
  by_cases h : b ≤ q
  · have h1 := Nat.mul_le_mul_right b (show c ≤ 2*q-b by omega)
    have h2 := Nat.mul_le_mul_left (q-b) (show b ≤ q by omega)
    rw [show 2*q-b = q+(q-b) by omega,Nat.add_mul] at h1
    rw [Nat.sub_mul q b q,Nat.mul_comm b q] at h2
    have h3 := Nat.mul_le_mul_left q h
    omega
  · have h1 := Nat.mul_le_mul_left c (show b ≤ 2*q-c by omega)
    have h2 := Nat.mul_le_mul_left (q-c) (show c ≤ q by omega)
    rw [show 2*q-c = q+(q-c) by omega,Nat.mul_add] at h1
    rw [Nat.mul_comm c (q-c),Nat.mul_comm c q] at h1
    rw [Nat.sub_mul q c q,Nat.mul_comm c q] at h2
    have h3 := Nat.mul_le_mul_left q (show c ≤ q by omega)
    omega


def liftTo (y : V) : Option V → V
  | none => y
  | some w => w

noncomputable def addNode (S : Finset V) : Finset (Option V) := insert none (S.image some)

noncomputable def boost (R : V → Finset V) (x y : V) (a : Option V) : Finset (Option V) :=
  if a = some x then addNode (R x) else (R (liftTo y a)).image some

lemma liftImage (S : Finset V) : (S.image some).card = S.card :=
  card_image_of_injective _ (Option.some_injective V)

lemma liftCard (S : Finset V) : (addNode S).card = S.card + 1 := by
  rw [addNode,card_insert_of_notMem (by simp),liftImage]

lemma boostDebt (hx : x ∈ S) (dx : (R x).card < k) (dy : k ≤ (R y).card) :
    debt (addNode S) (boost R x y) k + 1 = debt S R k := by
  unfold debt addNode
  rw [sum_insert (by simp),sum_image (by exact (Option.some_injective V).injOn)]
  have hy : k - (boost R x y none).card = 0 := by
    simp only [boost,reduceCtorEq,↓reduceIte,liftTo,liftImage]
    omega
  rw [hy,zero_add]
  have aux : (∑ a ∈ S, if a = x then 1 else 0 : ℕ) = 1 := by simp [hx]
  rw [← aux,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : a = x
  · subst a
    simp only [boost,↓reduceIte,liftCard]
    omega
  · simp [boost,liftTo,ha,liftImage]

lemma Nice.boosted (h : Nice S R L) (hx : x ∈ S) (hy : y ∈ R x) :
    Nice (addNode S) (boost R x y) L := by
  have inS : ∀ a ∈ addNode S, liftTo y a ∈ S := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact h.2.2.1 _ hx hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact hv
  have proj : ∀ a b, b ∈ boost R x y a → liftTo y b ∈ R (liftTo y a) := by
    intro a b hb
    unfold boost at hb
    split at hb
    · subst a
      rcases mem_insert.mp hb with rfl|hb
      · exact hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact hv
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact hv
  refine ⟨⟨none,mem_insert_self _ _⟩,?_,?_,?_⟩
  · intro a ha
    unfold boost
    split
    · exact ⟨none,mem_insert_self _ _⟩
    · exact (h.2.1 _ (inS a ha)).image _
  · intro a ha b hb
    cases b with
    | none => exact mem_insert_self _ _
    | some z =>
      exact mem_insert_of_mem (mem_image.mpr ⟨z,h.2.2.1 _ (inS a ha) (proj a _ hb),rfl⟩)
  · intro a ha d pd dl hw
    exact h.2.2.2 _ (inS a ha) d pd dl (hw.map _ proj)

lemma special (h : Nice S R L) (hd : debt S R k ≤ 1) :
    ∃ o ∈ S, ∀ v ∈ S, (k - (R v).card) ≤ if v = o then 1 else 0 := by
  by_cases bad : ∃ v ∈ S, (R v).card < k
  · obtain ⟨o,ho,lo⟩ := bad
    unfold debt at hd
    rw [← add_sum_erase S _ ho] at hd
    refine ⟨o,ho,?_⟩
    intro v hv
    by_cases vo : v = o
    · subst v; rw [ite_eq_left rfl]; omega
    rw [ite_eq_right vo]
    have h1 := single_le_sum (f := fun v => k - (R v).card) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨vo,hv⟩)
    omega
  obtain ⟨o,ho⟩ := h.1
  refine ⟨o,ho,?_⟩
  intro v hv
  have dv : k ≤ (R v).card := le_of_not_gt (fun t => bad ⟨v,hv,t⟩)
  rw [Nat.sub_eq_zero_of_le dv]
  exact Nat.zero_le _

lemma lowCase (h : Nice S R L) (ih : Bound k L)
    (hd : 2 ≤ debt S R (k+1))
    (no : ¬ ∃ x ∈ S, (R x).card < k+1 ∧ ∃ y ∈ R x, k+1 ≤ (R y).card) :
    (k+1)*L < rank S R (k+1) := by
  let T := S.filter (fun x => (R x).card < k+1)
  have ne : T.Nonempty := by
    by_contra hn
    have z : debt S R (k+1) = 0 := by
      apply sum_eq_zero
      intro v hv
      exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun u => hn ⟨v,mem_filter.mpr ⟨hv,u⟩⟩))
    omega
  have nt : Nice T R L := by
    refine ⟨ne,fun v hv => h.2.1 _ (mem_filter.mp hv).1,?_,
      fun v hv => h.2.2.2 _ (mem_filter.mp hv).1⟩
    intro v hv y hy
    obtain ⟨vs,vl⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h.2.2.1 _ vs hy,lt_of_not_ge (fun u => no ⟨v,vs,vl,y,hy,u⟩)⟩
  have eq : debt T R (k+1) = debt T R k + T.card := by
    unfold debt
    calc
      _ = ∑ v ∈ T, ((k - (R v).card) + 1) := by
        apply sum_congr rfl
        intro v hv
        have := (mem_filter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib];simp
  have le : debt T R (k+1) ≤ debt S R (k+1) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
  have b := ih T R nt
  have c := h.growth
  unfold rank at *
  rw [Nat.add_mul,one_mul]
  omega


noncomputable def ball (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :=
  S.filter (fun y => Near R i x y)

noncomputable def shell (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :=
  ball S R x (i+1) \ ball S R x i

noncomputable def loss (R : V → Finset V) (x o : V) (i : ℕ) := if Near R i x o then 1 else 0

lemma ballUp (S : Finset V) (R : V → Finset V) (x : V) (hi : i ≤ j) :
    ball S R x i ⊆ ball S R x j := by
  intro a ha
  obtain ⟨hs,hw⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs,hw.inc hi⟩

lemma ballX (R : V → Finset V) (hx : x ∈ S) (i : ℕ) : x ∈ ball S R x i :=
  mem_filter.mpr ⟨hx,Near.self R i x⟩

lemma numShell (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :
    (ball S R x (i+1)).card = (shell S R x i).card + (ball S R x i).card :=
  (card_sdiff_add_card_eq_card (ballUp S R x (Nat.le_succ i))).symm

lemma headBall (h : Nice S R L) (hx : x ∈ S) (hl : 1 ≤ L) :
    (ball S R x 0).card = 1 ∧ (shell S R x 0).card = (R x).card := by
  have b : ball S R x 0 = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨d,hd,w⟩ := (mem_filter.mp hy).2
      have : d = 0 := by omega
      subst d; exact (zeroEq w).symm
    rintro rfl;exact ballX _ hx _
  have d : shell S R x 0 = R x := by
    unfold shell
    rw [b]
    ext y
    constructor
    · intro hy
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
      obtain ⟨j,hj,hw⟩ := (mem_filter.mp ha).2
      by_cases e : j = 0
      · subst j; exact False.elim (hb (mem_singleton.mpr (zeroEq hw).symm))
      have : j = 0+1 := by omega
      subst j
      obtain ⟨v,hv,hm⟩ := hw.last
      rw [zeroEq hv]
      exact hm
    · intro hy
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.2.2.1 _ hx hy,1,le_rfl,edge hy⟩,?_⟩
      intro e
      have yx := mem_singleton.mp e
      subst y
      exact h.2.2.2 x hx 1 (by omega) hl (edge hy)
  rw [b,d,card_singleton]
  exact ⟨rfl,rfl⟩

def Sparse (S : Finset V) (R : V → Finset V) (k : ℕ) (o : V) :=
  ∀ v ∈ S, (k - (R v).card) ≤ if v = o then 1 else 0

lemma truncate {D Y : Finset V} {o : V}
    (sp : Sparse S R k o) (sb : X ⊆ S) (dx : D ⊆ X)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X) :
    rank X (fun v => R v ∩ X) k ≤ X.card + D.card * Y.card := by
  have le : ∀ v ∈ X, k - (R v ∩ X).card ≤
      (if v = o then 1 else 0) + (if v ∈ D then Y.card else 0) := by
    intro v hv
    have hv0 := sp _ (sb hv)
    by_cases z : v ∈ D
    · have sub : R v ⊆ (R v ∩ X) ∪ Y := by
        intro a ha
        rcases mem_union.mp (thin v hv ha) with h|h
        · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ha,h⟩))
        · exact mem_union.mpr (.inr h)
      have bd := (card_le_card sub).trans (card_union_le _ _)
      rw [ite_eq_left z];omega
    rw [inter_eq_left.mpr (old v hv z),ite_eq_right z];omega
  have bound := sum_le_sum le
  rw [sum_add_distrib,← sum_filter] at bound
  have first : (X.filter (fun v => v = o)).card ≤ 1 := by
    have ss : X.filter (fun v => v = o) ⊆ {o} :=
      fun v hv => mem_singleton.mpr (mem_filter.mp hv).2
    exact (card_le_card ss).trans (by simp)
  have eq : X.filter (fun v => v ∈ D) = D := by
    ext v
    rw [mem_filter];exact ⟨And.right,fun hv => ⟨dx hv,hv⟩⟩
  rw [← sum_filter,eq,sum_const,sum_const] at bound
  simp at bound
  change X.card + ((∑ v ∈ X, (k - (R v ∩ X).card)) - 1) ≤ _
  omega


def Critical (S : Finset V) (R : V → Finset V) (L k : ℕ) :=
  ∀ X : Finset V, X ⊆ S → Nice X (fun v => R v ∩ X) L →
    S.card ≤ rank X (fun v => R v ∩ X) k

lemma expand {o : V} (h : Nice S R L) (sp : Sparse S R k o) (cr : Critical S R L k)
    (hx : x ∈ S) (hi : i+2 ≤ L) (hk : 1 ≤ k)
    (small : (ball S R x (i+2)).card + (k-1)*(k-1) ≤ S.card) :
    k ≤ (shell S R x (i+1)).card ∨ 2*k ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*k := by
    have hn : ¬ 2*k ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩
  have contradictionBound := (cr X sx (h.subset sx ne pos)).trans (truncate sp sx dx thin old)
  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  by_cases d : D.card = 0
  · rw [d,Nat.zero_mul] at contradictionBound
    omega
  have prod := smallProd (by omega : 1 ≤ D.card) hk bd
  rw [Nat.sub_mul,one_mul] at prod
  omega

lemma shellStep {o : V} (h : Nice S R L) (sp : Sparse S R k o) (cr : Critical S R L k)
    (hx : x ∈ S) (hi : i+2 ≤ L) (hk : 1 ≤ k)
    (small : (ball S R x (i+2)).card + (k-1)*(k-1) ≤ S.card) :
    k + loss R x o i ≤ (shell S R x (i+1)).card +
      ((shell S R x i).card - k) + loss R x o (i+1) := by
  have ml : loss R x o i ≤ loss R x o (i+1) := by
    unfold loss
    split
    · rename_i t
      rw [ite_eq_left (t.inc (Nat.le_succ i))]
    · omega
  rcases expand h sp cr hx hi hk small with hb|hb|⟨v,hv,le⟩
  · omega
  · omega
  obtain ⟨us,ne⟩ := mem_sdiff.mp hv
  have val := sp v (mem_filter.mp us).1
  by_cases vo : v = o
  · subst v
    have neg : ¬ Near R i x o := fun ho => ne (mem_filter.mpr ⟨(mem_filter.mp us).1,ho⟩)
    unfold loss
    rw [ite_eq_right neg,ite_eq_left (show Near R (i+1) x o from (mem_filter.mp us).2)]
    rw [ite_eq_left rfl] at val
    omega
  rw [ite_eq_right vo] at val
  omega

lemma layered {o : V} (h : Nice S R L) (sp : Sparse S R k o) (cr : Critical S R L k)
    (hx : x ∈ S) (hk : 1 ≤ k) (hi : i+1 ≤ L)
    (small : (ball S R x (i+1)).card + (k-1)*(k-1) ≤ S.card) :
    1 + k*(i+1) + ((shell S R x i).card-k) ≤
      (ball S R x (i+1)).card + loss R x o i := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    by_cases xo : x = o
    · subst x
      unfold loss
      rw [ite_eq_left (Near.self R 0 o)]
      rw [ite_eq_left rfl] at base
      omega
    rw [ite_eq_right xo] at base
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    have step := shellStep h sp cr hx hi hk small
    have mon : loss R x o i ≤ loss R x o (i+1) := by
      unfold loss
      by_cases z : Near R i x o
      · rw [ite_eq_left z,ite_eq_left (z.inc (Nat.le_succ i))]
      rw [ite_eq_right z]
      omega
    rw [Nat.mul_succ k (i+1)]
    omega

def cap (s k i : ℕ) := min (1+k*i) (s+1-(k-1)*(k-1))

lemma layerBound {o : V} (h : Nice S R L) (sp : Sparse S R k o) (cr : Critical S R L k)
    (hx : x ∈ S) (hk : 1 ≤ k) (hi : i+1 ≤ L) :
    cap S.card k (i+1) ≤ (ball S R x (i+1)).card + loss R x o i := by
  unfold cap
  by_cases small : (ball S R x (i+1)).card + (k-1)*(k-1) ≤ S.card
  · have := layered h sp cr hx hk hi small; omega
  omega

noncomputable def incoming (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :=
  S.filter (fun v => Near R i v x)

lemma cross (h : Nice S R L) (hx : x ∈ S) (hl : p+q ≤ L) :
    (ball S R x p).card + (incoming S R x q).card ≤ S.card + 1 := by
  have sub : ball S R x p ∪ incoming S R x q ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have si : ball S R x p ∩ incoming S R x q ⊆ {x} := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact mem_singleton.mpr (h.lt hx (mem_filter.mp a).2 (mem_filter.mp b).2 hl).symm
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card sub) ((card_le_card si).trans (by simp))

lemma sums (S : Finset V) (R : V → Finset V) (q : ℕ) :
    ∑ x ∈ S, (ball S R x q).card = ∑ x ∈ S, (incoming S R x q).card := by
  simp only [ball,incoming,card_filter]
  rw [sum_comm]

lemma lossSum (S : Finset V) (R : V → Finset V) (o : V) (i : ℕ) :
    ∑ v ∈ S, loss R v o i = (incoming S R o i).card := by
  simp only [loss,incoming,card_filter]

lemma lost {o : V} (h : Nice S R L) (ho : o ∈ S) (sp : Sparse S R k o)
    (cr : Critical S R L k) (hk : 1 ≤ k) (hl : i+1+(j+1) ≤ L) :
    (incoming S R o i).card + cap S.card k (j+1) ≤ S.card := by
  obtain ⟨w,hw⟩ := h.2.1 _ ho
  have sub : incoming S R o i ∪ ball S R w (j+1) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint (incoming S R o i) (ball S R w (j+1)) := by
    apply disjoint_left.mpr
    intro v hv hs
    obtain ⟨a,ha,wa⟩ := (mem_filter.mp hv).2
    obtain ⟨b,hb,wb⟩ := (mem_filter.mp hs).2
    exact h.2.2.2 _ ho (1+b+a) (by omega) (by omega) (((edge hw).join wb).join wa)
  have no : ¬ Near R j w o := by
    rintro ⟨a,ha,wa⟩
    exact h.2.2.2 _ ho (1+a) (by omega) (by omega) ((edge hw).join wa)
  have cov := card_le_card sub
  rw [card_union_of_disjoint dis] at cov
  have low := layerBound (i:=j) h sp cr (h.2.2.1 _ ho hw) hk (by omega)
  rw [loss,ite_eq_right no] at low
  omega

lemma doubleCount {o : V} (h : Nice S R L) (ho : o ∈ S) (sp : Sparse S R k o)
    (cr : Critical S R L k) (hk : 1 ≤ k) (hl : i+1+(j+1) ≤ L) :
    cap S.card k (i+1) + cap S.card k (j+1) ≤ S.card + 1 := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (layerBound (i:=i) h sp cr hx hk (by omega))
      (layerBound (i:=j) h sp cr hx hk (by omega)))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    lossSum,lossSum,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx hl)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have lx := lost h ho sp cr hk hl
  have ly := lost (i:=j) (j:=i) h ho sp cr hk (by omega)
  by_contra no
  have bad := Nat.mul_le_mul_left S.card (show (S.card+1)+1 ≤
      cap S.card k (i+1) + cap S.card k (j+1) by omega)
  rw [Nat.mul_succ] at bad
  omega

lemma splitCap {s p q : ℕ} (hp : k ≤ p) (hq : k ≤ q)
    (hl : k*(p+q) < s) (hu : s ≤ (k+1)*(p+q)) :
    s+2 ≤ cap s (k+1) p + cap s (k+1) q := by
  have kp : k*k ≤ (k+1)*p := Nat.mul_le_mul (Nat.le_succ k) hp
  have kq : k*k ≤ (k+1)*q := Nat.mul_le_mul (Nat.le_succ k) hq
  have kk := Nat.mul_le_mul_left k (Nat.add_le_add hp hq)
  rw [Nat.mul_add] at kk hu
  unfold cap
  rw [Nat.add_sub_cancel]
  omega

lemma regular (h : Nice S R L) (hk : 1 ≤ k) (hl : 2*k ≤ L) (ih : Bound k L)
    (hd : debt S R (k+1) ≤ 1) (cr : Critical S R L (k+1)) :
    (k+1)*L < S.card := by
  obtain ⟨o,ho,sp⟩ := special h hd
  have z : debt S R k = 0 := by
    apply sum_eq_zero
    intro v hv
    have a := sp v hv
    split at a <;> omega
  have sl := ih S R h
  rw [rank,z] at sl
  by_contra no
  let i := L/2-1
  let j := L-(L/2)-1
  have e : i+1+(j+1) = L := by dsimp [i,j];omega
  have b := doubleCount h ho sp cr (by omega) e.le
  have c := splitCap (k:=k) (s:=S.card) (p:=i+1) (q:=j+1)
    (by dsimp [i]; omega) (by dsimp [j]; omega) (by rw [e]; omega) (by rw [e]; omega)
  omega

lemma descent (k L m : ℕ) (ih : Bound k L)
    (reg : ∀ {W : Type} (T : Finset W) (A : W → Finset W), Nice T A L →
      rank T A (k+1) ≤ m → debt T A (k+1) ≤ 1 → (k+1)*L < rank T A (k+1))
    (d : ℕ) :
    ∀ {V : Type} (S : Finset V) (R : V → Finset V), Nice S R L →
      rank S R (k+1) ≤ m → debt S R (k+1) ≤ d → (k+1)*L < rank S R (k+1) := by
  induction d with
  | zero =>
    intro V S R h hr hd
    exact reg S R h hr (by omega)
  | succ d id =>
    intro V S R h hr hd
    by_cases tiny : debt S R (k+1) ≤ 1
    · exact reg S R h hr tiny
    by_cases ex : ∃ x ∈ S, (R x).card < k+1 ∧ ∃ y ∈ R x, k+1 ≤ (R y).card
    · obtain ⟨x,hx,dx,y,hy,dy⟩ := ex
      have eq := boostDebt hx dx dy
      have same : rank (addNode S) (boost R x y) (k+1) = rank S R (k+1) := by
        unfold rank
        rw [liftCard]
        omega
      rw [← same]
      exact id _ _ (h.boosted hx hy) (by omega) (by omega)
    exact lowCase h ih (by omega) ex

lemma nextBound (hk : 1 ≤ k) (hl : 2*k ≤ L) (ih : Bound k L) (m : ℕ) :
    ∀ {V : Type} (S : Finset V) (R : V → Finset V), Nice S R L →
      rank S R (k+1) ≤ m → (k+1)*L < rank S R (k+1) := by
  induction m with
  | zero =>
    intro V S R h hr
    have := h.growth
    unfold rank at hr; omega
  | succ m im =>
    have reg : ∀ {W : Type} (T : Finset W) (A : W → Finset W), Nice T A L →
        rank T A (k+1) ≤ m+1 → debt T A (k+1) ≤ 1 → (k+1)*L < rank T A (k+1) := by
      intro W T A h hr hd
      by_contra no
      have cr : Critical T A L (k+1) := by
        intro X _ nx
        by_contra bad
        have low : T.card ≤ rank T A (k+1) := Nat.le_add_right _ _
        have := im _ _ nx (by omega)
        omega
      have := regular h hk hl ih hd cr
      exact no (this.trans_le (Nat.le_add_right _ _))
    intro V S R h hr
    exact descent k L (m+1) ih reg (debt S R (k+1)) S R h hr le_rfl

lemma shen (hk : 1 ≤ k) (hl : 2*k-2 ≤ L) : Bound k L := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro V S R h
    by_cases k0 : k = 0
    · subst k
      have := h.growth
      rw [rank,Nat.zero_add,Nat.one_mul]; omega
    exact nextBound (k:=k) (by omega) (by omega) (ih (by omega) (by omega))
      (rank S R (k+1)) S R h le_rfl

lemma quotient {n r : ℕ} (hr : 0 < r) (ht : 2*r*r+1 ≤ n+3*r) :
    2*r-2 ≤ (n+r-1)/r ∧ n ≤ r*((n+r-1)/r) := by
  constructor
  · rw [Nat.le_div_iff_mul_le hr,Nat.sub_mul]
    omega
  have h1 := Nat.mod_add_div (n+r-1) r
  have h2 := Nat.mod_lt (n+r-1) hr
  omega

lemma shortWalk (S : Finset V) (R : V → Finset V)
    (ne : S.Nonempty) (cl : ∀ x ∈ S, R x ⊆ S)
    (hx : ∀ x ∈ S, k ≤ (R x).card) (hk : 0 < k)
    (hl : 2*k-2 ≤ L) (hu : S.card ≤ k*L) :
    ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
  by_contra no
  have good : Nice S R L := by
    refine ⟨ne,fun x h => card_pos.mp (hk.trans_le (hx _ h)),cl,?_⟩
    intro x _ d hd dl w
    exact no ⟨d,hd,dl,x,w⟩
  have zeroDebt : debt S R k = 0 := by
    apply sum_eq_zero
    exact fun x h => Nat.sub_eq_zero_of_le (hx x h)
  have := shen hk hl S R good
  rw [rank,zeroDebt] at this
  omega

lemma shorten (R : V → Finset V) (h : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x)
    (free : ∀ x, x ∉ R x) :
    ∃ m, 2 ≤ m ∧ m ≤ L ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∈ R (f i) := by
  let m := Nat.find h
  obtain ⟨hm,ml,x,f,hf,fx,hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change m ≤ L at ml
  change f m = x at fx
  change ∀ i < m, f (i+1) ∈ R (f i) at hw
  have two : 2 ≤ m := by
    by_contra no
    have a := hw 0 hm
    rw [show 0+1=m by omega,fx,hf] at a
    exact free x a
  have different : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j a b eq
    have short : Walk R (j-i) (f i) (f i) := by
      refine ⟨fun t => f (i+t),by simp,?_,?_⟩
      · change f (i+(j-i)) = f i
        rw [show i+(j-i)=j by omega,eq]
      intro t ht
      change f (i+(t+1)) ∈ R (f (i+t))
      rw [← Nat.add_assoc]
      exact hw _ (by omega)
    have le : m ≤ j-i := Nat.find_min' h ⟨by omega,by omega,f i,short⟩
    omega
  refine ⟨m,two,ml,fun i => f i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (different _ _ a j.isLt eq)
    · exact a
    · exact False.elim (different _ _ a i.isLt eq.symm)
  intro i
  change f ((i.val+1) % m) ∈ R (f i.val)
  have a := hw _ i.isLt
  by_cases b : i.val+1 < m
  · rw [Nat.mod_eq_of_lt b]
    exact a
  have e : i.val+1 = m := by omega
  rw [e,fx] at a
  rw [e,Nat.mod_self,hf]
  exact a

end Shen
namespace Shen.High
open Finset
open scoped Classical

variable {V : Type} {S X D U Y : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

lemma revWalk (A : V → Finset V) (w : Walk A d x y)
    (sub : ∀ v u, u ∈ A v → v ∈ R u) : Walk R d y x := by
  induction d generalizing y with
  | zero => rw [zeroEq w];exact zero _
  | succ d ih =>
    obtain ⟨v,hv,h⟩ := w.last
    rw [Nat.add_comm]
    exact (edge (sub v y h)).join (ih hv)

lemma source (h : Nice S R L) (ds : D ⊆ S) (dc : D.card ≤ L) (dn : D.Nonempty) :
    ∃ u ∈ D, ∀ v ∈ D, u ∉ R v := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have good : Nice D A L := by
    refine ⟨dn,?_,fun _ _ => filter_subset _ _,?_⟩
    · intro x hx
      by_contra n
      apply no
      exact ⟨x,hx,fun v hv hm => n ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have := good.growth
  omega

lemma shave (h : Nice S R L) (ds : D ⊆ S) (dc : D.card ≤ L) (jd : j ≤ D.card) :
    ∃ U ⊆ D, U.card = j ∧ ∀ v ∈ D, v ∉ U → Disjoint (R v) U := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨U,us,nu,no⟩ := ih (by omega)
    have cn : (D \ U).card = D.card - j := by rw [card_sdiff_of_subset us,nu]
    obtain ⟨u,hu,free⟩ := source h (sdiff_subset.trans ds : D \ U ⊆ S)
        (by omega) (card_pos.mp (by omega))
    obtain ⟨ud,uu⟩ := mem_sdiff.mp hu
    refine ⟨insert u U,insert_subset ud us,by rw [card_insert_of_notMem uu,nu],?_⟩
    intro v hv vf
    have vu : v ∉ U := fun t => vf (mem_insert_of_mem t)
    apply disjoint_left.mpr
    intro w hw inU
    rcases mem_insert.mp inU with rfl|h'
    · exact free v (mem_sdiff.mpr ⟨hv,vu⟩) hw
    · exact disjoint_left.mp (no v hv vu) hw h'

lemma trimFull (h : Nice S R L) (sp : ∀ v ∈ S, k ≤ (R v).card) (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (free : ∀ v ∈ D, v ∉ U → Disjoint (R v) U)
    (jc : j ≤ c) (ck : c+2 ≤ k) (jl : j ≤ L) (bound : Bound (k-c) L) :
    (k-c)*L < X.card - j + ((D.card - j)*(Y.card - c)-1) := by
  let A := X \ U
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : (D \ U).card = D.card - j := by rw [card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have inner : ∀ v ∈ A, v ∈ D → R v ∩ A = R v ∩ X := by
    intro v hv vd
    have d := free v vd (mem_sdiff.mp hv).2
    ext w
    simp only [A,mem_inter,mem_sdiff]
    exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,disjoint_left.mp d t.1⟩⟩
  have outer : ∀ v ∈ A, v ∉ D → (R v).card ≤ (R v ∩ A).card + j := by
    intro v hv nv
    have le : R v ⊆ (R v ∩ A) ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 nv hw,wu⟩⟩))
    rw [← nu]
    exact (card_le_card le).trans (card_union_le _ _)
  have apos : ∀ v ∈ A, (R v ∩ A).Nonempty := by
    intro v hv
    by_cases vd : v ∈ D
    · rw [inner v hv vd];exact pos v (dx vd)
    have := outer v hv vd
    have gap := sp _ (ins hv)
    apply card_pos.mp
    omega
  have le : ∀ v ∈ A, k-c - (R v ∩ A).card ≤
      (if v ∈ D \ U then Y.card-c else 0) := by
    intro v hv
    have hv0 := sp _ (ins hv)
    by_cases z : v ∈ D
    · have sub : R v ⊆ (R v ∩ X) ∪ Y := by
        intro a ha
        rcases mem_union.mp (thin v (dx z) ha) with t|t
        · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ha,t⟩))
        · exact mem_union.mpr (.inr t)
      have bd := (card_le_card sub).trans (card_union_le _ _)
      have iu : v ∈ D \ U := mem_sdiff.mpr ⟨z,(mem_sdiff.mp hv).2⟩
      rw [ite_eq_left iu,inner v hv z];omega
    have := outer v hv z
    omega
  have out := sum_le_sum le
  have eq : A.filter (fun v => v ∈ D \ U) = D \ U := by
    ext v
    rw [mem_filter]
    exact ⟨And.right,fun hv => ⟨mem_sdiff.mpr
      ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩,hv⟩⟩
  rw [← sum_filter,eq,sum_const,nd] at out
  simp at out
  have low := bound A _ (h.subset ins an apos)
  change (k-c)*L < A.card + ((∑ v ∈ A, (k-c - (R v ∩ A).card)) - 1) at low
  omega

lemma forcedFull {m a b : ℕ} (hl : 8 ≤ L)
    (bd : a+b+1 ≤ 2*7)
    (sm : m+1+b ≤ 7*((L+1)/2))
    (u : 5*L < m + (a*(b-2)-1))
    (v : 2 ≤ a → a ≤ L → 5*L < m-2+((a-2)*(b-2)-1)) : False := by
  by_cases ld : a ≤ L
  · by_cases na : a ≤ 2
    · have := Nat.mul_le_mul_right (b-2) na
      omega
    have t := v (by omega) ld
    by_cases nb : b ≤ 2
    · rw [show b-2=0 by omega,Nat.mul_zero] at t; omega
    have sq := smallProd (a:=a-2) (b:=b-2) (k:=5) (by omega) (by omega) (by omega)
    rw [Nat.sub_mul (a-2) 1,Nat.one_mul] at sq
    omega
  by_cases hb : b = 4
  · have := Nat.mul_le_mul (by omega : a ≤ 9) (by omega : b-2 ≤ 2)
    omega
  by_cases bt : b ≤ 2
  · rw [show b-2=0 by omega,Nat.mul_zero] at u;omega
  have := Nat.mul_le_mul (by omega : a ≤ 10) (by omega : b-2 ≤ 1)
  omega

lemma forceFull (h : Nice S R L) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (hl : 8 ≤ L) (bd : D.card+Y.card+1 ≤ 2*7)
    (sm : X.card+1+Y.card ≤ 7*((L+1)/2)) : False := by
  have ih : Bound (7-2) L := shen (by omega) (by omega)
  apply forcedFull hl bd sm
  · exact trimFull (j:=0) h sp sb dx ne pos thin old (empty_subset _) rfl
        (by simp) (by decide : 0 ≤ 2) (by omega) (by omega) ih
  intro hd dl
  obtain ⟨U,us,nu,free⟩ := shave h (dx.trans sb) dl hd
  exact trimFull h sp sb dx ne pos thin old us nu free le_rfl (by omega) (by omega) ih

lemma expFull (h : Nice S R L) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hl : 8 ≤ L)
    (hx : x ∈ S) (hi : i+2 ≤ L)
    (small : (ball S R x (i+2)).card ≤ 7*((L+1)/2)) :
    7 ≤ (shell S R x (i+1)).card ∨ 2*7 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*7 := by
    have hn : ¬ 2*7 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩
  apply forceFull h sp sx dx ne pos thin old hl bd
  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  omega

lemma layerFull (h : Nice S R L) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hl : 8 ≤ L)
    (hx : x ∈ S) (hi : i+1 ≤ L)
    (small : (ball S R x (i+1)).card ≤ 7*((L+1)/2)) :
    1 + 7*(i+1) + ((shell S R x i).card-7) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 7 (i+1)]
    rcases expFull h sp hl hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFull (h : Nice S R L) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hl : 8 ≤ L)
    (hx : x ∈ S) (hi : i+1 ≤ (L+1)/2) :
    1 + 7*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 7*((L+1)/2)
  · have := layerFull h sp hl hx (by omega) small; omega
  omega

lemma pairsFull (h : Nice S R L) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hl : 8 ≤ L)
    (du : i+1+(j+1) = L) (qi : i+1 ≤ (L+1)/2) (qj : j+1 ≤ (L+1)/2) :
    7 * L < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFull h sp hl hx qi) (coverFull h sp hl hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma seven (h : Nice S R L) (hl : 8 ≤ L) (od : ∀ v ∈ S, 7 ≤ (R v).card) :
    7 * L < S.card := by
  exact pairsFull (i:=L/2-1) (j:=L-(L/2)-1) h od hl (by omega) (by omega) (by omega)


end Shen.High
namespace Shen.Mid
open Finset
open scoped Classical
variable {V : Type} {S X D U Y : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

lemma expFour (h : Nice S R 7) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 7)
    (small : (ball S R x (i+2)).card ≤ 4*((7+1)/2)) :
    4 ≤ (shell S R x (i+1)).card ∨ 2*4 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*4 := by
    have hn : ¬ 2*4 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩
  have sp0 : Sparse S R 4 x := fun v hv => by
    rw [Nat.sub_eq_zero_of_le (sp _ hv)]
    exact Nat.zero_le _
  have cut := (shen (k:=4) (L:=7) (by omega) (by omega) X _ (h.subset sx ne pos)).trans_le
    (truncate sp0 sx dx thin old)
  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  by_cases d : D.card = 0
  · rw [d,Nat.zero_mul] at cut
    omega
  have prod := smallProd (by omega : 1 ≤ D.card) (by decide : 1 ≤ 4) bd
  rw [Nat.sub_mul,one_mul] at prod
  omega

lemma layerFour (h : Nice S R 7) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 7)
    (small : (ball S R x (i+1)).card ≤ 4*((7+1)/2)) :
    1 + 4*(i+1) + ((shell S R x i).card-4) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 4 (i+1)]
    rcases expFour h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFour (h : Nice S R 7) (sp : ∀ v ∈ S, 4 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (7+1)/2) :
    1 + 4*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 4*((7+1)/2)
  · have := layerFour h sp hx (by omega) small; omega
  omega


abbrev Tag (V : Type) := Σ _ : V, ℕ

noncomputable def clan (S : Finset V) (t : V → ℕ) : Finset (Tag V) :=
  S.sigma (fun v => range (1+t v))

lemma clanSize (S : Finset V) (t : V → ℕ) :
    (clan S t).card = S.card + ∑ v ∈ S, t v := by
  rw [clan,card_sigma]
  simp only [card_range,sum_add_distrib];simp

lemma clanSum (S : Finset V) (t : V → ℕ) :
    ∑ u ∈ clan S t, t u.1 = ∑ x ∈ S, (1+t x)*t x := by
  rw [clan,sum_sigma]
  simp only [sum_const,card_range,Nat.nsmul_eq_mul]

noncomputable def family (R : V → Finset V) (t : V → ℕ) (u : Tag V) : Finset (Tag V) :=
  clan (R u.1) t

lemma project {t : V → ℕ} {u v : Tag V} (hw : Walk (family R t) i u v) :
    Walk R i u.1 v.1 := hw.map Sigma.fst (fun _ _ e => (mem_sigma.mp e).1)

lemma niceFamily (h : Nice S R L) (t : V → ℕ) :
    Nice (clan S t) (family R t) L := by
  obtain ⟨x,hx⟩ := h.1
  refine ⟨⟨⟨x,0⟩,mem_sigma.mpr ⟨hx,mem_range.mpr (by dsimp; omega)⟩⟩,?_,?_,?_⟩
  · intro u hu
    obtain ⟨y,hy⟩ := h.2.1 _ (mem_sigma.mp hu).1
    exact ⟨⟨y,0⟩,mem_sigma.mpr ⟨hy,mem_range.mpr (by dsimp; omega)⟩⟩
  · intro u hu v hv
    exact mem_sigma.mpr
      ⟨h.2.2.1 _ (mem_sigma.mp hu).1 (mem_sigma.mp hv).1,(mem_sigma.mp hv).2⟩
  · intro u hu d hd dl w
    exact h.2.2.2 _ (mem_sigma.mp hu).1 d hd dl (project w)

lemma uniqueCopy {u v : Tag V} {t : V → ℕ} (h : Nice S R L) (hu : u ∈ clan S t)
    (e : v.1 = u.1) (n : Near (family R t) i u v) (il : i ≤ L) : u = v := by
  obtain ⟨d,dl,w⟩ := n
  by_cases z : d = 0
  · subst d; exact zeroEq w
  have a := project w
  rw [e] at a
  exact False.elim (h.2.2.2 _ (mem_sigma.mp hu).1 d (by omega) (by omega) a)

lemma subtractCopies {u : Tag V} {t : V → ℕ} (h : Nice S R 7) (hu : u ∈ clan S t) :
    (ball (clan S t) (family R t) u 3).card + (incoming (clan S t) (family R t) u 4).card +
       t u.1 ≤ (clan S t).card + 1 := by
  let B := ball (clan S t) (family R t) u 3
  let I := incoming (clan S t) (family R t) u 4
  let F := clan {u.1} t
  have su : B ∪ I ∪ F ⊆ clan S t := by
    refine union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro v hv
    obtain ⟨e,inR⟩ := mem_sigma.mp hv
    exact mem_sigma.mpr ⟨(mem_singleton.mp e).symm ▸ (mem_sigma.mp hu).1,inR⟩
  have si : B ∩ I ⊆ {u} := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact mem_singleton.mpr ((niceFamily h t).lt hu (mem_filter.mp a).2
      (mem_filter.mp b).2 (by decide)).symm
  have sf : (B ∪ I) ∩ F ⊆ {u} := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    have e : v.1 = u.1 := mem_singleton.mp (mem_sigma.mp b).1
    apply mem_singleton.mpr
    rcases mem_union.mp a with hv|hv
    · exact (uniqueCopy h hu e (mem_filter.mp hv).2 (by decide)).symm
    · exact uniqueCopy h (mem_filter.mp hv).1 e.symm (mem_filter.mp hv).2 (by decide)
  have c1 := card_le_card si
  have c2 := card_le_card sf
  rw [card_singleton] at c1 c2
  have fs : F.card = 1+t u.1 := by rw [clanSize,card_singleton,sum_singleton]
  have a := card_union_add_card_inter B I
  have b := card_union_add_card_inter (B ∪ I) F
  have c := card_le_card su
  change B.card + I.card + t u.1 ≤ _
  omega

lemma familyLimit (h : Nice S R 7) (t : V → ℕ)
    (deg : ∀ x ∈ S, 4 ≤ (R x).card + ∑ y ∈ R x, t y)
    (small : S.card + ∑ v ∈ S, t v ≤ 30) : (∑ x ∈ S, (1+t x)*t x) ≤ 30 := by
  let T := clan S t
  let A := family R t
  have bound : T.card ≤ 30 := by rw [clanSize]; exact small
  have le : ∀ u ∈ T, 4 ≤ (A u).card := by
    intro u hu
    rw [show A u = clan (R u.1) t from rfl,clanSize]
    exact deg _ (mem_sigma.mp hu).1
  have up := sum_le_sum (s:=T) (fun u hu => subtractCopies h hu)
  rw [sum_add_distrib,sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul] at up
  have ng := niceFamily h t
  have lo := sum_le_sum (s:=T) (fun u hu => Nat.add_le_add
      (coverFour ng le hu (by decide : 2+1 ≤ (7+1)/2))
      (coverFour ng le hu (by decide : 3+1 ≤ (7+1)/2)))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at lo
  have tot := Nat.mul_le_mul_left T.card (show T.card+1 ≤ 31 by omega)
  rw [← clanSum]
  change (∑ u ∈ T, t u.1) ≤ _
  change (∑ u ∈ T, (ball T A u 3).card) + (∑ u ∈ T, (ball T A u 4).card)
      + (∑ u ∈ T, t u.1) ≤ T.card*(T.card+1) at up
  change T.card*30 ≤ (∑ u ∈ T, (ball T A u 3).card) + (∑ u ∈ T, (ball T A u 4).card) at lo
  omega

lemma spend (h : Nice S R 7) (d : V → ℕ)
    (deg : ∀ x ∈ S, 4 ≤ (R x).card + d x) (sm : S.card + ∑ x ∈ S, d x ≤ 30) :
    ∑ x ∈ S, (1+d x)*d x ≤ 30 := by
  let f := fun x => if hx : x ∈ S then (h.2.1 x hx).choose else x
  have on : ∀ x ∈ S, f x ∈ R x := by
    intro x hx
    dsimp [f]
    rw [dite_eq_left hx]
    exact (h.2.1 x hx).choose_spec
  let t := fun y => ∑ x ∈ S, if f x = y then d x else 0
  have pay : ∀ x ∈ S, d x ≤ t (f x) := by
    intro x hx
    have le := single_le_sum (s:=S) (f:=fun a => if f a = f x then d a else 0)
      (by intros;omega) hx
    rw [ite_eq_left rfl] at le
    exact le
  have total : ∑ y ∈ S, t y = ∑ x ∈ S, d x := by
    unfold t
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp [h.2.2.1 x hx (on x hx)]
  have ok : ∀ x ∈ S, 4 ≤ (R x).card + ∑ y ∈ R x, t y := by
    intro x hx
    have le := (pay x hx).trans (single_le_sum (f:=t) (by intros;omega) (on x hx))
    exact (deg x hx).trans (Nat.add_le_add_left le _)
  have limit := familyLimit h t ok (by rw [total];exact sm)
  have eq : ∑ y ∈ S, (1+t y)*t y = ∑ x ∈ S, (1+t (f x))*d x := by
    have e : ∀ y, (1+t y)*t y = ∑ x ∈ S, if f x = y then (1+t y)*d x else 0 := by
      intro y
      calc
        _ = (1+t y)*(∑ x ∈ S, if f x = y then d x else 0) := rfl
        _ = _ := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro x _
          split <;> simp
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp [h.2.2.1 x hx (on x hx)]
  rw [eq] at limit
  exact le_trans (sum_le_sum (fun x hx =>
    Nat.mul_le_mul_right (d x) (Nat.add_le_add_left (pay x hx) 1))) limit

lemma quadratic (d : ℕ) : 6*d ≤ (1+d)*d+6 := by
  by_cases h : d ≤ 4
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases this with e|e|e|e|e <;> subst d <;> decide
  have := Nat.mul_le_mul_right d (show 6 ≤ 1+d by omega)
  omega

lemma rigid (h : Nice S R 7) (ds : D ⊆ S)
    (sp : ∀ x ∈ S, x ∉ D → 4 ≤ (R x).card)
    (sm : S.card + debt S R 4 ≤ 30) :
    debt S R 4 ≤ 5 + D.card := by
  let d := fun x => 4 - (R x).card
  have cap := spend h d (by intros;dsimp [d];omega) sm
  have piece := sum_le_sum (s:=D) (fun x _ => quadratic (d x))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at piece
  have inS : (∑ x ∈ D, (1+d x)*d x) ≤ 30 :=
    le_trans (sum_le_sum_of_subset_of_nonneg ds (by intros;omega)) cap
  have eq : (∑ x ∈ D, d x) = debt S R 4 := by
    apply sum_subset ds
    intro x hx nv
    exact Nat.sub_eq_zero_of_le (sp _ hx nv)
  rw [eq] at piece
  omega

lemma revWalk (A : V → Finset V) (w : Walk A d x y)
    (sub : ∀ v u, u ∈ A v → v ∈ R u) : Walk R d y x := by
  induction d generalizing y with
  | zero => rw [zeroEq w];exact zero _
  | succ d ih =>
    obtain ⟨v,hv,h⟩ := w.last
    rw [Nat.add_comm]
    exact (edge (sub v y h)).join (ih hv)

lemma source (h : Nice S R L) (ds : D ⊆ S) (dc : D.card ≤ L) (dn : D.Nonempty) :
    ∃ u ∈ D, ∀ v ∈ D, u ∉ R v := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have good : Nice D A L := by
    refine ⟨dn,?_,fun _ _ => filter_subset _ _,?_⟩
    · intro x hx
      by_contra n
      apply no
      exact ⟨x,hx,fun v hv hm => n ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have := good.growth
  omega


noncomputable def fee (R : V → Finset V) (D U : Finset V) :=
  ∑ x ∈ D \ U, (R x ∩ U).card

lemma feeAdd (R : V → Finset V) (D U : Finset V) (u : V) :
    fee R D (insert u U) ≤ fee R D U + ((D \ U).filter (fun v => u ∈ R v)).card := by
  unfold fee
  rw [card_filter,← sum_add_distrib]
  have sub : D \ insert u U ⊆ D \ U := by
    intro x hx
    obtain ⟨xd,xu⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨xd,fun t => xu (mem_insert_of_mem t)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros;omega))
  apply sum_le_sum
  intro x _
  have sb : R x ∩ insert u U ⊆ insert u (R x ∩ U) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    rcases mem_insert.mp b with eq|w
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_inter.mpr ⟨a,w⟩)
  by_cases z : u ∈ R x
  · rw [ite_eq_left z]
    exact (card_le_card sb).trans (card_insert_le _ _)
  rw [ite_eq_right z,Nat.add_zero]
  apply card_le_card
  intro v hv
  obtain ⟨a,b⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨a,(mem_insert.mp b).resolve_left (by rintro rfl;exact z a)⟩

lemma secondSource (h : Nice S R 7) (ds : D ⊆ S) (dc : D.card ≤ 14) (dn : D.Nonempty) :
    ∃ u ∈ D, (D.filter (fun v => u ∈ R v)).card ≤ 1 := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have od : ∀ x ∈ D, 2 ≤ (A x).card :=
    fun x hx => Nat.lt_of_not_ge (fun t => no ⟨x,hx,t⟩)
  have good : Nice D A 7 := by
    refine ⟨dn,fun x hx => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (od x hx)),
      fun _ _ => filter_subset _ _,?_⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have eq : debt D A 2 = 0 :=
    sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (od _ hx))
  have := shen (k:=2) (L:=7) (by decide) (by decide) D A good
  rw [rank,eq] at this;omega

lemma shaveThree (h : Nice S R 7) (ds : D ⊆ S) (dc : D.card ≤ 14) (jd : j ≤ D.card) :
    ∃ U ⊆ D, U.card = j ∧ fee R D U + (D.card-j-7) ≤ D.card-7 := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [fee]⟩
  | succ j ih =>
    obtain ⟨U,us,nu,bd⟩ := ih (by omega)
    have cn : (D \ U).card = D.card - j := by rw [card_sdiff_of_subset us,nu]
    have np : (D \ U).Nonempty := card_pos.mp (by omega)
    have vs : D \ U ⊆ S := sdiff_subset.trans ds
    suffices ∃ u ∈ D \ U, ((D \ U).filter (fun v => u ∈ R v)).card +
        (D.card-(j+1)-7) ≤ D.card-j-7 by
      obtain ⟨u,hu,hu'⟩ := this
      obtain ⟨ud,uu⟩ := mem_sdiff.mp hu
      refine ⟨insert u U,insert_subset ud us,by rw [card_insert_of_notMem uu,nu],?_⟩
      have := feeAdd R D U u
      omega
    by_cases big : 7 < (D \ U).card
    · obtain ⟨u,hu,le⟩ := secondSource h vs (by omega) np
      exact ⟨u,hu,by omega⟩
    obtain ⟨u,hu,empty⟩ := source h vs (by omega) np
    have eq : (D \ U).filter (fun v => u ∈ R v) = ∅ := by
      ext v
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun a => empty v a.1 a.2
    exact ⟨u,hu,by rw [eq,card_empty]; omega⟩

lemma trimFee (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (mx : X.card ≤ 27) (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 6-Y.card) (hy : Y.card ≤ 6) (jc : j ≤ 3)
    (sm : X.card - j + (D.card-j)*(Y.card-3) + fee R D U ≤ 30) :
    30 ≤ X.card-j + (D.card-j)*(Y.card-3) + fee R D U ∧
      25 ≤ X.card-j + (D.card-j) := by
  let A := X \ U
  let B := D \ U
  let T := fun v => R v ∩ A
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : B.card = D.card - j := by rw [show B = D \ U from rfl,card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have ba : B ⊆ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have outer : ∀ v ∈ A, v ∉ B → 4 ≤ (T v).card := by
    intro v hv nv
    have vz : v ∉ D := fun vd => nv (mem_sdiff.mpr ⟨vd,(mem_sdiff.mp hv).2⟩)
    have le : R v ⊆ T v ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 vz hw,wu⟩⟩))
    have bd := (card_le_card le).trans (card_union_le _ _)
    have := sp _ (ins hv)
    omega
  have inner : ∀ v ∈ B, 7 ≤ (T v).card + (R v ∩ U).card + Y.card := by
    intro v hv
    have sub : R v ⊆ (T v ∪ (R v ∩ U)) ∪ Y := by
      intro w hw
      rcases mem_union.mp (thin v (mem_sdiff.mp (ba hv)).1 hw) with t|t
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        by_cases wu : w ∈ U
        · exact .inr (mem_inter.mpr ⟨hw,wu⟩)
        exact .inl (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨t,wu⟩⟩)
      · exact mem_union.mpr (.inr t)
    exact (sp _ (ins (ba hv))).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
  have atmost : ∀ v ∈ B, (R v ∩ U).card ≤ fee R D U := by
    intro v hv
    exact single_le_sum (s:=B) (f:= fun w => (R w ∩ U).card) (by intros;omega) hv
  have apos : ∀ v ∈ A, (T v).Nonempty := by
    intro v hv
    apply card_pos.mp
    by_cases vd : v ∈ B
    · have := inner v vd
      have := atmost v vd
      omega
    have := outer v hv vd;omega
  have subN := h.subset ins an apos
  have dc : debt A T 4 ≤ (D.card-j)*(Y.card-3) + fee R D U := by
    have eq : ∑ v ∈ B, (4-(T v).card) = debt A T 4 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 4-(T v).card ≤ (Y.card-3) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=4) (L:=7) (by decide) (by decide) A T subN
  unfold rank at bound
  have paid := rigid subN ba outer (by change A.card + debt A T 4 ≤ 30; omega)
  change debt A T 4 ≤ 5 + B.card at paid
  omega

lemma forceMiddle (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (bd : D.card+Y.card+1 ≤ 2*7) (hy : Y.card ≤ 6)
    (sm : X.card+1+Y.card ≤ 28) : False := by
  by_cases small : Y.card ≤ 3
  · have eq : fee R D ∅ = 0 := by simp [fee]
    have hh := trimFee h sp sb dx ne pos thin old (by omega) (empty_subset _) (card_empty : (∅ : Finset V).card = 0)
      (by omega) hy (by decide)
    rw [show Y.card-3=0 by omega,Nat.mul_zero] at hh
    omega
  let j := min D.card 3
  obtain ⟨U,us,nu,free⟩ := shaveThree (j:=j) h (dx.trans sb) (by omega) (min_le_left _ _)
  have h0 := trimFee h sp sb dx ne pos thin old (by omega) us nu (by omega) hy (min_le_right _ _)
  dsimp [j] at h0
  have e : Y.card = 4 ∨ Y.card = 5 ∨ Y.card = 6 := by omega
  rcases e with e|e|e <;> rw [e] at h0 <;> simp only [show 4-3=(1:ℕ) by decide,show 5-3=(2:ℕ) by decide,show 6-3=(3:ℕ) by decide] at h0 <;> omega

lemma expFull (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 7)
    (small : (ball S R x (i+2)).card ≤ 7*((7+1)/2)) :
    7 ≤ (shell S R x (i+1)).card ∨ 2*7 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*7 := by
    have hn : ¬ 2*7 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩
  have hy : Y.card ≤ 6 := Nat.le_of_not_gt (fun e => no (.inl e))
  apply forceMiddle h sp sx dx ne pos thin old bd hy
  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  omega

lemma layerFull (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 7)
    (small : (ball S R x (i+1)).card ≤ 7*((7+1)/2)) :
    1 + 7*(i+1) + ((shell S R x i).card-7) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 7 (i+1)]
    rcases expFull h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFull (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (7+1)/2) :
    1 + 7*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 7*((7+1)/2)
  · have := layerFull h sp hx (by omega) small; omega
  omega

lemma pairsFull (h : Nice S R 7) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (du : i+1+(j+1) = 7) (qi : i+1 ≤ (7+1)/2) (qj : j+1 ≤ (7+1)/2) :
    7 * 7 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFull h sp hx qi) (coverFull h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma seven (h : Nice S R 7) (od : ∀ v ∈ S, 7 ≤ (R v).card) :
    7 * 7 < S.card := by
  exact pairsFull (i:=7/2-1) (j:=7-(7/2)-1) h od (by omega) (by omega) (by omega)



end Shen.Mid


namespace Shen
namespace Six
open Finset
open scoped Classical
open Shen.High (revWalk source shave)
open Shen.Mid (fee feeAdd)
variable {V : Type} {S X D U Y H : Finset V} {R : V → Finset V}
  {L k p q d i j c : ℕ} {x y z o : V}

lemma volumes (h : Nice S R L) (hx : x ∈ S) (il : i ≤ L) : i+1 ≤ (ball S R x i).card := by
  generalize i = r at *
  obtain ⟨y,_,f,hf,_,hw⟩ := h.path hx r
  have ins : ∀ i ≤ r, f i ∈ S := by
    intro i hi
    exact h.loc hx (show Walk R i x (f i) from ⟨f,hf,rfl,fun j hj => hw j (by omega)⟩)
  have lt : ∀ i j : ℕ, i < j → j ≤ r → f i ≠ f j := by
    intro i j a b eq
    apply h.2.2.2 _ (ins i (by omega)) (j-i) (by omega) (by omega)
    exact ⟨fun t => f (i+t),by simp,by change f (i+(j-i)) = f i; rw [show i+(j-i) = j by omega,eq],
      fun t ht => by change f (i+(t+1)) ∈ R (f (i+t)); rw [← Nat.add_assoc];exact hw _ (by omega)⟩
  have sub : (range (r+1)).image f ⊆ ball S R x r := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hr := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨ins i hr,i,hr,f,hf,rfl,fun j hj => hw j (by omega)⟩
  have le := card_le_card sub
  rw [card_image_of_injOn,card_range] at le
  · exact le
  · intro i hi j hj he
    simp only [mem_coe,mem_range] at hi hj
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (lt i j a (by omega) he)
    · exact a
    · exact False.elim (lt j i a (by omega) he.symm)


noncomputable def back (D : Finset V) (R : V → Finset V) (v : V) :=
  D.filter (fun u => v ∈ R u)

lemma revNice (h : Nice S R L) (ds : D ⊆ S) (dn : D.Nonempty)
    (pos : ∀ v ∈ D, (back D R v).Nonempty) :
    Nice D (back D R) L := by
  refine ⟨dn,pos,fun _ _ => filter_subset _ _,?_⟩
  intro v hv d a b w
  exact h.2.2.2 _ (ds hv) d a b (revWalk _ w (fun _ _ t => (mem_filter.mp t).2))

lemma revNear (n : Near (back D R) i x y) : Near R i y x := by
  obtain ⟨d,hd,w⟩ := n
  exact ⟨d,hd,revWalk _ w (fun _ _ t => (mem_filter.mp t).2)⟩

lemma isolate (h : Nice S R 6) (ds : D ⊆ S)
    (xD : x ∈ D)
    (xy : y ∈ R x) (r : ℕ) (ry : Near R r y z)
    (ip : i+r+2 ≤ 6) : Disjoint (R z) (ball D (back D R) x i) := by
  apply disjoint_left.mpr
  intro u hu ub
  obtain ⟨s,hs,v⟩ := revNear (mem_filter.mp ub).2
  obtain ⟨a,ha,w⟩ := ry
  exact h.2.2.2 x (ds xD) (1+a+1+s) (by omega) (by omega)
    ((((edge xy).join w).join (edge hu)).join v)

lemma cyclicLow (h : Nice S R 6) (ds : D ⊆ S) (dc : D.card = 7)
    (hd : Nice D (back D R) 6) (xD : x ∈ D) : (R x ∩ D).card ≤ 1 := by
  let P := ball D (back D R) x 5
  have le : 6 ≤ P.card := volumes hd xD (by decide : 5 ≤ 6)
  have dis : Disjoint (R x ∩ D) P := by
    apply disjoint_left.mpr
    intro y hy yb
    obtain ⟨s,hs,v⟩ := revNear (mem_filter.mp yb).2
    exact h.2.2.2 x (ds xD) (1+s) (by omega) (by omega)
      ((edge (mem_inter.mp hy).1).join v)
  have b := card_le_card (show (R x ∩ D) ∪ P ⊆ D from
    union_subset inter_subset_right (filter_subset _ _))
  rw [card_union_of_disjoint dis] at b
  omega

lemma cyclicBackLow (h : Nice S R 6) (ds : D ⊆ S) (dc : D.card = 7)
    (hd : Nice D (back D R) 6) (xD : x ∈ D) : (back D R x).card ≤ 1 := by
  have od : ∀ v ∈ D, (R v ∩ D).Nonempty := by
    intro v hv
    by_contra no
    have b : (D.erase v).card = 6 := by rw [card_erase_of_mem hv,dc]
    have t : Nice (D.erase v) (back D R) 6 := by
      refine ⟨card_pos.mp (by omega),fun u hu => hd.2.1 _ (mem_erase.mp hu).2,?_,
        fun u hu => hd.2.2.2 _ (mem_erase.mp hu).2⟩
      intro u hu w hw
      obtain ⟨wd,uw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨by intro e;subst w;exact no ⟨u,mem_inter.mpr
        ⟨uw,(mem_erase.mp hu).2⟩⟩,wd⟩
    have := t.growth;omega
  let T := fun v => R v ∩ D
  let P := ball D T x 5
  have n := h.subset ds hd.1 od
  have le : 6 ≤ P.card := volumes n xD (by decide : 5 ≤ 6)
  have dis : Disjoint (back D R x) P := by
    apply disjoint_left.mpr
    intro y hy yb
    obtain ⟨s,hs,v⟩ := (mem_filter.mp yb).2
    exact n.2.2.2 x xD (s+1) (by omega) (by omega)
      (v.join (edge (mem_inter.mpr ⟨(mem_filter.mp hy).2,xD⟩)))
  have b := card_le_card (show (back D R x) ∪ P ⊆ D from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at b
  omega

lemma secondSource (h : Nice S R 6) (ds : D ⊆ S) (dc : D.card ≤ 12) (dn : D.Nonempty) :
    ∃ u ∈ D, (D.filter (fun v => u ∈ R v)).card ≤ 1 := by
  by_contra no
  let A := fun x => D.filter fun v => x ∈ R v
  have od : ∀ x ∈ D, 2 ≤ (A x).card :=
    fun x hx => Nat.lt_of_not_ge (fun t => no ⟨x,hx,t⟩)
  have good : Nice D A 6 := by
    refine ⟨dn,fun x hx => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (od x hx)),
      fun _ _ => filter_subset _ _,?_⟩
    intro x hx d hd dl w
    exact h.2.2.2 _ (ds hx) d hd dl (revWalk A w (fun _ _ t => (mem_filter.mp t).2))
  have eq : debt D A 2 = 0 :=
    sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (od _ hx))
  have := shen (k:=2) (L:=6) (by decide) (by decide) D A good
  rw [rank,eq] at this;omega

lemma feePair (R : V → Finset V) (D : Finset V) (u v : V)
    (a : ∀ x ∈ D, u ∈ R x → x = v)
    (b : (back (D.erase u) R v).card ≤ 1) :
    fee R D {v,u} ≤ 1 := by
  have sub : D \ {v,u} ⊆ D.erase u := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2
      (mem_insert_of_mem (mem_singleton.mpr e)),(mem_sdiff.mp hx).1⟩
  apply le_trans _ b
  unfold back
  rw [card_filter]
  unfold fee
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros;omega))
  apply sum_le_sum
  intro x hx
  have xu : u ∉ R x := fun hu => (mem_sdiff.mp hx).2
    (mem_insert.mpr (.inl (a x (mem_sdiff.mp hx).1 hu)))
  by_cases z : v ∈ R x
  · rw [ite_eq_left z]
    have sb : R x ∩ {v,u} ⊆ {v} := by
      intro y hy
      obtain ⟨t,w⟩ := mem_inter.mp hy
      exact mem_singleton.mpr ((mem_insert.mp w).resolve_right
        (fun e => xu (mem_singleton.mp e ▸ t)))
    exact (card_le_card sb).trans (by simp)
  have e : R x ∩ {v,u} = ∅ := by
    ext y
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨t,rfl|rfl⟩
    · exact z t
    · exact xu t
  rw [e,card_empty];omega

lemma freeOne (h : Nice S R 6) (ds : D ⊆ S) (us : U ⊆ D)
    (bd : (D \ U).card ≤ 6) (lt : U.card < D.card) :
    ∃ W ⊆ D, W.card = U.card+1 ∧ fee R D W ≤ fee R D U := by
  have hc := card_sdiff_of_subset us
  obtain ⟨u,hu,f⟩ := source h (sdiff_subset.trans ds) bd (card_pos.mp (by omega))
  obtain ⟨ud,uu⟩ := mem_sdiff.mp hu
  have e : (D \ U).filter (fun v => u ∈ R v) = ∅ := by
    ext v
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun t => f v t.1 t.2
  have fee' := feeAdd R D U u
  rw [e,card_empty,Nat.add_zero] at fee'
  exact ⟨insert u U,insert_subset ud us,card_insert_of_notMem uu,fee'⟩

lemma pairEight (h : Nice S R 6) (ds : D ⊆ S) (dc : D.card = 8) :
    ∃ W ⊆ D, W.card = 2 ∧ fee R D W ≤ 1 := by
  obtain ⟨u,ud,le⟩ := secondSource h ds (by omega) (card_pos.mp (by omega))
  have ec : (D.erase u).card = 7 := by rw [card_erase_of_mem ud,dc]
  have e : D \ {u} = D.erase u := by ext; simp [and_comm]
  have su : ({u} : Finset V) ⊆ D := singleton_subset_iff.mpr ud
  have os : fee R D {u} ≤ 1 := by
    have hd := feeAdd R D ∅ u
    have nz : fee R D ∅ = 0 := by simp [fee]
    rw [nz,Nat.zero_add,sdiff_empty] at hd
    exact hd.trans le
  by_cases alive : ∀ v ∈ D.erase u, (back (D.erase u) R v).Nonempty
  · have ny := revNice h ((erase_subset _ _).trans ds) (card_pos.mp (by omega)) alive
    obtain ⟨v,vd,hv⟩ : ∃ v ∈ D.erase u, ∀ x ∈ D, u ∈ R x → x = v := by
      by_cases yes : ∃ v ∈ D, u ∈ R v
      · obtain ⟨v,vd,uv⟩ := yes
        have ne : v ≠ u := by rintro rfl;exact h.2.2.2 _ (ds vd) 1 (by decide) (by decide) (edge uv)
        exact ⟨v,mem_erase.mpr ⟨ne,vd⟩,fun x xd ux =>
          card_le_one.mp le x (mem_filter.mpr ⟨xd,ux⟩) v (mem_filter.mpr ⟨vd,uv⟩)⟩
      obtain ⟨v,vd⟩ := ny.1
      exact ⟨v,vd,fun x xd ux => False.elim (yes ⟨x,xd,ux⟩)⟩
    obtain ⟨neq,vd'⟩ := mem_erase.mp vd
    exact ⟨{v,u},insert_subset vd' su,by simp [neq],
      feePair _ _ _ _ hv (cyclicBackLow h ((erase_subset _ _).trans ds) ec ny vd)⟩
  obtain ⟨v,neg⟩ := not_forall.mp alive
  have vd : v ∈ D.erase u := by by_contra n;exact neg (fun a => False.elim (n a))
  have z : back (D.erase u) R v = ∅ := not_nonempty_iff_eq_empty.mp (fun a => neg (fun _ => a))
  obtain ⟨neq,vd'⟩ := mem_erase.mp vd
  have add := feeAdd R D {u} v
  unfold back at z
  rw [e,z,card_empty,Nat.add_zero] at add
  exact ⟨{v,u},insert_subset vd' su,by simp [neq],add.trans os⟩

lemma trimFee (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (sb : X ⊆ S) (dx : D ⊆ X)
    (ne : X.Nonempty) (pos : ∀ v ∈ X, (R v ∩ X).Nonempty)
    (thin : ∀ v ∈ X, R v ⊆ X ∪ Y) (old : ∀ v ∈ X, v ∉ D → R v ⊆ X)
    (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 6-Y.card) (hy : Y.card ≤ 6) (jc : j ≤ 3) :
    24 < X.card - j + ((D.card-j)*(Y.card-3) + fee R D U - 1) := by
  let A := X \ U
  let B := D \ U
  let T := fun v => R v ∩ A
  have ux := us.trans dx
  have na : A.card = X.card - j := by rw [show A = X \ U from rfl,card_sdiff_of_subset ux,nu]
  have nd : B.card = D.card - j := by rw [show B = D \ U from rfl,card_sdiff_of_subset us,nu]
  have bl := (h.subset sb ne pos).growth
  have an : A.Nonempty := card_pos.mp (by omega)
  have ins : A ⊆ S := sdiff_subset.trans sb
  have ba : B ⊆ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨dx (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have outer : ∀ v ∈ A, v ∉ B → 4 ≤ (T v).card := by
    intro v hv nv
    have vz : v ∉ D := fun vd => nv (mem_sdiff.mpr ⟨vd,(mem_sdiff.mp hv).2⟩)
    have le : R v ⊆ T v ∪ U := by
      intro w hw
      by_cases wu : w ∈ U
      · exact mem_union.mpr (.inr wu)
      exact mem_union.mpr (.inl (mem_inter.mpr
        ⟨hw,mem_sdiff.mpr ⟨old v (mem_sdiff.mp hv).1 vz hw,wu⟩⟩))
    have bd := (card_le_card le).trans (card_union_le _ _)
    have := sp _ (ins hv)
    omega
  have inner : ∀ v ∈ B, 7 ≤ (T v).card + (R v ∩ U).card + Y.card := by
    intro v hv
    have sub : R v ⊆ (T v ∪ (R v ∩ U)) ∪ Y := by
      intro w hw
      rcases mem_union.mp (thin v (mem_sdiff.mp (ba hv)).1 hw) with t|t
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        by_cases wu : w ∈ U
        · exact .inr (mem_inter.mpr ⟨hw,wu⟩)
        exact .inl (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨t,wu⟩⟩)
      · exact mem_union.mpr (.inr t)
    exact (sp _ (ins (ba hv))).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
  have atmost : ∀ v ∈ B, (R v ∩ U).card ≤ fee R D U := by
    intro v hv
    exact single_le_sum (s:=B) (f:= fun w => (R w ∩ U).card) (by intros;omega) hv
  have apos : ∀ v ∈ A, (T v).Nonempty := by
    intro v hv
    apply card_pos.mp
    by_cases vd : v ∈ B
    · have := inner v vd
      have := atmost v vd
      omega
    have := outer v hv vd;omega
  have subN := h.subset ins an apos
  have dc : debt A T 4 ≤ (D.card-j)*(Y.card-3) + fee R D U := by
    have eq : ∑ v ∈ B, (4-(T v).card) = debt A T 4 :=
      sum_subset ba (fun v hv nv => Nat.sub_eq_zero_of_le (outer _ hv nv))
    have le : ∀ v ∈ B, 4-(T v).card ≤ (Y.card-3) + (R v ∩ U).card := by
      intro v hv
      have := inner v hv;omega
    have t := sum_le_sum le
    rw [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nd] at t
    exact t
  have bound := shen (k:=4) (L:=6) (by decide) (by decide) A T subN
  unfold rank at bound
  omega

lemma tripleCut (h : Nice S R 6) (ds : D ⊆ S) (dc : D.card ≤ 8) (dn : 3 ≤ D.card) :
    ∃ W ⊆ D, W.card = 3 ∧ fee R D W ≤ 1 := by
  by_cases e : D.card = 8
  · obtain ⟨U,us,nu,le⟩ := pairEight h ds e
    obtain ⟨W,ws,nw,wf⟩ := freeOne h ds us (by rw [card_sdiff_of_subset us];omega) (by omega)
    exact ⟨W,ws,by omega,wf.trans le⟩
  obtain ⟨u,ud,le⟩ := secondSource h ds (by omega) (card_pos.mp (by omega))
  have us := singleton_subset_iff.mpr ud
  have f : fee R D {u} ≤ 1 := by
    have hd := feeAdd R D ∅ u
    have nz : fee R D ∅ = 0 := by simp [fee]
    rw [nz,Nat.zero_add,sdiff_empty] at hd
    exact hd.trans le
  obtain ⟨U,us,nu,le⟩ := freeOne h ds us
    (by rw [card_sdiff_of_subset us,card_singleton];omega) (by rw [card_singleton];omega)
  rw [card_singleton] at nu
  obtain ⟨W,ws,nw,wf⟩ := freeOne h ds us (by rw [card_sdiff_of_subset us];omega) (by omega)
  exact ⟨W,ws,by omega,wf.trans (le.trans f)⟩

lemma feeZero (_us : U ⊆ D) (free : ∀ v ∈ D, v ∉ U → Disjoint (R v) U) :
    fee R D U = 0 := by
  apply sum_eq_zero
  intro v hv
  obtain ⟨a,b⟩ := mem_sdiff.mp hv
  rw [disjoint_iff_inter_eq_empty.mp (free _ a b),card_empty]

lemma oneCut (_h : Nice S R 6) (_ds : D ⊆ S)
    (weak : ¬ ∀ v ∈ D, (back D R v).Nonempty) :
    ∃ u ∈ D, fee R D {u} = 0 := by
  obtain ⟨v,neg⟩ := not_forall.mp weak
  have vd : v ∈ D := by by_contra n;exact neg (fun a => False.elim (n a))
  refine ⟨v,vd,feeZero (singleton_subset_iff.mpr vd) ?_⟩
  intro u ud _;apply disjoint_left.mpr
  intro w hw t
  have wv := mem_singleton.mp t
  subst w
  exact neg (fun _ => ⟨u,mem_filter.mpr ⟨ud,hw⟩⟩)

lemma expFive (h : Nice S R 6) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 6)
    (small : (ball S R x (i+2)).card ≤ 5*((6+1)/2)) :
    5 ≤ (shell S R x (i+1)).card ∨ 2*5 ≤ (shell S R x i).card + (shell S R x (i+1)).card ∨
    ∃ v ∈ shell S R x i, (R v).card ≤ (shell S R x (i+1)).card := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  by_contra no
  have bd : D.card + Y.card + 1 ≤ 2*5 := by
    have hn : ¬ 2*5 ≤ D.card + Y.card := fun hh => no (.inr (.inl hh))
    omega
  have pos : ∀ v ∈ X, (R v ∩ X).Nonempty := by
    intro v hv
    by_cases dv : v ∈ D
    · by_contra hn
      have sub : R v ⊆ Y := by
        intro w hw
        exact (mem_union.mp (thin v hv hw)).resolve_left (fun hm => hn ⟨w,mem_inter.mpr ⟨hw,hm⟩⟩)
      exact no (.inr (.inr ⟨v,dv,card_le_card sub⟩))
    obtain ⟨w,hw⟩ := h.2.1 v (sx hv)
    exact ⟨w,mem_inter.mpr ⟨hw,old v hv dv hw⟩⟩

  have cx : X.card = (ball S R x (i+1)).card - 1 := card_erase_of_mem (ballX R hx (i+1))
  have px := card_pos.mpr ne
  have step : (ball S R x (i+2)).card = Y.card + (ball S R x (i+1)).card :=
    numShell S R x (i+1)
  have ll := Shen.High.trimFull (j:=0) (c:=1) h sp sx dx ne pos thin old
    (empty_subset _) rfl (by simp) (by decide) (by decide) (by decide)
    (shen (by decide) (by decide))
  rw [Nat.sub_zero,Nat.sub_zero] at ll
  have hy : Y.card ≤ 4 := Nat.le_of_not_gt (fun e => no (.inl e))
  by_cases e : Y.card ≤ 1
  · rw [show Y.card-1=0 by omega,Nat.mul_zero] at ll;omega
  have hh : Y.card = 2 ∨ Y.card = 3 ∨ Y.card = 4 := by omega
  rcases hh with t|t|t <;> rw [t] at ll <;>
    simp only [show 2-1=(1:ℕ) by decide,show 3-1=(2:ℕ) by decide,show 4-1=(3:ℕ) by decide] at ll <;> omega

lemma layerFive (h : Nice S R 6) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ 6)
    (small : (ball S R x (i+1)).card ≤ 5*((6+1)/2)) :
    1 + 5*(i+1) + ((shell S R x i).card-5) ≤ (ball S R x (i+1)).card := by
  induction i with
  | zero =>
    obtain ⟨h0,h1⟩ := headBall h hx hi
    rw [numShell,h1,h0,Nat.mul_one]
    have base := sp x hx
    omega
  | succ i ih =>
    have count := numShell S R x (i+1)
    have prev := ih (by omega) (by omega)
    rw [Nat.mul_succ 5 (i+1)]
    rcases expFive h sp hx hi small with hb|hb|⟨v,hv,le⟩
    · omega
    · omega
    have val := sp v (mem_filter.mp (mem_sdiff.mp hv).1).1
    omega

lemma coverFive (h : Nice S R 6) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+1 ≤ (6+1)/2) :
    1 + 5*(i+1) ≤ (ball S R x (i+1)).card := by
  by_cases small : (ball S R x (i+1)).card ≤ 5*((6+1)/2)
  · have := layerFive h sp hx (by omega) small; omega
  omega

lemma pairsFive (h : Nice S R 6) (sp : ∀ v ∈ S, 5 ≤ (R v).card)
    (du : i+1+(j+1) = 6) (qi : i+1 ≤ (6+1)/2) (qj : j+1 ≤ (6+1)/2) :
    5 * 6 < S.card := by
  have low := sum_le_sum (s := S) (fun x hx => Nat.add_le_add
      (coverFive h sp hx qi) (coverFive h sp hx qj))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R (j+1)] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx du.le)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

lemma five (h : Nice S R 6) (od : ∀ v ∈ S, 5 ≤ (R v).card) :
    5 * 6 < S.card := by
  exact pairsFive (i:=6/2-1) (j:=6-(6/2)-1) h od (by omega) (by omega) (by omega)


structure Patch (S : Finset V) (R : V → Finset V) (X D Y : Finset V) : Prop where
  h : Nice S R 6
  sp : ∀ v ∈ S, 7 ≤ (R v).card
  sb : X ⊆ S
  dx : D ⊆ X
  ne : X.Nonempty
  thin : ∀ v ∈ X, R v ⊆ X ∪ Y
  old : ∀ v ∈ X, v ∉ D → R v ⊆ X
  hy : Y.card ≤ 6

lemma Patch.inside (p : Patch S R X D Y) (vx : x ∈ X) :
    7 ≤ (R x ∩ X).card + Y.card := by
  have su : R x ⊆ (R x ∩ X) ∪ Y := by
    intro w hw
    rcases mem_union.mp (p.thin x vx hw) with a|b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hw,a⟩))
    exact mem_union.mpr (.inr b)
  exact (p.sp _ (p.sb vx)).trans ((card_le_card su).trans (card_union_le _ _))

lemma Patch.pos (p : Patch S R X D Y) (v : V) (vx : v ∈ X) :
    (R v ∩ X).Nonempty := by
  have := p.inside vx
  have := p.hy
  exact card_pos.mp (by omega)

lemma Patch.full (p : Patch S R X D Y) (sm : X.card ≤ 28) : 3 ≤ Y.card := by
  by_contra no
  have good := p.h.subset p.sb p.ne p.pos
  have d : ∀ v ∈ X, 5 ≤ (R v ∩ X).card := by
    intro v hv
    have := p.inside hv; omega
  have := five good d
  omega

lemma Patch.cut (p : Patch S R X D Y) (us : U ⊆ D) (nu : U.card = j)
    (hc : fee R D U ≤ 6-Y.card) (jc : j ≤ 3) :
    24 < X.card - j + ((D.card-j)*(Y.card-3) + fee R D U - 1) :=
  trimFee p.h p.sp p.sb p.dx p.ne p.pos p.thin p.old us nu hc p.hy jc

lemma Patch.noCut (p : Patch S R X D Y) : 24 < X.card + (D.card*(Y.card-3)-1) := by
  have zero : fee R D ∅ = 0 := by simp [fee]
  have t := p.cut (empty_subset _) (card_empty : (∅ : Finset V).card = 0)
    (by omega) (by decide)
  rw [zero,Nat.add_zero,Nat.sub_zero,Nat.sub_zero] at t
  exact t

lemma Patch.shave (p : Patch S R X D Y) (dl : D.card ≤ 6) (jd : j ≤ D.card)
    (jc : j ≤ 3) :
    24 < X.card-j + ((D.card-j)*(Y.card-3)-1) := by
  obtain ⟨U,us,nu,free⟩ := Shen.High.shave p.h (p.dx.trans p.sb) dl jd
  have eq := feeZero us free
  have t := p.cut us nu (by omega) jc
  rw [eq,Nat.add_zero] at t;exact t

lemma Patch.fourth (p : Patch S R X D Y)
    (sum : X.card + Y.card ≤ 28) (bd : D.card + Y.card ≤ 9)
    (ex : D.card = 0 → Y.card = 0) : False := by
  have low := p.full (by omega)
  have dn : 1 ≤ D.card := by
    by_contra no
    have := ex (by omega);omega
  have cap := p.hy
  have t := p.shave (j:=min D.card 3) (by omega) (min_le_left _ _) (min_le_right _ _)
  have e : Y.card = 3 ∨ Y.card = 4 ∨ Y.card = 5 ∨ Y.card = 6 := by omega
  rcases e with e|e|e|e <;> rw [e] at t <;>
    simp only [show 3-3=(0:ℕ) by decide,show 4-3=(1:ℕ) by decide,
      show 5-3=(2:ℕ) by decide,show 6-3=(3:ℕ) by decide] at t <;> omega

lemma Patch.classify (p : Patch S R X D Y) (mx : X.card+Y.card ≤ 20)
    (bd : D.card+Y.card ≤ 13) :
    D.card = 7 ∧ Y.card = 6 ∧ Nice D (back D R) 6 := by
  have cap := p.hy
  have t := p.noCut
  have low : 5 ≤ Y.card := by
    by_contra no
    by_cases sm : Y.card ≤ 3
    · rw [show Y.card-3=0 by omega,Nat.mul_zero] at t;omega
    rw [show Y.card-3=1 by omega,Nat.mul_one] at t;omega
  have dn : 3 ≤ D.card := by
    by_contra no
    have := Nat.mul_le_mul (show D.card ≤ 2 by omega) (show Y.card-3 ≤ 3 by omega)
    omega
  have six : Y.card = 6 := by
    by_contra no
    obtain ⟨U,us,nu,cc⟩ := tripleCut p.h (p.dx.trans p.sb) (by omega) dn
    have b := p.cut us nu (by omega) (by decide)
    rw [show Y.card-3=2 by omega] at b; omega
  have seven : D.card = 7 := by
    by_contra no
    have b := p.shave (j:=3) (by omega) dn le_rfl
    rw [show Y.card-3=3 by omega] at b; omega
  refine ⟨seven,six,revNice p.h (p.dx.trans p.sb) (card_pos.mp (by omega)) ?_⟩
  by_contra weak
  obtain ⟨u,ud,cc⟩ := oneCut p.h (p.dx.trans p.sb) weak
  have su := singleton_subset_iff.mpr ud
  obtain ⟨U,us,nu,le⟩ := freeOne p.h (p.dx.trans p.sb) su
    (by rw [card_sdiff_of_subset su,card_singleton];omega) (by rw [card_singleton];omega)
  rw [card_singleton] at nu
  obtain ⟨W,ws,nw,wf⟩ := freeOne p.h (p.dx.trans p.sb) us
    (by rw [card_sdiff_of_subset us];omega) (by omega)
  have b := p.cut ws (show W.card=3 by omega) (by omega) (by decide)
  rw [show Y.card-3=3 by omega] at b;omega

lemma ringBarrier (p : Patch S R X D Y) (dc : D.card = 7) (hd : Nice D (back D R) 6)
    (mx : X.card ≤ 14) (xd : x ∈ D) (xy : y ∈ R x) : y ∉ X \ D := by
  intro yH
  let H := X \ D
  have ds := p.dx.trans p.sb
  have hs : H ⊆ S := sdiff_subset.trans p.sb
  have hc : H.card ≤ 7 := by
    rw [show H = X \ D from rfl,card_sdiff_of_subset p.dx];omega
  have reach : ∀ z ∈ H, ∀ r a : ℕ, Near R r y z → a+r+2 ≤ 6 →
      a+1 ≤ (R z ∩ H).card := by
    intro z zh r a ry ip
    let F := ball D (back D R) x a
    have fs : F ⊆ D := filter_subset _ _
    have more : a+1 ≤ F.card := volumes hd xd (by omega)
    have dis : Disjoint (R z ∩ D) F := (isolate p.h ds xd xy r ry ip).mono_left inter_subset_left
    have count := card_le_card (show (R z ∩ D) ∪ F ⊆ D from union_subset inter_subset_right fs)
    rw [card_union_of_disjoint dis] at count
    obtain ⟨zx,zn⟩ := mem_sdiff.mp zh
    have cash : R z ⊆ (R z ∩ H) ∪ (R z ∩ D) := by
      intro v hv
      by_cases vd : v ∈ D
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,vd⟩))
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨p.old z zx zn hv,vd⟩⟩))
    have le := (card_le_card cash).trans (card_union_le _ _)
    have := p.sp _ (hs zh)
    omega
  let J := R y ∩ H
  have jh : J ⊆ H := inter_subset_right
  have nj : 5 ≤ J.card := reach y yH 0 4 (Near.self _ _ _) (by decide)
  have hdj : (H \ J).card ≤ 2 := by rw [card_sdiff_of_subset jh];omega
  have od : ∀ v ∈ J, 2 ≤ (R v ∩ J).card := by
    intro v hv
    have d := reach v (jh hv) 1 3 ⟨1,le_rfl,edge (mem_inter.mp hv).1⟩ (by decide)
    have sb : R v ∩ H ⊆ (R v ∩ J) ∪ (H \ J) := by
      intro u hu
      obtain ⟨ur,uh⟩ := mem_inter.mp hu
      by_cases uj : u ∈ J
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ur,uj⟩))
      exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨uh,uj⟩))
    have := (card_le_card sb).trans (card_union_le _ _)
    omega
  have good := p.h.subset (jh.trans hs) (card_pos.mp (by omega))
     (fun v hv => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (od _ hv)))
  have low := shen (k:=2) (L:=6) (by decide) (by decide) J _ good
  have z : debt J (fun v => R v ∩ J) 2 = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (od v hv))
  rw [rank,z] at low
  have := card_le_card jh
  omega

lemma ringExit (p : Patch S R X D Y) (dc : D.card = 7) (hd : Nice D (back D R) 6)
    (mx : X.card ≤ 14) (xd : x ∈ D) : Y ⊆ R x := by
  have le := cyclicLow p.h (p.dx.trans p.sb) dc hd xd
  have ss : R x ⊆ (R x ∩ D) ∪ (R x ∩ Y) := by
    intro v hv
    rcases mem_union.mp (p.thin x (p.dx xd) hv) with a|b
    · have vd : v ∈ D := by
        by_contra no
        exact ringBarrier p dc hd mx xd hv (mem_sdiff.mpr ⟨a,no⟩)
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,vd⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,b⟩))
  have le' := (card_le_card ss).trans (card_union_le _ _)
  have := p.sp _ (p.sb (p.dx xd))
  have := p.hy
  have eq : R x ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp eq

lemma ringEntry (p : Patch S R X D Y) (dc : D.card = 7) (mx : X.card ≤ 14)
    (vx : x ∈ X) (nd : x ∉ D) : ∃ u ∈ D, u ∈ R x := by
  by_contra no
  have sub : insert x (R x) ⊆ X \ D := by
    intro v hv
    rcases mem_insert.mp hv with rfl|e
    · exact mem_sdiff.mpr ⟨vx,nd⟩
    exact mem_sdiff.mpr ⟨p.old _ vx nd e,fun d => no ⟨v,d,e⟩⟩
  have le := card_le_card sub
  have nx : x ∉ R x := fun hx => p.h.2.2.2 x (p.sb vx) 1 (by decide) (by decide) (edge hx)
  rw [card_insert_of_notMem nx,card_sdiff_of_subset p.dx] at le
  have := p.sp x (p.sb vx)
  omega

noncomputable def wave (R : V → Finset V) (Y : Finset V) : ℕ → Finset V
  | 0 => Y
  | i+1 => wave R Y i ∪ (wave R Y i).biUnion R

lemma wUp (R : V → Finset V) (Y : Finset V) (i : ℕ) :
    wave R Y i ⊆ wave R Y (i+1) := by
  rw [wave]; exact subset_union_left

lemma wStep (v : V) (hv : v ∈ wave R Y i) : R v ⊆ wave R Y (i+1) := by
  intro u hu
  rw [wave]
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨v,hv,hu⟩))

lemma wInside (h : Nice S R 6) (ys : Y ⊆ S) (i : ℕ) : wave R Y i ⊆ S := by
  induction i with
  | zero => exact ys
  | succ i ih =>
    intro x hx
    rw [wave] at hx
    rcases mem_union.mp hx with a|b
    · exact ih a
    obtain ⟨v,hv,w⟩ := mem_biUnion.mp b
    exact h.2.2.1 _ (ih hv) w

lemma wNear (hx : x ∈ wave R Y i) : ∃ y ∈ Y, Near R i y x := by
  induction i generalizing x with
  | zero => exact ⟨x,hx,Near.self _ _ _⟩
  | succ i ih =>
    rw [wave] at hx
    rcases mem_union.mp hx with a|b
    · obtain ⟨y,hy,n⟩ := ih a
      exact ⟨y,hy,n.inc (Nat.le_succ _)⟩
    obtain ⟨v,hv,w⟩ := mem_biUnion.mp b
    obtain ⟨y,hy,n⟩ := ih hv
    exact ⟨y,hy,n.step w⟩

lemma wPatch (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yn : Y.Nonempty) (i : ℕ)
    (sm : (wave R Y (i+1+1)).card ≤ (wave R Y (i+1)).card+6) :
    Patch S R (wave R Y (i+1)) (wave R Y (i+1) \ wave R Y i)
      (wave R Y (i+1+1) \ wave R Y (i+1)) := by
  have ne : ∀ j, (wave R Y j).Nonempty := by
    intro j
    induction j with
    | zero => exact yn
    | succ j ih => exact ih.mono (wUp _ _ _)
  refine ⟨h,sp,wInside h ys _,sdiff_subset,ne _,?_,?_,?_⟩
  · intro v hv w hw
    by_cases t : w ∈ wave R Y (i+1)
    · exact mem_union.mpr (.inl t)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wStep v hv hw,t⟩))
  · intro v hv nv
    have t : v ∈ wave R Y i := by
      by_contra no
      exact nv (mem_sdiff.mpr ⟨hv,no⟩)
    exact wStep v t
  rw [card_sdiff_of_subset (wUp _ _ _)]
  omega

lemma wCount (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (ys : Y ⊆ S) (yc : Y.card = 6) :
    19 ≤ (wave R Y 2).card ∧ 29 ≤ (wave R Y 4).card := by
  have yn : Y.Nonempty := card_pos.mp (by omega)
  have f1 : 13 ≤ (wave R Y 1).card := by
    by_cases full : ∀ v ∈ Y, (R v ∩ Y).Nonempty
    · have := (h.subset ys yn full).growth
      omega
    obtain ⟨v,neg⟩ := not_forall.mp full
    have vy : v ∈ Y := by by_contra n; exact neg (fun a => False.elim (n a))
    have d : Disjoint Y (R v) := disjoint_left.mpr
      (fun w wy wv => neg (fun _ => ⟨w,mem_inter.mpr ⟨wv,wy⟩⟩))
    have su : Y ∪ R v ⊆ wave R Y 1 := union_subset (wUp _ _ 0)
      (wStep (i:=0) (Y:=Y) v vy)
    have t := card_le_card su
    rw [card_union_of_disjoint d] at t
    have := sp v (ys vy); omega
  have t1 : (wave R Y 1).card ≤ (wave R Y 2).card := card_le_card (wUp _ _ 1)
  have t2 : (wave R Y 2).card ≤ (wave R Y 3).card := card_le_card (wUp _ _ 2)
  have t3 : (wave R Y 3).card ≤ (wave R Y 4).card := card_le_card (wUp _ _ 3)
  have f2 : 19 ≤ (wave R Y 2).card := by
    by_contra no
    have p := wPatch h sp ys yn 0 (by simp only [Nat.reduceAdd] at *;omega)
    have le := p.classify
      (by rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd] at *;omega)
      (by rw [card_sdiff_of_subset (wUp _ _ _),card_sdiff_of_subset (wUp _ _ _)];have yy : wave R Y 0 = Y := rfl;rw [yy];simp only [Nat.reduceAdd] at *;omega)
    have z := le.2.1
    rw [card_sdiff_of_subset (wUp _ _ _)] at z;simp only [Nat.reduceAdd] at *;omega
  have f3 : 22 ≤ (wave R Y 3).card := by
    by_contra no
    have p := wPatch h sp ys yn 1 (by simp only [Nat.reduceAdd] at *;omega)
    have le := p.full (by simp only [Nat.reduceAdd] at *;omega)
    rw [card_sdiff_of_subset (wUp _ _ _)] at le;simp only [Nat.reduceAdd] at *;omega
  refine ⟨f2,?_⟩
  by_contra no
  have p := wPatch h sp ys yn 2 (by simp only [Nat.reduceAdd] at *;omega)
  apply p.fourth
  · rw [card_sdiff_of_subset (wUp _ _ _)];simp only [Nat.reduceAdd] at *;omega
  · rw [card_sdiff_of_subset (wUp _ _ _),card_sdiff_of_subset (wUp _ _ _)]; simp only [Nat.reduceAdd] at *;omega
  · intro z
    have e : wave R Y 3 = wave R Y 2 := by
      rw [card_sdiff_of_subset (wUp _ _ _)] at z
      exact (eq_of_subset_of_card_le (wUp _ _ 2) (by simp only [Nat.reduceAdd] at *;omega)).symm
    have ee : wave R Y 4 = wave R Y 3 := by
      exact congrArg (fun W : Finset V => W ∪ W.biUnion R) e
    rw [ee,sdiff_self];rfl

lemma ballPatch (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card)
    (hx : x ∈ S) (hi : i+2 ≤ 6) (hy : (shell S R x (i+1)).card ≤ 6) :
    Patch S R ((ball S R x (i+1)).erase x) (shell S R x i) (shell S R x (i+1)) := by
  let X := (ball S R x (i+1)).erase x
  let D := shell S R x i
  let Y := shell S R x (i+1)
  have sx : X ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have dx : D ⊆ X := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact hn (ballX _ hx _),hm⟩
  have ne : X.Nonempty := by
    obtain ⟨v,hv⟩ := h.2.1 x hx
    have n : v ≠ x := by
      rintro rfl
      exact h.2.2.2 _ hx 1 (by omega) (by omega) (edge hv)
    exact ⟨v,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h.2.2.1 _ hx hv,1,by omega,edge hv⟩⟩⟩
  have back : ∀ v ∈ X, ∀ w ∈ R v, w ≠ x := by
    intro v hv w hw e
    subst w
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    have eq := h.lt hx t (show Near R 1 v x from ⟨1,le_rfl,edge hw⟩) hi
    exact (mem_erase.mp hv).1 eq.symm
  have thin : ∀ v ∈ X, R v ⊆ X ∪ Y := by
    intro v hv w hw
    have t : Near R (i+1) x v := (mem_filter.mp (mem_erase.mp hv).2).2
    by_cases z : w ∈ ball S R x (i+1)
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨back v hv _ hw,z⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩,z⟩))
  have old : ∀ v ∈ X, v ∉ D → R v ⊆ X := by
    intro v hv hn w hw
    have z : v ∈ ball S R x i := by
      by_contra z
      exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,z⟩)
    have t : Near R i x v := (mem_filter.mp z).2
    exact mem_erase.mpr ⟨back v hv _ hw,mem_filter.mpr ⟨h.2.2.1 v (sx hv) hw,t.step hw⟩⟩
  exact ⟨h,sp,sx,dx,ne,thin,old,hy⟩

lemma bigRing (p : Patch S R X D Y) (ys : Y ⊆ S) (dc : D.card = 7) (yc : Y.card = 6)
    (hd : Nice D (back D R) 6) (mx : X.card ≤ 14) :
    29 + X.card ≤ S.card := by
  have dis : Disjoint X (wave R Y 4) := by
    apply disjoint_left.mpr
    intro v vx vy
    obtain ⟨w,wy,r,lr,wv⟩ := wNear vy
    by_cases vd : v ∈ D
    · exact p.h.2.2.2 _ (p.sb vx) (1+r) (by omega) (by omega)
        ((edge (ringExit p dc hd mx vd wy)).join wv)
    obtain ⟨u,ud,uv⟩ := ringEntry p dc mx vx vd
    exact p.h.2.2.2 _ (p.sb vx) (1+1+r) (by omega) (by omega)
      (((edge uv).join (edge (ringExit p dc hd mx ud wy))).join wv)
  have le := card_le_card (union_subset p.sb (wInside p.h ys 4))
  rw [card_union_of_disjoint dis] at le
  have := (wCount p.h p.sp ys yc).2
  omega

lemma chargeRing (p : Patch S R X D Y) (ys : Y ⊆ S) (dc : D.card = 7) (yc : Y.card = 6)
    (hd : Nice D (back D R) 6) (mx : X.card ≤ 14) (sm : S.card ≤ 42)
    (xd : x ∈ D) : 23 ≤ (ball S R x 3).card ∧ (back S R x).card ≤ 7 := by
  have ds := p.dx.trans p.sb
  have xs := ds xd
  have dio : Disjoint (D ∪ back S R x) (wave R Y 4) := by
    apply disjoint_left.mpr
    intro v vx vy
    obtain ⟨w,wy,r,lr,wv⟩ := wNear vy
    rcases mem_union.mp vx with vd|vt
    · exact p.h.2.2.2 _ (ds vd) (1+r) (by omega) (by omega)
        ((edge (ringExit p dc hd mx vd wy)).join wv)
    obtain ⟨vs,xv⟩ := mem_filter.mp vt
    exact p.h.2.2.2 _ vs (1+1+r) (by omega) (by omega)
      (((edge xv).join (edge (ringExit p dc hd mx xd wy))).join wv)
  have le := card_le_card (union_subset (union_subset ds
    (show back S R x ⊆ S from filter_subset _ _)) (wInside p.h ys 4))
  rw [card_union_of_disjoint dio] at le
  have ee : D ∩ back S R x ⊆ back D R x := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨a,(mem_filter.mp b).2⟩
  have small := (card_le_card ee).trans (cyclicBackLow p.h ds dc hd xd)
  have cnt := card_union_add_card_inter D (back S R x)
  obtain ⟨w2,w4⟩ := wCount p.h p.sp ys yc
  refine ⟨?_,by omega⟩
  have wt : wave R Y 2 ⊆ ball S R x 3 := by
    intro v hv
    obtain ⟨w,wy,r,lr,wv⟩ := wNear hv
    exact mem_filter.mpr ⟨wInside p.h ys _ hv,1+r,by omega,
        (edge (ringExit p dc hd mx xd wy)).join wv⟩
  have od : ∀ v ∈ D, (R v ∩ D).Nonempty := by
    intro v vd
    by_contra no
    have b : (D.erase v).card = 6 := by rw [card_erase_of_mem vd,dc]
    have t : Nice (D.erase v) (back D R) 6 := by
      refine ⟨card_pos.mp (by omega),fun u hu => hd.2.1 _ (mem_erase.mp hu).2,?_,
        fun u hu => hd.2.2.2 _ (mem_erase.mp hu).2⟩
      intro u hu w hw
      obtain ⟨wd,uw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨by intro e;subst w;exact no ⟨u,mem_inter.mpr
        ⟨uw,(mem_erase.mp hu).2⟩⟩,wd⟩
    have := t.growth;omega
  let B := ball D (fun v => R v ∩ D) x 3
  have lb : 4 ≤ B.card := volumes (p.h.subset ds hd.1 od) xd (by decide : 3 ≤ 6)
  have bs : B ⊆ ball S R x 3 := by
    intro v hv
    obtain ⟨vd,r,lr,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨ds vd,r,lr,w.map id (fun _ _ t => (mem_inter.mp t).1)⟩
  have u := card_le_card (union_subset bs wt)
  have d : Disjoint B (wave R Y 2) := by
    apply disjoint_left.mpr
    intro v bv vw
    obtain ⟨w,wy,r,lr,wv⟩ := wNear vw
    have vd := (mem_filter.mp bv).1
    exact p.h.2.2.2 _ (ds vd) (1+r) (by omega) (by omega)
      ((edge (ringExit p dc hd mx vd wy)).join wv)
  rw [card_union_of_disjoint d] at u
  omega

lemma edgeLayer (h : Nice S R 6) (hx : x ∈ S) (xy : y ∈ R x) :
    y ∈ shell S R x 0 := by
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.2.2.1 _ hx xy,1,le_rfl,edge xy⟩,?_⟩
  intro m
  obtain ⟨d,dl,w⟩ := (mem_filter.mp m).2
  have : d = 0 := by omega
  subst d
  rw [← zeroEq w] at xy
  exact h.2.2.2 x hx 1 (by decide) (by decide) (edge xy)

lemma shellInside (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :
    shell S R x i ⊆ S := sdiff_subset.trans (filter_subset _ _)

lemma second (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hx : x ∈ S)
    (sm : S.card ≤ 42) :
    14 ≤ (ball S R x 2).card ∧ ((ball S R x 2).card ≤ 14 →
      ∀ y ∈ R x, 23 ≤ (ball S R y 3).card ∧ (back S R y).card ≤ 7) := by
  obtain ⟨c0,d0⟩ := headBall h hx (by decide)
  have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have deg := sp _ hx
  by_cases z : (ball S R x 2).card ≤ 14
  · have cap : (shell S R x 1).card ≤ 6 := by omega
    have p : Patch S R ((ball S R x 1).erase x) (shell S R x 0) (shell S R x 1) :=
      ballPatch (i:=0) h sp hx (by decide) cap
    have c1 : ((ball S R x 1).erase x).card = (ball S R x 1).card - 1 :=
      card_erase_of_mem (ballX _ hx _)
    obtain ⟨dc,yc,hd⟩ := p.classify (by omega) (by omega)
    exact ⟨by omega,fun _ y hy => chargeRing p (shellInside _ _ _ _) dc yc hd
      (by omega) sm (edgeLayer h hx hy)⟩
  exact ⟨by omega,fun t => False.elim (z t)⟩

lemma account (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card) (hx : x ∈ S)
    (sm : S.card ≤ 42) (bd : (ball S R x 3).card ≤ 21) :
    21 ≤ (ball S R x 3).card ∧
      ∀ y ∈ R x, 23 ≤ (ball S R y 3).card ∧ (back S R y).card ≤ 7 := by
  obtain ⟨low,t⟩ := second h sp hx sm
  have s1 : (ball S R x 2).card = (shell S R x 1).card + (ball S R x 1).card := numShell S R x 1
  have s2 : (ball S R x 3).card = (shell S R x 2).card + (ball S R x 2).card := numShell S R x 2
  have b1 : 8 ≤ (ball S R x 1).card := by
    obtain ⟨c0,d0⟩ := headBall h hx (by decide)
    have s0 : (ball S R x 1).card = (shell S R x 0).card + (ball S R x 0).card := numShell S R x 0
    have := sp _ hx
    omega
  by_cases z : (shell S R x 2).card ≤ 6
  · have p : Patch S R ((ball S R x 2).erase x) (shell S R x 1) (shell S R x 2) :=
      ballPatch (i:=1) h sp hx (by decide) z
    have c2 : ((ball S R x 2).erase x).card = (ball S R x 2).card - 1 :=
      card_erase_of_mem (ballX _ hx _)
    obtain ⟨dc,yc,hd⟩ := p.classify (by omega) (by omega)
    have := bigRing p (shellInside _ _ _ _) dc yc hd (by omega)
    omega
  exact ⟨by omega,t (by omega)⟩

lemma seven (h : Nice S R 6) (sp : ∀ v ∈ S, 7 ≤ (R v).card) :
    7 * 6 < S.card := by
  by_contra no
  have sm : S.card ≤ 42 := by omega
  let E := S.filter (fun x => (ball S R x 3).card ≤ 21)
  let F := S.filter (fun x => 23 ≤ (ball S R x 3).card ∧ (back S R x).card ≤ 7)
  have es : E ⊆ S := filter_subset _ _
  have hit : ∀ v ∈ E, R v ⊆ F := by
    intro v ve x xy
    exact mem_filter.mpr ⟨h.2.2.1 _ (es ve) xy,
      (account h sp (es ve) sm (mem_filter.mp ve).2).2 x xy⟩
  have eq : (∑ x ∈ E, (R x).card) = ∑ y ∈ F, (back E R y).card := by
    have all : ∀ x ∈ E, (R x).card = (F.filter fun y => y ∈ R x).card := by
      intro x hx
      have t : (F.filter fun y => y ∈ R x) = R x := by
        ext y;rw [mem_filter]; exact ⟨And.right,fun a => ⟨hit x hx a,a⟩⟩
      rw [t]
    rw [sum_congr (s₂:=E) (g:=fun x => (F.filter fun y => y ∈ R x).card) rfl all]
    simp only [back,card_filter];rw [sum_comm]
  have costs : ∀ y ∈ F, (back E R y).card ≤ 7 := by
    intro y hy
    have sub : back E R y ⊆ back S R y := by
      intro x hx
      exact mem_filter.mpr ⟨es (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (card_le_card sub).trans (mem_filter.mp hy).2.2
  have le := sum_le_sum (s:=E) (fun v hv => sp v (es hv))
  have ge := sum_le_sum costs
  rw [sum_const,Nat.nsmul_eq_mul,eq] at le
  rw [sum_const,Nat.nsmul_eq_mul] at ge
  have ef : E.card ≤ F.card := by omega
  have cv : ∀ x ∈ S,
      22 + (if 23 ≤ (ball S R x 3).card ∧ (back S R x).card ≤ 7 then 1 else 0) ≤
      (ball S R x 3).card + (if (ball S R x 3).card ≤ 21 then 1 else 0) := by
    intro x hx
    by_cases small : (ball S R x 3).card ≤ 21
    · have := (account h sp hx sm small).1
      split <;> omega
    split <;> omega
  have lo := sum_le_sum cv
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← card_filter,← card_filter] at lo
  change S.card*22 + F.card ≤ (∑ x ∈ S, (ball S R x 3).card) + E.card at lo
  have up := sum_le_sum (s:=S) (fun x hx => cross h hx (by decide : 3+3 ≤ 6))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sums] at up
  have lim := Nat.mul_le_mul_left S.card (by omega : S.card+1 ≤ 43)
  have nn := card_pos.mpr h.1
  omega


end Six
end Shen
