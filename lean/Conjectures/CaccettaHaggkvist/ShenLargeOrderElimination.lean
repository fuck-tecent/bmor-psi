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

open Shen Finset

theorem Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A r, Prem A r → 2 * r * r + 1 ≤ Fintype.card V + 3 * r → Target A r)) := by
  classical
  intro V inst ne
  dsimp only
  intro A r prem ht
  let R := fun v => univ.filter (A v)
  obtain ⟨hr,nl,od⟩ := prem
  obtain ⟨l,u⟩ := quotient hr ht
  have b := shortWalk univ R univ_nonempty (fun _ _ => subset_univ _)
    (k:=r) (fun v _ => od v) hr l (by rw [card_univ]; exact u)
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R b (fun x hx => nl x (mem_filter.mp hx).2)
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩
