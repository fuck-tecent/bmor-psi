import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Limit

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Limit
open SimpleGraph
noncomputable section
variable {k h : ℕ} (D : Table k h) {P Q : List ℕ} {m n : ℕ}

def size (P : List ℕ) := P.toFinset.sup (· + 1)

theorem fits (p : O18Inc P) (le : size P ≤ n) : Fits P n :=
  ⟨p,fun _ hi => (Finset.le_sup (f := (· + 1)) (List.mem_toFinset.mpr hi)).trans le⟩

theorem Fits.up (hp : Fits P m) (le : m ≤ n) : Fits P n :=
  ⟨hp.1,fun i hi => (hp.2 i hi).trans_le le⟩

theorem Fits.tail {i} (hp : Fits (i :: P) n) : Fits P n :=
  ⟨(List.pairwise_cons.mp hp.1).2,fun j hj => hp.2 j (by simp [hj])⟩

theorem Fits.append (hp : Fits P m) (lt : m < n) : Fits (P ++ [m]) n := by
  refine ⟨o18Extend hp.1 hp.2,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (hp.2 i h).trans lt
  · rwa [List.mem_singleton.mp h]

theorem initial {e : ℕ} (p : O18Inc (P ++ [e])) : Fits P e := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp p
  exact ⟨a, fun i hi => b i hi e (by simp)⟩

def Aliases (P : List ℕ) : Set (List ℕ) :=
  {Q | O18Inc Q ∧ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q}

def Carrier := Set.range (fun p : {P : List ℕ // O18Inc P} => Aliases D p.val)


abbrev V := ↥(Carrier D)

def rep (x : V D) : List ℕ := (Classical.choose x.property).val

theorem valid (x : V D) : O18Inc (rep D x) := (Classical.choose x.property).property

theorem actual (x : V D) : Aliases D (rep D x) = x.val := Classical.choose_spec x.property

open scoped Classical in
def value (P : List ℕ) : V D :=
  if p : O18Inc P then ⟨Aliases D P, ⟨⟨P,p⟩,rfl⟩⟩
  else ⟨Aliases D [],⟨⟨[],List.Pairwise.nil⟩,rfl⟩⟩

theorem val_eq (hp : O18Inc P) : (value D P).val = Aliases D P := by
  simp [value,hp]

theorem represent (x : V D) : value D (rep D x) = x :=
  Subtype.ext ((val_eq D (valid D x)).trans (actual D x))

theorem eq_eventual (hp : O18Inc P) (hq : O18Inc Q) :
    value D P = value D Q ↔ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q := by
  rw [Subtype.ext_iff,val_eq D hp,val_eq D hq]
  constructor
  · intro h
    have mem : Q ∈ Aliases D Q := ⟨hq,0,fun _ _ => rfl⟩
    rw [← h] at mem
    exact mem.2
  · rintro ⟨m,hm⟩
    ext R
    constructor
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).symm.trans (ht n (by omega))⟩
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).trans (ht n (by omega))⟩

theorem rankEq {α : Type} {r : α → ℕ} {x y : α} (inj : Function.Injective r) :
    x = y ↔ ¬ r x < r y ∧ ¬ r y < r x :=
  ⟨fun e => by simp [e],fun a => inj (by omega)⟩

theorem eq_at (hp : Fits P n) (hq : Fits Q n) :
    value D P = value D Q ↔ D.val n P = D.val n Q := by
  have iff (m : ℕ) (le : n ≤ m) : D.val n P = D.val n Q ↔ D.val m P = D.val m Q := by
    rw [rankEq (D.mono n),rankEq (D.mono m),(D.agree n m _ _ hp hq le).1,
      (D.agree n m _ _ hq hp le).1]
  rw [eq_eventual D hp.1 hq.1]
  exact ⟨fun ⟨m,h⟩ => (iff (max n m) (le_max_left _ _)).mpr (h _ (le_max_right _ _)),
    fun h => ⟨n,fun m le => (iff m le).mp h⟩⟩

def Event (r : ∀ n, (D.g n).V → (D.g n).V → Prop) (x y : V D) :=
  ∃ m, ∀ n ≥ m, r n (D.val n (rep D x)) (D.val n (rep D y))

theorem readAt (r : ∀ n, (D.g n).V → (D.g n).V → Prop)
    (hp : Fits P n) (hq : Fits Q n)
    (stable : ∀ t ≥ n, r n (D.val n P) (D.val n Q) ↔ r t (D.val t P) (D.val t Q)) :
    Event D r (value D P) (value D Q) ↔ r n (D.val n P) (D.val n Q) := by
  have aux (Z) (hz : O18Inc Z) := (eq_eventual D (valid D (value D Z)) hz).mp (represent D _)
  obtain ⟨m,hm⟩ := aux _ hp.1
  obtain ⟨u,hu⟩ := aux _ hq.1
  constructor
  · rintro ⟨v,hv⟩
    let t := n+m+u+v
    apply (stable t (by dsimp [t]; omega)).mpr
    rw [← hm t (by dsimp [t]; omega),← hu t (by dsimp [t]; omega)]
    exact hv t (by dsimp [t]; omega)
  · intro h
    refine ⟨n+m+u,fun t ht => ?_⟩
    rw [hm t (by omega),hu t (by omega)]
    exact (stable t (by omega)).mp h

def G : SimpleGraph (V D) where
  Adj := Event D (fun n => (D.g n).G.Adj)
  symm := ⟨fun _ _ ⟨m,hm⟩ => ⟨m,fun n hn => (hm n hn).symm⟩⟩
  loopless := ⟨fun _ ⟨m,hm⟩ => (hm m le_rfl).ne rfl⟩

def Lt := Event D (fun n x y => D.rank n x < D.rank n y)

theorem adj_at (hp : Fits P n) (hq : Fits Q n) :
    (G D).Adj (value D P) (value D Q) ↔ (D.g n).G.Adj (D.val n P) (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).2)

theorem lt_at (hp : Fits P n) (hq : Fits Q n) :
    Lt D (value D P) (value D Q) ↔ D.rank n (D.val n P) < D.rank n (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).1)

def atRow (n : ℕ) (x : V D) := D.val n (rep D x)

theorem row_eq (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    x = y ↔ atRow D n x = atRow D n y := by
  simpa only [represent, atRow] using eq_at D (fits (valid D x) a) (fits (valid D y) b)

theorem row_adj (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    (G D).Adj x y ↔ (D.g n).G.Adj (atRow D n x) (atRow D n y) := by
  simpa only [represent, atRow] using adj_at D (fits (valid D x) a) (fits (valid D y) b)

theorem free : (G D).CliqueFree (k+1) := by
  classical
  intro S h
  let n := S.sup (size ∘ rep D)
  have sz (x) (hx : x ∈ S) : size (rep D x) ≤ n := Finset.le_sup (f := size ∘ rep D) hx
  have inj : Set.InjOn (atRow D n) (↑S : Set (V D)) :=
    fun x hx y hy => (row_eq D x y (sz x hx) (sz y hy)).mpr
  apply D.clique n (S.image (atRow D n))
  refine ⟨?_,(Finset.card_image_of_injOn inj).trans h.card_eq⟩
  intro z hz t ht ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  exact (row_adj D x y (sz x hx) (sz y hy)).mp
    (h.isClique hx hy (fun he => ne (congrArg _ he)))

theorem bound (i : ℕ) (q : O18Inc Q) (later : ∀ j ∈ Q, i < j)
    (S : Finset (V D)) (layer : ∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ value D (i::U) = x)
    (meet : ∀ x ∈ S, (G D).Adj (value D Q) x) : S.card ≤ D.b i := by
  classical
  choose! U inc val using layer
  let n := (S.sup (fun x => size (i::U x))) + size (i::Q)
  have fq := fits (show O18Inc (i::Q) from List.pairwise_cons.mpr ⟨later,q⟩)
    (Nat.le_add_left _ _ : size (i::Q) ≤ n)
  have sz (x) (hx : x ∈ S) : Fits (i::U x) n :=
    fits (inc x hx) ((Finset.le_sup (f := fun x => size (i::U x)) hx).trans (Nat.le_add_right _ _))
  let f := fun x => D.val n (i::U x)
  have inj : Set.InjOn f (↑S : Set (V D)) := by
    intro x hx y hy he
    exact (val _ hx).symm.trans (((eq_at D (sz x hx) (sz y hy)).mpr he).trans (val _ hy))
  rw [← Finset.card_image_of_injOn inj]
  apply D.cap n i Q fq
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨U z,sz z hz,rfl⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (adj_at D fq.tail (sz z hz)).mp (by rw [val _ hz]; exact meet z hz)

open scoped Classical in
def act (r : List ℕ → List ℕ) (x : V D) :=
  if h : ∃ P, O18Inc (r P) ∧ value D P = x then value D (r h.choose) else x

theorem act_eq (r : List ℕ → List ℕ)
    (well : ∀ U Z, O18Inc (r U) → O18Inc (r Z) → value D U = value D Z →
      value D (r U) = value D (r Z))
    (p : O18Inc (r P)) : act D r (value D P) = value D (r P) := by
  have ex : ∃ Q, O18Inc (r Q) ∧ value D Q = value D P := ⟨P,p,rfl⟩
  unfold act
  rw [dite_eq_left ex]
  exact well _ _ ex.choose_spec.1 p ex.choose_spec.2

theorem cons {i} (p : O18Inc (i::P)) : act D (List.cons i) (value D P) = value D (i::P) := by
  refine act_eq D (List.cons i) ?_ p
  intro U Z a b eq
  let n := max (size (i::U)) (size (i::Z))
  have u : Fits (i::U) n := fits a (le_max_left _ _)
  have z : Fits (i::Z) n := fits b (le_max_right _ _)
  exact (eq_at D u z).mpr (D.pre _ _ _ _ u z ((eq_at D u.tail z.tail).mp eq))

theorem snoc {e} (p : O18Inc (P ++ [e])) :
    act D (· ++ [e]) (value D P) = value D (P ++ [e]) := by
  refine act_eq D (· ++ [e]) ?_ p
  intro U Z a b eq
  have lt := Nat.lt_succ_self e
  have u := initial a
  have z := initial b
  have eu := u.up lt.le
  have ez := z.up lt.le
  rw [eq_at D eu ez,rankEq (D.mono _)] at eq
  rw [eq_at D (u.append lt) (z.append lt),rankEq (D.mono _),
    ← (D.shift _ _ _ _ u z lt).1,← (D.shift _ _ _ _ z u lt).1]
  exact eq

theorem collapse (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (step : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (path : ∀ l m, l < m → m ≤ h →
      ((G D).Adj (value D (i m :: P m)) (value D (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (G D).Adj (value D (j :: W l j)) (value D (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        act D (List.cons j) (value D (i (l+1) :: P (l+1))) =
          act D (· ++ [e]) (value D (j :: W l j)) →
        value D (j :: W l j) = act D (· ++ [e]) (value D (j :: W l j)) := by
  let N := (Finset.range (h+1)).sup (fun l => size (i l :: P l))
  have all (n) (hn : N ≤ n) (l) (hl : l ≤ h) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := fun l => size (i l :: P l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,c⟩ := D.force i P W step p w ⟨N,fun n hn l m lm mh =>
    (adj_at D (all _ hn m mh) (all _ hn l (by omega))).symm.trans (path _ _ lm mh)⟩
  refine ⟨l,hl,?_⟩
  intro j ij ji edge
  let A := j :: W l j
  let B := j :: i (l+1) :: P (l+1)
  have incB : O18Inc B := o18Prepend ji (p _)
  have incA : O18Inc A := w _ _
  obtain ⟨m,hm⟩ := c j ij ji ⟨N + size A,fun n hn =>
    (adj_at D (fits incA (by omega)) (all n (by omega) l hl.le)).mp edge⟩
  refine ⟨m + size A + size B,?_⟩
  intro e he
  have ta := fits incA (show size A ≤ e by omega)
  have tb := fits incB (show size B ≤ e+1 by omega)
  have te := ta.append (Nat.lt_succ_self e)
  rw [cons D incB,snoc D te.1]
  exact fun eq => (eq_at D (ta.up (Nat.le_succ _)) te).mpr
    (hm e (by omega) _ (Nat.lt_succ_self _) ((eq_at D tb te).mp eq))

def alphabet : O18Alphabet k h where
  V := V D
  G := G D
  clique := free D
  v := value D
  f := fun i => act D (List.cons i)
  ext := fun e => act D (· ++ [e])
  b := D.b
  distinct := by
    intro i j P Q a b eq
    have p := fits a (le_max_left _ (size (j::Q)))
    have q := fits b (le_max_right (size (i::P)) _)
    exact D.sep _ _ _ _ _ p q ((eq_at D p q).mp eq)
  arrow := by
    intro i P a
    have p := fits a le_rfl
    rw [cons D a, adj_at D p.tail p]
    exact D.arrow _ _ _ p
  cons := fun _ _ hp => cons D hp
  append := fun _ _ hp => snoc D hp
  ord := Lt D
  ltNe := by
    rintro x _ ⟨m,h⟩ rfl
    exact (h m le_rfl).ne rfl
  trans := by
    rintro x y z ⟨m,u⟩ ⟨n,v⟩
    exact ⟨m+n,fun t ht => (u t (by omega)).trans (v t (by omega))⟩
  compare := by
    intro x y ne
    have a := fits (valid D x) (le_max_left _ (size (rep D y)))
    have b := fits (valid D y) (le_max_right (size (rep D x)) _)
    rw [← represent D x,← represent D y,lt_at D a b,lt_at D b a]
    rw [← represent D x,← represent D y,ne_eq,eq_at D a b,rankEq (D.mono _)] at ne
    exact or_iff_not_imp_left.mpr (fun h => by_contra fun hn => ne ⟨h,hn⟩)
  shiftOrd := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,lt_at D (p.up lt.le) (q.up lt.le),
      lt_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).1.mp
  shiftAdj := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,adj_at D (p.up lt.le) (q.up lt.le),
      adj_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).2
  cap := fun _ _ => bound D _
  forced := collapse D
end
end GS.Limit
