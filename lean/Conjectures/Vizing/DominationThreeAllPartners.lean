import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/- Vizing domination three. We follow the three-copy idea and extremal edge
reduction of Brešar, Electronic Journal of Combinatorics 22(3), P3.38.
The projection here is simultaneous. Pending rows omit one label chosen
on a support graph; exceptional isolated rows and single rows with all
three labels missing are handled separately. -/

namespace Triple
open SimpleGraph Finset
abbrev L := Fin 3
lemma casesL : ∀ i : L, i = 0 ∨ i = 1 ∨ i = 2 := by decide

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def Hit (G : SimpleGraph V) (x z : V) : Prop := x = z ∨ G.Adj x z

lemma flip {x z : V} (h : Hit G x z) : Hit G z x := h.imp Eq.symm Adj.symm

def Miss (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ z, ¬ Hit G x z ∧ ¬ Hit G y z

def Dom [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ z ∈ (univ : Finset V), ∃ x ∈ S, Hit G x z

structure Centers (G : SimpleGraph V) (c : L → V) : Prop where
  miss : Miss G
  inj : Function.Injective c
  near : ∀ x, x ≠ c 2 → Hit G (c 0) x ∨ Hit G (c 1) x
  far : ∀ i, i ≠ 2 → ¬ Hit G (c i) (c 2)

lemma triple [Fintype V] [Nonempty V] (hg : Miss G) :
    ∃ K : SimpleGraph V, G ≤ K ∧ ∃ c : L → V, Centers K c := by
  classical
  let A := {K : SimpleGraph V | G ≤ K ∧ Miss K}
  obtain ⟨K,hK,hmax⟩ := A.toFinite.exists_maximal ⟨G,le_rfl,hg⟩
  obtain ⟨hle,hmiss⟩ := hK
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v,hu,_⟩ := hmiss u u
  let M := K ⊔ SimpleGraph.edge u v
  have hn : ¬ Miss M := by
    intro hm
    have hlt : K < M := by
      apply left_lt_sup.mpr
      intro he
      have huv : u ≠ v := fun h => hu (Or.inl h)
      exact hu (Or.inr (he ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,huv⟩)))
    exact hlt.not_ge (hmax (show M ∈ A from ⟨hle.trans hlt.le,hm⟩) hlt.le)
  unfold Miss at hn
  push Not at hn
  obtain ⟨a,b,hab⟩ := hn
  obtain ⟨d,ha,hb⟩ := hmiss a b
  have bridge : ∀ z, ¬ Hit K a z → ¬ Hit K b z →
      (z = u ∧ (a = v ∨ b = v)) ∨ (z = v ∧ (a = u ∨ b = u)) := by
    intro z haz hbz
    have hm : Hit M a z ∨ Hit M b z := or_iff_not_imp_left.mpr (hab z)
    rcases hm with (he|had)|(he|had)
    · exact (haz (Or.inl he)).elim
    · rcases ((edge_adj ..).mp (Or.resolve_left had (fun h => haz (Or.inr h)))).1 with h|h
      · exact Or.inr ⟨h.2, Or.inl h.1⟩
      · exact Or.inl ⟨h.2, Or.inl h.1⟩
    · exact (hbz (Or.inl he)).elim
    · rcases ((edge_adj ..).mp (Or.resolve_left had (fun h => hbz (Or.inr h)))).1 with h|h
      · exact Or.inr ⟨h.2, Or.inr h.1⟩
      · exact Or.inl ⟨h.2, Or.inr h.1⟩
  have hrest : ∀ z, z ≠ d → Hit K a z ∨ Hit K b z := by
    intro z hzd
    by_contra! h
    rcases bridge z h.1 h.2 with h1|h1 <;> rcases bridge d ha hb with hd|hd
    · exact hzd (h1.1.trans hd.1.symm)
    · rcases h1.2 with ha'|hb'
      · exact ha (Or.inl (ha'.trans hd.1.symm))
      · exact hb (Or.inl (hb'.trans hd.1.symm))
    · rcases h1.2 with ha'|hb'
      · exact ha (Or.inl (ha'.trans hd.1.symm))
      · exact hb (Or.inl (hb'.trans hd.1.symm))
    · exact hzd (h1.1.trans hd.1.symm)
  have hab' : a ≠ b := by
    intro he
    obtain ⟨z,hza,hzd⟩ := hmiss a d
    have hh := (hrest z fun hz => hzd (Or.inl hz.symm)).resolve_left hza
    exact hza (he.symm ▸ hh)
  have had : a ≠ d := fun he => ha (Or.inl he)
  have hbd : b ≠ d := fun he => hb (Or.inl he)
  let c : L → V := fun i => if i = 0 then a else if i = 1 then b else d
  refine ⟨K,hle,c,hmiss,?_,hrest,?_⟩
  · intro i j he
    rcases casesL i with rfl|rfl|rfl <;> rcases casesL j with rfl|rfl|rfl <;>
      simp [c,hab',had,hbd,Ne.symm hab',Ne.symm had,Ne.symm hbd] at he ⊢
  · intro i hi
    rcases ((casesL i).imp_right fun h => h.resolve_right hi) with rfl|rfl
    · exact ha
    · exact hb

def Lock (G : SimpleGraph V) (c : L → V) (x : V) (i : L) : Prop :=
  x = c i ∨ (Hit G (c i) x ∧ ∀ j, Hit G (c j) x → j = i)

variable {c : L → V} {X : W → Finset V}

lemma Centers.hit (g : Centers G c) (x : V) : ∃ i, Hit G (c i) x := by
  by_cases he : x = c 2
  · exact ⟨2,Or.inl he.symm⟩
  rcases g.near x he with h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

lemma Lock.hit {x : V} {i : L} (h : Lock G c x i) : Hit G (c i) x :=
  h.elim (fun he => Or.inl he.symm) And.left

lemma Lock.unique {x : V} {i j : L} (h : Lock G c x i) (h' : Lock G c x j)
    (g : Centers G c) : i = j := by
  rcases h with he|h
  · rcases h' with he'|h'
    · exact g.inj (he.symm.trans he')
    · exact h'.2 i (Or.inl he.symm)
  exact (h.2 j h'.hit).symm

lemma Lock.special {x : V} (h : Lock G c x 2) (g : Centers G c) : x = c 2 := by
  rcases h with he|h
  · exact he
  by_contra hn
  rcases g.near x hn with h0|h1
  · exact (show (0:L) ≠ 2 by decide) (h.2 0 h0)
  · exact (show (1:L) ≠ 2 by decide) (h.2 1 h1)

structure Rows (G : SimpleGraph V) (c : L → V) (H : SimpleGraph W)
    (X : W → Finset V) : Prop extends Centers G c where
  cover : ∀ y x, (∀ t ∈ X y, ¬ Hit G t x) → ∃ z, H.Adj y z ∧ x ∈ X z

lemma smallL (A : Finset L) : A.card ≤ 3 := A.card_le_univ

lemma fullL {A : Finset L} (h : 3 ≤ A.card) : A = univ :=
  eq_of_subset_of_card_le (subset_univ _) h

lemma commonL {A B : Finset L} (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ∃ i ∈ A, i ∈ B := by
  have := smallL (A ∪ B)
  have := card_union_add_card_inter A B
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  exact ⟨i,mem_inter.mp hi⟩

lemma uniqueOut {A : Finset L} {i j : L} (ha : 2 ≤ A.card)
    (hi : i ∉ A) (hj : j ∉ A) : i = j := by
  by_contra hne
  obtain ⟨l,hl,hm⟩ := commonL ha (show 2 ≤ ({i,j} : Finset L).card by rw [card_pair hne])
  rcases mem_insert.mp hm with rfl|h
  · exact hi hl
  exact hj ((mem_singleton.mp h) ▸ hl)

lemma two_other {A : Finset L} (h : 2 ≤ A.card) (i : L) :
    ∃ j ∈ A, j ≠ i := by
  by_contra! hn
  have hs : A ⊆ {i} := fun j hj => mem_singleton.mpr (hn j hj)
  have hh := card_le_card hs
  rw [card_singleton] at hh
  omega

namespace Rows
variable (r : Rows G c H X)

noncomputable def F (_r : Rows G c H X) (y : W) : Finset L := by
  classical
  exact univ.filter (fun i => ∃ x ∈ X y, Lock G c x i)

noncomputable def U (r : Rows G c H X) (y : W) : Finset L := by
  classical
  exact univ.filter (fun i => ∀ z, Hit H y z → i ∉ r.F z)

lemma f {y : W} {i : L} : i ∈ r.F y ↔ ∃ x ∈ X y, Lock G c x i := by
  classical
  simp [F]

lemma u {y : W} {i : L} : i ∈ r.U y ↔ ∀ z, Hit H y z → i ∉ r.F z := by
  classical
  simp [U]

lemma excl {y : W} {i : L} (hi : i ∈ r.U y) : i ∉ r.F y :=
  (r.u.mp hi) _ (Or.inl rfl)

lemma core {y : W} {i : L} (hi : i ∈ r.U y) : ∃ x ∈ X y, Hit G (c i) x := by
  by_contra! h
  obtain ⟨z,hz,hx⟩ := r.cover y (c i) (fun t ht hh => h t ht (flip hh))
  exact r.u.mp hi z (Or.inr hz) (r.f.mpr ⟨_,hx,Or.inl rfl⟩)

lemma privateHit {y : W} {i : L} (hi : i ∈ r.U y) :
    ∃ x ∈ X y, x ≠ c 0 ∧ x ≠ c 1 ∧ x ≠ c 2 := by
  classical
  have he : ∀ i : L, ∃ a b : L, ∀ l : L, l = a ∨ l = b ∨ l = i := by decide
  obtain ⟨a,b,hab⟩ := he i
  obtain ⟨p,hpa,hpb⟩ := r.miss (c a) (c b)
  have hlock : Lock G c p i := by
    have hh : ∀ l, Hit G (c l) p → l = i := by
      intro l hl
      rcases hab l with rfl|rfl|e
      · exact (hpa hl).elim
      · exact (hpb hl).elim
      exact e
    obtain ⟨j,hj⟩ := r.toCenters.hit p
    exact Or.inr ⟨hh j hj ▸ hj,hh⟩
  have hl : ∃ x ∈ X y, Hit G x p := by
    by_contra! hn
    obtain ⟨z,hz,hzp⟩ := r.cover y p hn
    exact r.u.mp hi z (Or.inr hz) (r.f.mpr ⟨p,hzp,hlock⟩)
  obtain ⟨x,hx,hxp⟩ := hl
  have he' : ∀ l, x ≠ c l := by
    intro l h
    rcases hab l with e|e|e
    · exact hpa ((h.trans (congrArg c e)) ▸ hxp)
    · exact hpb ((h.trans (congrArg c e)) ▸ hxp)
    · exact r.excl hi (r.f.mpr ⟨x,hx,Or.inl (h.trans (congrArg c e))⟩)
  exact ⟨x,hx,he' 0,he' 1,he' 2⟩

lemma noCenter {y : W} {i : L} (hi : i ∈ r.U y) :
    ∃ x ∈ X y, ∀ j, x ≠ c j := by
  obtain ⟨x,hx,h0,h1,h2⟩ := r.privateHit hi
  refine ⟨x,hx,?_⟩
  intro j
  rcases casesL j with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

lemma oneU {y : W} {x : V} (hx : X y = {x}) {i : L} (hi : i ∈ r.U y) :
    Hit G (c i) x ∧ r.F y = ∅ := by
  obtain ⟨t,ht,hn⟩ := r.noCenter hi
  obtain ⟨a,ha,had⟩ := r.core hi
  rw [hx,mem_singleton] at ht ha
  subst t a
  refine ⟨had,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro j hj
  obtain ⟨b,hb,hbl⟩ := r.f.mp hj
  rw [hx,mem_singleton] at hb
  subst b
  have he := (hbl.resolve_left (hn j)).2 i had
  exact r.excl hi (he.symm ▸ hj)

lemma twoU {y : W} (hn : (X y).card = 2) {i : L} (hi : i ∈ r.U y) :
    (r.F y).card ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
  obtain ⟨x,hx,hxa⟩ := r.f.mp ha
  obtain ⟨t,ht,htb⟩ := r.f.mp hb
  have hne : x ≠ t := fun he => hab (hxa.unique (he.symm ▸ htb) r.toCenters)
  have hxy : X y = {x,t} :=
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr ht))
      (by rw [hn,card_pair hne])).symm
  obtain ⟨z,hz,hzi⟩ := r.core hi
  obtain ⟨p,hp,hpn⟩ := r.noCenter hi
  have hia : i ≠ a := fun he => r.excl hi (he.symm ▸ ha)
  have hib : i ≠ b := fun he => r.excl hi (he.symm ▸ hb)
  have key : ∀ i a b : L, i ≠ a → i ≠ b → a ≠ b → i ≠ 2 → a ≠ 2 → b = 2 := by decide
  have prot {q : V} {j k : L} (hl : Lock G c q j) (hh : Hit G (c i) q)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : q = c j ∧ k = 2 := by
    have hq : q = c j := hl.resolve_right (fun e => hij (e.2 i hh))
    subst q
    have hi2 : i ≠ 2 := by
      intro he
      subst i
      exact r.far j hij.symm (flip hh)
    have hj2 : j ≠ 2 := by
      intro he
      subst j
      exact r.far i hi2 hh
    exact ⟨rfl,key i j k hij hik hjk hi2 hj2⟩
  rw [hxy,mem_insert,mem_singleton] at hz hp
  rcases hz with rfl|rfl
  · obtain ⟨he,rfl⟩ := prot hxa hzi hia hib hab
    rcases hp with rfl|rfl
    · exact hpn _ he
    · exact hpn _ (htb.special r.toCenters)
  · obtain ⟨he,rfl⟩ := prot htb hzi hib hia hab.symm
    rcases hp with rfl|rfl
    · exact hpn _ (hxa.special r.toCenters)
    · exact hpn _ he
end Rows

namespace Rows
variable (r : Rows G c H X)

noncomputable def bill (y : W) := r.F y ∪ r.U y
def Need (y : W) := (X y).card < (r.bill y).card
def Wild (y : W) := (X y).card = 1 ∧ r.U y = univ
def Special (y : W) := (X y).card = 2 ∧ r.U y = univ ∧ ∃ z, H.Adj y z ∧ r.Wild z
def Active (y : W) := r.Need y ∧ ¬ r.Wild y ∧ ¬ r.Special y
def Fixed (y : W) := ¬ r.Need y ∨ r.Special y

lemma lock_present {y : W} {i : L} (hi : i ∈ r.F y) : i ∈ r.bill y :=
  mem_union_left _ hi

lemma billEq (y : W) : (r.bill y).card = (r.F y).card + (r.U y).card := by
  have hd : Disjoint (r.F y) (r.U y) := Finset.disjoint_left.mpr fun _ h h' => r.excl h' h
  exact card_union_of_disjoint hd

lemma need_wild {y : W} (hw : r.Wild y) : r.Need y := by
  unfold Need
  rw [hw.1,r.billEq,hw.2,card_univ,show Fintype.card L = 3 from rfl]
  omega

lemma need_special {y : W} (hw : r.Special y) : r.Need y := by
  unfold Need
  rw [hw.1,r.billEq,hw.2.1,card_univ,show Fintype.card L = 3 from rfl]
  omega

lemma zero {y : W} (hy : (X y).card = 0) : ¬ r.Need y := by
  intro h
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  have he := card_eq_zero.mp hy
  rcases mem_union.mp hi with hf|hu
  · obtain ⟨x,hx,_⟩ := r.f.mp hf
    exact notMem_empty x (he ▸ hx)
  obtain ⟨x,hx,_⟩ := r.core hu
  exact notMem_empty x (he ▸ hx)

lemma oneF {y : W} (hy : (X y).card = 1) : (r.F y).card ≤ 1 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hy
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨t,ht,hti⟩ := r.f.mp hi
  obtain ⟨u,hu,huj⟩ := r.f.mp hj
  rw [hx,mem_singleton] at ht hu
  subst t u
  exact hti.unique huj r.toCenters

lemma kinds {y : W} (hg : r.Need y) :
    ((X y).card = 1 ∧ r.F y = ∅ ∧ 2 ≤ (r.U y).card) ∨
    ((X y).card = 2 ∧ r.bill y = univ ∧ 2 ≤ (r.U y).card) := by
  classical
  have small := smallL (r.bill y)
  have pos : (X y).card ≠ 0 := fun h => r.zero h hg
  unfold Need at hg
  have he := r.billEq y
  by_cases hy : (X y).card = 1
  · have hfc := r.oneF hy
    obtain ⟨x,hx⟩ := card_eq_one.mp hy
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (r.U y).card by omega)
    have hfe := (r.oneU hx hi).2
    rw [hfe,card_empty] at he
    exact Or.inl ⟨hy,hfe,by omega⟩
  have htwo : (X y).card = 2 := by omega
  have hfull : r.bill y = univ := fullL (by omega)
  have hcap : (r.F y).card ≤ 2 := by
    by_contra! h
    have hf := fullL h
    obtain ⟨x,z,hxz,he'⟩ := card_eq_two.mp htwo
    have fLock : ∀ i : L, Lock G c x i ∨ Lock G c z i := by
      intro i
      obtain ⟨t,ht,hlt⟩ := r.f.mp (show i ∈ r.F y from hf.symm ▸ mem_univ i)
      rw [he',mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact Or.inl hlt
      exact Or.inr hlt
    have neq {u : V} {i j : L} (hi : Lock G c u i) (hj : Lock G c u j)
        (hne : i ≠ j) : False := hne (hi.unique hj r.toCenters)
    rcases fLock 0 with h0|h0 <;> rcases fLock 1 with h1|h1 <;>
      rcases fLock 2 with h2|h2 <;>
      first | exact neq h0 h1 (by decide) | exact neq h0 h2 (by decide) | exact neq h1 h2 (by decide)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (r.U y).card by omega)
  have := r.twoU htwo hi
  exact Or.inr ⟨htwo,hfull,by omega⟩

lemma bigU {y : W} (h : r.Need y) : 2 ≤ (r.U y).card :=
  (r.kinds h).elim (fun t => t.2.2) (fun t => t.2.2)

lemma trichotomy (y : W) : r.Fixed y ∨ r.Active y ∨ r.Wild y := by
  by_cases hn : r.Need y
  · by_cases hs : r.Special y
    · exact Or.inl (Or.inr hs)
    by_cases hw : r.Wild y
    · exact Or.inr (Or.inr hw)
    exact Or.inr (Or.inl ⟨hn,hw,hs⟩)
  exact Or.inl (Or.inl hn)

end Rows

namespace Rows
variable (r : Rows G c H X)

def Base (r : Rows G c H X) (y : W) (T : Finset L) : Prop :=
  r.Fixed y → T.card = min 3 (X y).card ∧ r.F y ⊆ T ∧
    (¬ r.Need y → r.U y ⊆ T) ∧ (r.Special y → T = univ.erase 0) ∧
    ∀ x, X y = {x} → ∀ i ∈ T, Hit G (c i) x

def Anchors (r : Rows G c H X) (B : W → Finset L) : Prop :=
  ∀ y, r.Base y (B y)

lemma noF {y : W} (h : r.U y = univ) : r.F y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i
  exact r.excl (h.symm ▸ mem_univ i)

lemma anchor : ∃ B, r.Anchors B := by
  classical
  suffices hh : ∀ y, ∃ T, r.Base y T from by
    choose B hb using hh
    exact ⟨B,hb⟩
  intro y
  by_cases hn : r.Need y
  · refine ⟨univ.erase 0,fun hs => ?_⟩
    have hsp := hs.resolve_left (fun h => h hn)
    rw [r.noF hsp.2.1]
    refine ⟨?_,empty_subset _,fun h => (h hn).elim,fun _ => rfl,?_⟩
    · rw [hsp.1]
      decide
    intro x hx
    have hh := hsp.1
    rw [hx,card_singleton] at hh
    omega
  by_cases he : (X y).card = 1 ∧ r.bill y = ∅
  · obtain ⟨x,hx⟩ := card_eq_one.mp he.1
    obtain ⟨i,hi⟩ := r.toCenters.hit x
    have sub : r.bill y ⊆ {i} := he.2.symm ▸ empty_subset _
    refine ⟨{i},fun _ => ⟨?_,subset_union_left.trans sub,fun _ => subset_union_right.trans sub,
      fun hs => (hn (r.need_special hs)).elim,?_⟩⟩
    · rw [he.1,card_singleton]
      decide
    intro t ht j hj
    have hxt := singleton_inj.mp (hx.symm.trans ht)
    rw [mem_singleton.mp hj,← hxt]
    exact hi
  have hsize : (r.bill y).card ≤ min 3 (X y).card :=
    le_min (smallL _) (le_of_not_gt hn)
  obtain ⟨B,hsub,hcard⟩ := exists_superset_card_eq hsize (show min 3 (X y).card ≤ Fintype.card L from
    min_le_left _ _)
  refine ⟨B,fun _ => ⟨hcard,subset_union_left.trans hsub,fun _ => subset_union_right.trans hsub,
    fun hs => (hn (r.need_special hs)).elim,?_⟩⟩
  intro x hx i hi
  have h1 : (X y).card = 1 := by rw [hx,card_singleton]
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun h => he ⟨h1,h⟩))
  have heq : r.bill y = B := eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hi
  rcases mem_union.mp hi with hf|hu
  · obtain ⟨t,ht,htl⟩ := r.f.mp hf
    rw [hx,mem_singleton] at ht
    exact ht ▸ htl.hit
  exact (r.oneU hx hu).1

variable {B : W → Finset L}

def Joined (y z : W) := H.Adj y z ∧ 2 ≤ (r.U y ∩ r.U z).card

def Aid (B : W → Finset L) (y : W) (i : L) :=
  ∃ z, H.Adj y z ∧ r.Fixed z ∧ i ∈ B z

def Alone (B : W → Finset L) (y : W) := r.Active y ∧
  (∀ i ∈ r.U y, ¬ r.Aid B y i) ∧ (∀ z, r.Active z → ¬ r.Joined y z)

end Rows

namespace Rows
variable (r : Rows G c H X) {B : W → Finset L} {y z : W} {i : L}

lemma share (ha : r.Alone B y) (hz : H.Adj y z) (ha' : r.Active z) :
    ¬ r.U y ⊆ r.U z := by
  intro h
  apply ha.2.2 z ha'
  refine ⟨hz,?_⟩
  rw [inter_eq_left.mpr h]
  exact r.bigU ha.1.1

lemma alone_near (ab : r.Anchors B) (ha : r.Alone B y) (hz : H.Adj y z)
    (hfx : r.Fixed z) (hn : (X z).Nonempty) :
    (X z).card = 1 ∧ ∃ k ∈ B z, k ∉ r.U y := by
  have hh := (ab z hfx).1
  have hpos := card_pos.mpr hn
  have hlt : ¬2 ≤ (B z).card := by
    intro h
    obtain ⟨j,hj,hb⟩ := commonL (r.bigU ha.1.1) h
    exact ha.2.1 j hj ⟨z,hz,hfx,hb⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (B z).card by omega)
  exact ⟨by omega,k,hk,fun h => ha.2.1 k h ⟨z,hz,hfx,hk⟩⟩

lemma alone_hit (ab : r.Anchors B) (ha : r.Alone B y) (hz : H.Adj y z)
    {x : V} (hx : x ∈ X z) (ho : i ∉ r.U y) : Hit G (c i) x := by
  rcases r.trichotomy z with hf|hac|hw
  · obtain ⟨h1,k,hk,hko⟩ := r.alone_near ab ha hz hf ⟨x,hx⟩
    have hsing : X z = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton,h1])).symm
    have he := uniqueOut (r.bigU ha.1.1) ho hko
    exact (ab z hf).2.2.2.2 x hsing i (he.symm ▸ hk)
  · have hsub := r.share ha hz hac
    have h1 : (X z).card = 1 := by
      rcases r.kinds hac.1 with h|h
      · exact h.1
      exact False.elim (hsub fun j hj => (mem_union.mp (show j ∈ r.bill z from
        h.2.1.symm ▸ mem_univ _)).resolve_left (r.u.mp hj _ (Or.inr hz)))
    have hi : i ∈ r.U z := by
      by_contra hn
      apply hsub
      have he : r.U y ⊆ univ.erase i :=
        fun j hj => mem_erase.mpr ⟨fun h => ho (h ▸ hj),mem_univ _⟩
      have he' : r.U z ⊆ univ.erase i :=
        fun j hj => mem_erase.mpr ⟨fun h => hn (h ▸ hj),mem_univ _⟩
      have heq : r.U z = univ.erase i := by
        apply eq_of_subset_of_card_le he'
        rw [card_erase_of_mem (mem_univ i),card_univ,show Fintype.card L = 3 from rfl]
        exact r.bigU hac.1
      exact heq.symm ▸ he
    have hsing : X z = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton,h1])).symm
    exact (r.oneU hsing hi).1
  have hsing : X z = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton,hw.1])).symm
  exact (r.oneU hsing (show i ∈ r.U z by rw [hw.2];exact mem_univ _)).1

lemma alone_proper (ab : r.Anchors B) (ha : r.Alone B y) : r.U y ≠ univ := by
  classical
  intro hfull
  have h2 : (X y).card = 2 := (r.kinds ha.1.1).elim
    (fun h => (ha.1.2.1 ⟨h.1,hfull⟩).elim) (fun h => h.1)
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp h2
  obtain ⟨x,hx,hx'⟩ := r.miss a b
  have hn : ∀ t ∈ X y, ¬ Hit G t x := by
    intro t ht
    rw [hab,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hx
    · exact hx'
  obtain ⟨z,hz,hxz⟩ := r.cover _ _ hn
  rcases r.trichotomy z with hf|hac|hw
  · obtain ⟨_,k,_,hko⟩ := r.alone_near ab ha hz hf ⟨x,hxz⟩
    exact hko (hfull.symm ▸ mem_univ _)
  · apply ha.2.2 z hac
    refine ⟨hz,?_⟩
    rw [hfull,univ_inter]
    exact r.bigU hac.1
  exact ha.1.2.2 ⟨h2,hfull,z,hz,hw⟩

lemma alone_out (ab : r.Anchors B) (ha : r.Alone B y) (ho : i ∉ r.U y)
    (a : V) : ∃ t ∈ X y, t ≠ a ∧ t ≠ c i := by
  obtain ⟨x,hx,hx'⟩ := r.miss a (c i)
  by_contra! hn
  have hmiss : ∀ t ∈ X y, ¬ Hit G t x := by
    intro t ht
    by_cases he : t = a
    · exact he.symm ▸ hx
    exact (hn t ht he).symm ▸ hx'
  obtain ⟨z,hz,hxz⟩ := r.cover _ _ hmiss
  exact hx' (r.alone_hit ab ha hz hxz ho)

lemma alone_two (ab : r.Anchors B) (ha : r.Alone B y) :
    (X y).card = 2 ∧ r.bill y = univ := by
  rcases r.kinds ha.1.1 with h|h
  · obtain ⟨a,ha'⟩ := card_eq_one.mp h.1
    obtain ⟨i,hi⟩ := not_forall.mp (fun he => r.alone_proper ab ha (eq_univ_iff_forall.mpr he))
    obtain ⟨t,ht,htn,_⟩ := r.alone_out ab ha hi a
    rw [ha',mem_singleton] at ht
    exact (htn ht).elim
  exact ⟨h.1,h.2.1⟩

lemma alone_no_center (ab : r.Anchors B) (ha : r.Alone B y) : c i ∉ X y := by
  classical
  intro hi
  have hfo := r.f.mpr (show ∃ t ∈ X y, Lock G c t i from ⟨_,hi,Or.inl rfl⟩)
  have ho : i ∉ r.U y := fun h => r.excl h hfo
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (r.alone_two ab ha).1
  rw [hab,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · obtain ⟨t,ht,h1,h2⟩ := r.alone_out ab ha ho b
    rw [hab,mem_insert,mem_singleton] at ht
    exact h1 (ht.resolve_left h2)
  obtain ⟨t,ht,h1,h2⟩ := r.alone_out ab ha ho a
  rw [hab,mem_insert,mem_singleton] at ht
  exact h2 (ht.resolve_left h1)

lemma alone_adj (ab : r.Anchors B) (ha : r.Alone B y) (hz : H.Adj y z) :
    r.Fixed z := by
  have hsub : r.U z ⊆ r.U y := by
    intro j hj
    have he : j ∈ r.bill y := (r.alone_two ab ha).2.symm ▸ mem_univ _
    exact (mem_union.mp he).resolve_left (r.u.mp hj y (Or.inr hz.symm))
  rcases r.trichotomy z with hf|hac|hw
  · exact hf
  · apply False.elim
    apply ha.2.2 z hac
    refine ⟨hz,?_⟩
    rw [inter_eq_right.mpr hsub]
    exact r.bigU hac.1
  exact False.elim (r.alone_proper ab ha (eq_of_subset_of_card_le (subset_univ _) (by
    rw [← hw.2]
    exact card_le_card hsub)))
end Rows

namespace Rows
variable (r : Rows G c H X) {B : W → Finset L}

/- On an edge with two shared options, a new endpoint can answer any
choice at the old one. If neither is assigned, give them distinct shared
omissions. This proves the unprotected case of simultaneous omissions. -/
def Good (B : W → Finset L) (S : Finset W) (o : W → L) :=
  ∀ y ∈ S, r.Active y ∧ o y ∈ r.U y ∧ (r.Alone B y ∨ r.Aid B y (o y) ∨
    ∃ z ∈ S, r.Joined y z ∧ o y ∈ r.U z ∧ o y ≠ o z)

lemma old {S T : Finset W} {o p : W → L} (hg : r.Good B S o)
    (hs : S ⊆ T) (he : ∀ y ∈ S, p y = o y) {y : W} (hy : y ∈ S) :
    r.Active y ∧ p y ∈ r.U y ∧ (r.Alone B y ∨ r.Aid B y (p y) ∨
      ∃ z ∈ T, r.Joined y z ∧ p y ∈ r.U z ∧ p y ≠ p z) := by
  rw [he y hy]
  obtain ⟨ha,hi,h⟩ := hg y hy
  refine ⟨ha,hi,h.imp_right (Or.imp_right ?_)⟩
  rintro ⟨z,hz,hj,hu,hn⟩
  exact ⟨z,hs hz,hj,hu,by rw [he z hz];exact hn⟩

lemma insertion {S : Finset W} {o : W → L} (hg : r.Good B S o)
    {y : W} (ha : r.Active y) (ho : y ∉ S)
    {i : L} (hi : i ∈ r.U y) (hh : r.Alone B y ∨ r.Aid B y i ∨
      ∃ z ∈ S, r.Joined y z ∧ i ∈ r.U z ∧ i ≠ o z) :
    ∃ T, S ⊂ T ∧ ∃ p, r.Good B T p := by
  classical
  let p := fun t => if t = y then i else o t
  have he : ∀ t ∈ S, p t = o t := by
    intro t ht
    exact ite_eq_right (show t ≠ y from fun h => ho (h ▸ ht))
  let T := insert y S
  have hs : S ⊆ T := subset_insert _ _
  refine ⟨T,⟨hs,fun h => ho (h (mem_insert_self _ _))⟩,p,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · have hp : p t = i := by simp [p]
    rw [hp]
    refine ⟨ha,hi,hh.imp_right (Or.imp_right ?_)⟩
    rintro ⟨z,hz,hj,hu,hn⟩
    exact ⟨z,hs hz,hj,hu,by rw [he z hz];exact hn⟩
  exact r.old hg hs he ht

lemma two_insertions {S : Finset W} {o : W → L} (hg : r.Good B S o)
    {y z : W} (ha : r.Active y) (ho : y ∉ S) (hb : r.Active z) (hp : z ∉ S)
    (hj : r.Joined y z) : ∃ T, S ⊂ T ∧ ∃ p, r.Good B T p := by
  classical
  obtain ⟨i,hi,j,hj',hne⟩ := one_lt_card.mp hj.2
  obtain ⟨hiy,hiz⟩ := mem_inter.mp hi
  obtain ⟨hjy,hjz⟩ := mem_inter.mp hj'
  let p := fun t => if t = y then i else if t = z then j else o t
  have he : ∀ t ∈ S, p t = o t := by
    intro t ht
    have h1 : t ≠ y := fun h => ho (h ▸ ht)
    have h2 : t ≠ z := fun h => hp (h ▸ ht)
    simp [p,h1,h2]
  let T := insert y (insert z S)
  have hs : S ⊆ T := (subset_insert _ _).trans (subset_insert _ _)
  have hyT : y ∈ T := mem_insert_self _ _
  have hzT : z ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hy : p y = i := by simp [p]
  have hz : p z = j := by simp [p,hj.1.ne.symm]
  refine ⟨T,⟨hs,fun h => ho (h hyT)⟩,p,?_⟩
  intro t ht
  rcases mem_insert.mp ht with hty|ht
  · rw [hty,hy]
    exact ⟨ha,hiy,Or.inr (Or.inr ⟨z,hzT,hj,hiz,by rw [hz];exact hne⟩)⟩
  rcases mem_insert.mp ht with htz|ht
  · rw [htz,hz]
    have hs' : r.Joined z y := ⟨hj.1.symm,by rw [inter_comm];exact hj.2⟩
    exact ⟨hb,hjz,Or.inr (Or.inr ⟨y,hyT,hs',hjy,by rw [hy];exact hne.symm⟩)⟩
  exact r.old hg hs he ht

def Plan (B : W → Finset L) (o : W → L) :=
  ∀ y, r.Active y → o y ∈ r.U y ∧ (r.Alone B y ∨ r.Aid B y (o y) ∨
    ∃ z, r.Active z ∧ r.Joined y z ∧ o y ∈ r.U z ∧ o y ≠ o z)

lemma plan [Fintype W] (B : W → Finset L) : ∃ o, r.Plan B o := by
  classical
  let A := {S : Finset W | ∃ o, r.Good B S o}
  have hn : A.Nonempty := ⟨∅,fun _ => 0,fun y hy => (notMem_empty y hy).elim⟩
  obtain ⟨S,⟨o,hg⟩,hmax⟩ := A.toFinite.exists_maximal hn
  have hall : ∀ y, r.Active y → y ∈ S := by
    intro y ha
    by_contra ho
    suffices hex : ∃ T, S ⊂ T ∧ ∃ p, r.Good B T p from by
      obtain ⟨T,ht,hp⟩ := hex
      exact ht.2 (hmax hp ht.1)
    by_cases he : ∃ i ∈ r.U y, r.Aid B y i
    · obtain ⟨i,hi,h⟩ := he
      exact r.insertion hg ha ho hi (Or.inr (Or.inl h))
    by_cases hn' : ∃ z, r.Active z ∧ r.Joined y z
    · obtain ⟨z,hz,hj⟩ := hn'
      by_cases hs : z ∈ S
      · obtain ⟨i,hi,hne⟩ := two_other hj.2 (o z)
        exact r.insertion hg ha ho (mem_inter.mp hi).1
          (Or.inr (Or.inr ⟨z,hs,hj,(mem_inter.mp hi).2,hne⟩))
      exact r.two_insertions hg ha ho hz hs hj
    obtain ⟨i,hi,_,_,_⟩ := one_lt_card.mp (r.bigU ha.1)
    exact r.insertion hg ha ho hi (Or.inl ⟨ha,fun i hi h => he ⟨i,hi,h⟩,
      fun z hz h => hn' ⟨z,hz,h⟩⟩)
  refine ⟨o,?_⟩
  intro y ha
  obtain ⟨_,hi,hh⟩ := hg y (hall y ha)
  refine ⟨hi,hh.imp_right (Or.imp_right ?_)⟩
  rintro ⟨z,hz,hj,hu,hn⟩
  exact ⟨z,(hg z hz).1,hj,hu,hn⟩
end Rows

namespace Rows
variable (r : Rows G c H X) {B : W → Finset L} {o : W → L}
  {y z : W} {i : L}

def Seen (H : SimpleGraph W) (P : W → Finset L) (y : W) (i : L) :=
  ∃ z, Hit H y z ∧ i ∈ P z

lemma seen_self {P : W → Finset L} (h : i ∈ P y) : Seen H P y i :=
  ⟨y,Or.inl rfl,h⟩

noncomputable def first (r : Rows G c H X) (B : W → Finset L) (o : W → L) (y : W) :=
  by
    classical
    exact if r.Fixed y then B y else if r.Active y then
      if r.Alone B y then r.U y else (r.bill y).erase (o y) else (∅ : Finset L)

lemma fixed_eq (h : r.Fixed y) : r.first B o y = B y := by
  classical
  simp [first,h]

lemma active_nf (h : r.Active y) : ¬ r.Fixed y :=
  fun he => h.2.2 (he.resolve_left (fun hh => hh h.1))

lemma wild_nf (h : r.Wild y) : ¬ r.Fixed y := by
  intro hf
  have h2 := (hf.resolve_left (fun hh => hh (r.need_wild h))).1
  have h1 := h.1
  omega

lemma wild_eq (h : r.Wild y) : r.first B o y = ∅ := by
  classical
  have hn : ¬ r.Active y := fun a => a.2.1 h
  simp [first,r.wild_nf h,hn]

lemma active_eq (ha : r.Active y) (hn : ¬r.Alone B y) :
    r.first B o y = (r.bill y).erase (o y) := by
  classical
  simp [first,r.active_nf ha,ha,hn]

lemma alone_eq (ha : r.Alone B y) : r.first B o y = r.U y := by
  classical
  simp [first,r.active_nf ha.1,ha.1,ha]

lemma small_first (ab : r.Anchors B) (po : r.Plan B o) (hn : ¬r.Wild y) :
    (r.first B o y).card = min 3 (X y).card := by
  classical
  rcases r.trichotomy y with hf|ha|hw
  · rw [r.fixed_eq hf]
    exact (ab y hf).1
  · by_cases ht : r.Alone B y
    · rw [r.alone_eq ht,(r.alone_two ab ht).1]
      have h1 : ¬3 ≤ (r.U y).card := fun h => r.alone_proper ab ht (fullL h)
      have := r.bigU ha.1
      omega
    rw [r.active_eq ha ht,card_erase_of_mem (show o y ∈ r.bill y from
      mem_union_right _ (po y ha).1)]
    have hl := smallL (r.bill y)
    have hh := ha.1
    unfold Need at hh
    rcases r.kinds ha.1 with h|h
    · rw [r.billEq,h.2.1,card_empty,h.1]
      have h1 : ¬3 ≤ (r.U y).card := fun ht => ha.2.1 ⟨h.1,fullL ht⟩
      have h2 := h.2.2
      omega
    · omega
  exact (hn hw).elim

lemma first_lock (ab : r.Anchors B) (po : r.Plan B o)
    (hi : i ∈ r.F y) (hn : ¬ r.Alone B y) : i ∈ r.first B o y := by
  rcases r.trichotomy y with hf|ha|hw
  · rw [r.fixed_eq hf]
    exact (ab y hf).2.1 hi
  · rw [r.active_eq ha hn]
    exact mem_erase.mpr ⟨fun he => r.excl (po y ha).1 (he ▸ hi),r.lock_present hi⟩
  rw [r.noF hw.2] at hi
  exact (notMem_empty _ hi).elim

lemma first_center (ab : r.Anchors B) (po : r.Plan B o)
    (hi : c i ∈ X y) : i ∈ r.first B o y :=
  r.first_lock ab po (r.f.mpr ⟨_,hi,Or.inl rfl⟩) (fun ha => r.alone_no_center ab ha hi)

lemma alone_give (ab : r.Anchors B) (ha : r.Alone B y) (ho : i ∉ r.U y)
    (hz : H.Adj y z) (hn : (X z).Nonempty) : i ∈ r.first B o z := by
  have hf := r.alone_adj ab ha hz
  obtain ⟨_,k,hk,hko⟩ := r.alone_near ab ha hz hf hn
  rw [r.fixed_eq hf,uniqueOut (r.bigU ha.1.1) ho hko]
  exact hk

lemma alone_self (ab : r.Anchors B) (ha : r.Alone B y) (ho : i ∉ r.U y) :
    Seen H (r.first B o) y i := by
  classical
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp (r.alone_two ab ha).1
  obtain ⟨t,hta,htb⟩ := r.miss a b
  have hh : ∀ x ∈ X y, ¬ Hit G x t := by
    intro x hx
    rw [he,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hta
    · exact htb
  obtain ⟨z,hz,ht⟩ := r.cover _ _ hh
  exact ⟨z,Or.inr hz,r.alone_give ab ha ho hz ⟨t,ht⟩⟩

lemma first_out (ab : r.Anchors B) (po : r.Plan B o) (ho : i ∉ r.U y) :
    Seen H (r.first B o) y i := by
  classical
  rw [r.u] at ho
  push Not at ho
  obtain ⟨z,hz,hiz⟩ := ho
  by_cases ha : r.Alone B z
  · have hzo : i ∉ r.U z := fun h => r.excl h hiz
    rcases hz with rfl|hz
    · exact r.alone_self ab ha hzo
    by_cases hn : (X y).Nonempty
    · exact seen_self (r.alone_give ab ha hzo hz.symm hn)
    obtain ⟨t,ht,htc⟩ := r.cover y (c i) (fun x hx => (hn ⟨x,hx⟩).elim)
    exact ⟨t,Or.inr ht,r.first_center ab po htc⟩
  exact ⟨z,hz,r.first_lock ab po hiz ha⟩

lemma active_keep (ha : r.Active y) (hi : i ∈ r.U y) (hne : i ≠ o y) :
    i ∈ r.first B o y := by
  classical
  by_cases ht : r.Alone B y
  · rw [r.alone_eq ht]
    exact hi
  rw [r.active_eq ha ht]
  exact mem_erase.mpr ⟨hne,mem_union_right _ hi⟩

lemma first_in (ab : r.Anchors B) (po : r.Plan B o)
    (hw : ¬ r.Wild y) (hs : ¬ r.Special y) (hi : i ∈ r.U y) :
    Seen H (r.first B o) y i := by
  by_cases hn : r.Need y
  · have ha : r.Active y := ⟨hn,hw,hs⟩
    by_cases he : i = o y
    · subst i
      rcases (po y ha).2 with ht|⟨z,hz,hf,hb⟩|⟨z,hac,hj,hu,hne⟩
      · exact seen_self (by rw [r.alone_eq ht];exact hi)
      · exact ⟨z,Or.inr hz,by rw [r.fixed_eq hf];exact hb⟩
      · exact ⟨z,Or.inr hj.1,r.active_keep hac hu hne⟩
    exact seen_self (r.active_keep ha hi he)
  have hf : r.Fixed y := Or.inl hn
  exact seen_self (by rw [r.fixed_eq hf];exact (ab y hf).2.2.1 hn hi)

lemma first_single (ab : r.Anchors B)
    (hn : ¬r.Wild y) {x : V} (h1 : X y = {x}) {i : L} (hi : i ∈ r.first B o y) :
    Hit G (c i) x := by
  rcases r.trichotomy y with hf|ha|hw
  · rw [r.fixed_eq hf] at hi
    exact (ab y hf).2.2.2.2 x h1 i hi
  · have hh : (X y).card = 1 := by rw [h1,card_singleton]
    have hne : ¬ r.Alone B y := fun ht => by
      have := (r.alone_two ab ht).1
      omega
    have hfe : r.F y = ∅ := (r.kinds ha.1).elim (fun h => h.2.1)
      (fun h => by have := h.1;omega)
    rw [r.active_eq ha hne] at hi
    have hu := (mem_erase.mp hi).2
    unfold bill at hu
    rw [hfe,empty_union] at hu
    exact (r.oneU h1 hu).1
  exact (hn hw).elim

end Rows

namespace Rows
variable (r : Rows G c H X) {B : W → Finset L} {o : W → L}
  {y z : W} {i : L}

lemma wild_support (ab : r.Anchors B) (po : r.Plan B o)
    (hw : r.Wild y) (k : L) : ∃ j : L, j ≠ k ∧ Seen H (r.first B o) y j := by
  obtain ⟨a,ha⟩ := card_eq_one.mp hw.1
  obtain ⟨x,hx,hk⟩ := r.miss a (c k)
  have hn : ∀ t ∈ X y, ¬ Hit G t x := by
    intro t ht
    rw [ha,mem_singleton] at ht
    exact ht.symm ▸ hx
  obtain ⟨z,hz,hxz⟩ := r.cover _ _ hn
  have sing : (X z).card = 1 → X z = {x} := fun he =>
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxz) (by rw [he,card_singleton])).symm
  have hnw : ¬r.Wild z := by
    intro h
    exact hk (r.oneU (sing h.1) (show k ∈ r.U z by rw [h.2];exact mem_univ _)).1
  have hh := r.small_first ab po hnw
  have hp := card_pos.mpr (show (X z).Nonempty from ⟨_,hxz⟩)
  by_cases hd : (X z).card = 1
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (r.first B o z).card by omega)
    have hit := r.first_single ab hnw (sing hd) hj
    exact ⟨j,fun he => hk (he ▸ hit),z,Or.inr hz,hj⟩
  obtain ⟨j,hj,hne⟩ := two_other (show 2 ≤ (r.first B o z).card by omega) k
  exact ⟨j,hne,z,Or.inr hz,hj⟩

def Patch (r : Rows G c H X) (P : W → Finset L) (y : W) (T : Finset L) :=
  P y ⊆ T ∧ T.card ≤ (X y).card ∧
  (r.Wild y → ∀ z, H.Adj y z → r.Special z → 0 ∈ T) ∧
  (∀ i, Seen H P y i ∨ i ∈ T ∨ r.Special y ∧ i = 0)

lemma patch (ab : r.Anchors B) (po : r.Plan B o) (y : W) :
    ∃ T, r.Patch (r.first B o) y T := by
  classical
  by_cases hw : r.Wild y
  · by_cases hn : ∃ z, H.Adj y z ∧ r.Special z
    · obtain ⟨z,hz,hs⟩ := hn
      have hf : r.Fixed z := Or.inr hs
      refine ⟨{0},by rw [r.wild_eq hw];exact empty_subset _,by rw [card_singleton,hw.1],
        fun _ _ _ _ => mem_singleton_self _,?_⟩
      intro i
      by_cases hi : i = 0
      · exact Or.inr (Or.inl (mem_singleton.mpr hi))
      left
      refine ⟨z,Or.inr hz,?_⟩
      rw [r.fixed_eq hf,(ab z hf).2.2.2.1 hs]
      exact mem_erase.mpr ⟨hi,mem_univ _⟩
    by_cases hm : ∃ i, ¬ Seen H (r.first B o) y i
    · obtain ⟨i,hi⟩ := hm
      refine ⟨{i},by rw [r.wild_eq hw];exact empty_subset _,by rw [card_singleton,hw.1],
        fun _ z hz hs => (hn ⟨z,hz,hs⟩).elim,?_⟩
      intro j
      by_cases hj : Seen H (r.first B o) y j
      · exact Or.inl hj
      right
      left
      apply mem_singleton.mpr
      by_contra hji
      have ex : ∃ k : L, k ≠ i ∧ k ≠ j := by
        exact (show ∀ a b : L, ∃ k : L, k ≠ a ∧ k ≠ b by decide) i j
      obtain ⟨k,hki,hkj⟩ := ex
      obtain ⟨m,hmk,hm'⟩ := r.wild_support ab po hw k
      have hh : ∀ a b d m : L, a ≠ b → d ≠ a → d ≠ b → m ≠ d → m = a ∨ m = b := by decide
      rcases hh j i k m hji hkj hki hmk with he|he
      · exact hj (he ▸ hm')
      exact hi (he ▸ hm')
    refine ⟨∅,by rw [r.wild_eq hw],by simp,fun _ z hz hs => (hn ⟨z,hz,hs⟩).elim,?_⟩
    exact fun i => Or.inl (by by_contra h;exact hm ⟨i,h⟩)
  refine ⟨r.first B o y,Subset.rfl,?_,fun h => (hw h).elim,?_⟩
  · rw [r.small_first ab po hw]
    exact min_le_right _ _
  intro i
  by_cases hs : r.Special y
  · by_cases hi : i = 0
    · exact Or.inr (Or.inr ⟨hs,hi⟩)
    have hf : r.Fixed y := Or.inr hs
    right
    left
    rw [r.fixed_eq hf,(ab y hf).2.2.2.1 hs]
    exact mem_erase.mpr ⟨hi,mem_univ _⟩
  by_cases hi : i ∈ r.U y
  · exact Or.inl (r.first_in ab po hw hs hi)
  exact Or.inl (r.first_out ab po hi)

include r in
lemma project [Fintype W] :
    ∃ P : W → Finset L, (∀ y, (P y).card ≤ (X y).card) ∧ ∀ y i, Seen H P y i := by
  obtain ⟨B,ab⟩ := r.anchor
  obtain ⟨o,po⟩ := r.plan B
  choose P hp using r.patch ab po
  refine ⟨P,fun y => (hp y).2.1,?_⟩
  intro y i
  rcases (hp y).2.2.2 i with ⟨z,hz,hi⟩|hi|⟨hs,rfl⟩
  · exact ⟨z,hz,(hp z).1 hi⟩
  · exact seen_self hi
  obtain ⟨z,hz,hw⟩ := hs.2.2
  exact ⟨z,Or.inr hz,(hp z).2.2.1 hw y hz.symm hs⟩
end Rows

lemma count [Fintype V] [Fintype W] [Nonempty V] {h : ℕ}
    (hg : Miss G) (hh : ∀ S : Finset W, Dom H S → h ≤ S.card)
    (D : Finset (V × W)) (hd : Dom (G.boxProd H) D) : 3 * h ≤ D.card := by
  classical
  obtain ⟨K,hle,c,hc⟩ := triple hg
  let Y := fun y => D.filter (fun p => p.2 = y)
  let X := fun y => (Y y).image Prod.fst
  have rows : Rows K c H X := by
    refine ⟨hc,?_⟩
    intro y x ho
    have loc : ∀ a b, (a,b) ∈ D → a ∈ X b :=
      fun a b hm => mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hm,rfl⟩,rfl⟩
    obtain ⟨⟨a,b⟩,hm,he|ha⟩ := hd (x,y) (mem_univ _)
    · exact (ho x (loc _ _ (he ▸ hm)) (Or.inl rfl)).elim
    rcases boxProd_adj.mp ha with ⟨had,hby⟩|⟨had,hax⟩
    · change b = y at hby
      subst b
      exact (ho a (loc _ _ hm) (Or.inr (hle had))).elim
    change a = x at hax
    subst a
    exact ⟨b,had.symm,loc _ _ hm⟩
  obtain ⟨P,hcap,hseen⟩ := rows.project
  let T := fun i : L => univ.filter (fun y => i ∈ P y)
  have hdom : ∀ i, h ≤ (T i).card := by
    intro i
    apply hh
    intro y _
    obtain ⟨z,hz,hi⟩ := hseen y i
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hi⟩,flip hz⟩
  have heq : ∑ i : L, (T i).card = ∑ y, (P y).card := by
    have hx : ∀ i : L, (T i).card = ∑ y, if i ∈ P y then 1 else 0 := by
      intro i
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    simp_rw [hx]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hy : univ.filter (fun i => i ∈ P y) = P y := by ext i; simp
    rw [hy]
    rfl
  have hbound : ∑ y, (X y).card ≤ D.card := by
    have hd' : D.card = ∑ y, (Y y).card := card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := D) (t := (univ : Finset W)) (fun _ _ => mem_univ _)
    rw [hd']
    exact sum_le_sum fun _ _ => card_image_le
  calc
    3 * h = ∑ _ : L, h := by rw [sum_const, nsmul_eq_mul,card_univ];rfl
    _ ≤ ∑ i : L, (T i).card := sum_le_sum (fun i _ => hdom i)
    _ = ∑ y, (P y).card := heq
    _ ≤ ∑ y, (X y).card := sum_le_sum fun y _ => hcap y
    _ ≤ D.card := hbound

lemma miss_of_three [Fintype V] (h : ∀ S : Finset V, Dom G S → 3 ≤ S.card) :
    Miss G := by
  classical
  intro a b
  by_contra! hn
  have hdom : Dom G {a,b} := by
    intro x _
    by_cases ha : Hit G a x
    · exact ⟨a,by simp,ha⟩
    exact ⟨b,by simp,hn x ha⟩
  have := (h _ hdom).trans card_le_two
  omega

end Triple

theorem Conjectures.Vizing.DominationThreeAllPartners : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    minD G Finset.univ 3 → minD H Finset.univ h →
    ∀ D : Finset (V × W), cov (G.boxProd H) D Finset.univ → 3 * h ≤ D.card) := by
  classical
  intro V W fV fW G H h cov minD hg hh D hd
  obtain ⟨S,hs,_⟩ := hg.1
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let _ : Nonempty V := ⟨v⟩
  have hm : Triple.Miss G := Triple.miss_of_three fun T ht => hg.2 ⟨T,rfl,ht⟩
  exact Triple.count hm (fun U hu => hh.2 ⟨U,rfl,hu⟩) D hd
