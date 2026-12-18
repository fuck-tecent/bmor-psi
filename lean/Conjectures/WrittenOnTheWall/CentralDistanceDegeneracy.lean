import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/- Written on the Wall II, conjecture 434e.
Independent proof. A separate formal proof is registered as
PALOMAR-2026-12-15-000024, formal-conjectures PR 10581.
For center distance at least three we extract two disjoint geodesic
segments beyond every closed neighborhood. For distance two we instead
construct a specific induced witness for complement degeneracy. -/

namespace Wall434E

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

def Sparse (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w

lemma extend [Fintype V] (U K : Finset V) (hsub : K ⊆ U) (hk : Sparse G K) :
    ∃ I : Finset V, K ⊆ I ∧ I ⊆ U ∧ Sparse G I ∧
      ∀ v ∈ U, v ∉ I → ∃ w ∈ I, G.Adj v w := by
  classical
  let A := U.powerset.filter (fun I => K ⊆ I ∧ Sparse G I)
  have hm : K ∈ A := mem_filter.mpr ⟨mem_powerset.mpr hsub, Subset.rfl, hk⟩
  obtain ⟨I, hi, hmax⟩ := A.exists_max_image Finset.card ⟨K, hm⟩
  obtain ⟨hiU, hiK, hs⟩ := mem_filter.mp hi
  have hI := mem_powerset.mp hiU
  refine ⟨I, hiK, hI, hs, ?_⟩
  intro v hv hvi
  by_contra! hc
  have hsp : Sparse G (insert v I) := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hxi
    · rcases mem_insert.mp hy with rfl|hyi
      · exact G.loopless.irrefl _
      · exact hc y hyi
    · rcases mem_insert.mp hy with rfl|hyi
      · exact fun ha => hc x hxi ha.symm
      · exact hs x hxi y hyi
  have hi' : insert v I ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hI), hiK.trans (subset_insert _ _), hsp⟩
  have := hmax _ hi'
  rw [card_insert_of_notMem hvi] at this
  omega

def domSizes (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ D : Finset V, D.card = k ∧ Sparse G D ∧
    ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}

def swSizes (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {k : ℕ | ∃ S : Finset V, S.Nonempty ∧
    ∀ v ∈ S, k ≤ (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card}

lemma sw_from_degree [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) (hne : S.Nonempty) (k : ℕ)
    (hd : ∀ v ∈ S, k + (S.filter (G.Adj v)).card ≤ S.card + 1) :
    k ≤ sSup (swSizes G) + 2 := by
  have bounded : BddAbove (swSizes G) := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨T, ⟨v,hv⟩, hm⟩
    exact (hm v hv).trans (card_le_univ _)
  have hm : k - 2 ∈ swSizes G := by
    refine ⟨S, hne, ?_⟩
    intro v hv
    have hcount := card_filter_add_card_filter_not (s := S) (fun u => u ≠ v ∧ ¬ G.Adj v u)
    have sub : S.filter (fun u => ¬(u ≠ v ∧ ¬ G.Adj v u)) ⊆ insert v (S.filter (G.Adj v)) := by
      intro u hu
      obtain ⟨hus, hcond⟩ := mem_filter.mp hu
      by_cases he : u = v
      · exact mem_insert.mpr (Or.inl he)
      have ha : G.Adj v u := by
        by_contra hn
        exact hcond ⟨he,hn⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hus,ha⟩)
    have hh := (card_le_card sub).trans (card_insert_le v _)
    have := hd v hv
    omega
  have := le_csSup bounded hm
  omega

namespace LongRoute

open scoped ENat

def Leg (G : SimpleGraph V) (x : V) (F : ℕ → V) (n : ℕ) : Prop :=
  (∀ i < n, 2 ≤ G.dist x (F i)) ∧
  (∀ i < n, ∀ j < n, F i = F j → i = j) ∧
  (∀ i, i + 1 < n → G.Adj (F i) (F (i + 1)))

omit [DecidableEq V] in
lemma geo (h : G.Connected) (x y : V) :
    ∃ F : ℕ → V,
      (∀ i ≤ G.dist x y, G.dist x (F i) = i) ∧
      (∀ i < G.dist x y, G.Adj (F i) (F (i + 1))) ∧
      (∀ i j, i ≤ j → G.dist (F i) (F j) ≤ j - i) ∧
      (∀ i, G.dist (F i) y ≤ G.dist x y - i) := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist x y
  refine ⟨w.getVert, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hl := dist_le (w.take i)
    have hr := dist_le (w.drop i)
    rw [Walk.take_length, hw, inf_eq_left.mpr hi] at hl
    rw [Walk.drop_length, hw] at hr
    have ht := h.dist_triangle (u := x) (v := w.getVert i) (w := y)
    omega
  · intro i hi
    exact w.adj_getVert_succ (hw.symm ▸ hi)
  · intro i j hij
    have ht := dist_le ((w.drop i).take (j - i))
    rw [Walk.take_length, Walk.drop_getVert, Nat.add_sub_of_le hij] at ht
    exact ht.trans inf_le_left
  · intro i
    have hr := dist_le (w.drop i)
    rwa [Walk.drop_length, hw] at hr

omit [DecidableEq V] in
lemma cut {x : V} {F : ℕ → V} {D : ℕ} (hF : ∀ i ≤ D, G.dist x (F i) = i)
    (hA : ∀ i < D, G.Adj (F i) (F (i + 1))) (a n : ℕ)
    (ha : 2 ≤ a) (hn : a + n ≤ D + 1) :
    Leg G x (fun i => F (a + i)) n := by
  constructor
  · intro i hi
    rw [hF _ (by omega)]
    omega
  constructor
  · intro i hi j hj hij
    have he := congrArg (G.dist x) hij
    rw [hF _ (by omega), hF _ (by omega)] at he
    omega
  · intro i hi
    exact hA (a + i) (by omega)

omit [DecidableEq V] in
lemma depths [Fintype V] (h : G.Connected) (v : V) (r : ℕ)
    (ha : ∀ c ∈ G.center, r ≤ G.dist v c) :
    (∀ x, ∃ y, r ≤ G.dist x y ∧ ∀ w, G.dist x w ≤ G.dist x y) ∧
    (∀ z, z ∉ G.center → ∃ w, r < G.dist z w) := by
  let _ : Nonempty V := ⟨v⟩
  have hr : (r : ℕ∞) ≤ G.radius := by
    obtain ⟨c,hc⟩ := G.center_nonempty
    rw [← (G.mem_center_iff c).mp hc]
    have hc' := ha c hc
    rw [dist_comm] at hc'
    have hcc : (r : ℕ∞) ≤ ↑(G.dist c v) := by exact_mod_cast hc'
    rw [(h c v).coe_dist_eq_edist] at hcc
    exact hcc.trans G.edist_le_eccent
  constructor
  · intro x
    obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
    refine ⟨y, ?_, ?_⟩
    · have hxy := hr.trans (G.radius_le_eccent (u := x))
      rw [← hy, ← (h x y).coe_dist_eq_edist] at hxy
      exact_mod_cast hxy
    · intro w
      have hw := G.edist_le_eccent (u := x) (v := w)
      rw [← hy, ← (h x y).coe_dist_eq_edist, ← (h x w).coe_dist_eq_edist] at hw
      exact_mod_cast hw
  · intro z hz
    obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite z
    have hz' : G.radius < G.eccent z :=
      lt_of_le_of_ne G.radius_le_eccent (fun he => hz ((G.mem_center_iff z).mpr he.symm))
    have hh := hr.trans_lt hz'
    rw [← hw, ← (h z w).coe_dist_eq_edist] at hh
    exact ⟨w, by exact_mod_cast hh⟩

/- Outside the closed neighbourhood of each root x, two disjoint paths
  have a combined 2r - 2 vertices, permitting the second path to be empty.
  On a longest geodesic from x inspect the two consecutive positions
  D - r and D - r + 1. If both are central, v itself can be the second
  endpoint; otherwise choose a far point from a noncentral position. -/
set_option maxHeartbeats 800000 in
omit [DecidableEq V] in
lemma legs [Fintype V] (h : G.Connected) (v x : V) (r : ℕ) (hr : 3 ≤ r)
    (ha : ∀ c ∈ G.center, r ≤ G.dist v c) :
    ∃ p q : ℕ, ∃ P Q : ℕ → V, 2 ≤ p ∧ p + q = 2 * r - 2 ∧
      Leg G x P p ∧ Leg G x Q q ∧ (∀ i < p, ∀ j < q, P i ≠ Q j) := by
  obtain ⟨hdeep, hfar⟩ := depths h v r ha
  obtain ⟨y, hy, hmax⟩ := hdeep x
  obtain ⟨F, hF, hA, hB, _⟩ := geo h x y
  by_cases hd : 2 * r - 1 ≤ G.dist x y
  · refine ⟨2 * r - 2, 0, fun i => F (2 + i), fun j => F (2 + j),
      by omega, by omega, cut hF hA 2 _ le_rfl (by omega),
      cut hF hA 2 _ le_rfl (by omega), ?_⟩
    intro i hi j hj
    omega
  let s := G.dist x y - r
  have h0 : G.dist x (F s) = s := hF s (by omega)
  have h1 : G.dist x (F (s + 1)) = s + 1 := hF _ (by omega)
  have hex : ∃ w, r - s ≤ G.dist x w ∧ r ≤ G.dist (F (s + 1)) w := by
    by_cases hc : F (s + 1) ∈ G.center
    · by_cases hc' : F s ∈ G.center
      · have hv := ha (F s) hc'
        have hv' := ha (F (s + 1)) hc
        rw [dist_comm] at hv hv'
        have ht := h.dist_triangle (u := F s) (v := x) (w := v)
        rw [dist_comm (u := F s) (v := x)] at ht
        exact ⟨v, by omega, hv'⟩
      · obtain ⟨w, hw⟩ := hfar _ hc'
        have ht := h.dist_triangle (u := F s) (v := x) (w := w)
        rw [dist_comm (u := F s) (v := x)] at ht
        have hu := h.dist_triangle (u := F s) (v := F (s + 1)) (w := w)
        have hb := hB s (s + 1) (by omega)
        exact ⟨w, by omega, by omega⟩
    · obtain ⟨w, hw⟩ := hfar _ hc
      have ht := h.dist_triangle (u := F (s + 1)) (v := x) (w := w)
      rw [dist_comm (u := F (s + 1)) (v := x)] at ht
      exact ⟨w, by omega, by omega⟩
  obtain ⟨w, hw, hw'⟩ := hex
  have hwmax := hmax w
  obtain ⟨H, hH, hC, _, hE⟩ := geo h x w
  let p := G.dist x y - 1
  let q := r - s - 1
  let a := G.dist x w + 1 - q
  refine ⟨p, q, fun i => F (2 + i), fun j => H (a + j), by omega, by omega,
    cut hF hA _ _ le_rfl (by omega), cut hH hC _ _ (by omega) (by omega), ?_⟩
  intro i hi j hj heq
  change F (2 + i) = H (a + j) at heq
  have hd1 := hF (2 + i) (by omega)
  have hd2 := hH (a + j) (by omega)
  rw [heq] at hd1
  have he := hE (a + j)
  have ht := h.dist_triangle (u := F (s + 1)) (v := F (2 + i)) (w := w)
  rw [← heq] at he
  by_cases hle : s + 1 ≤ 2 + i
  · have hb := hB _ _ hle
    omega
  · have hb := hB (2 + i) (s + 1) (by omega)
    rw [dist_comm] at hb
    omega

end LongRoute

lemma pair [Fintype V] (x y : V) (hna : ¬ G.Adj x y) :
    ∃ I : Finset V, x ∈ I ∧ y ∈ I ∧ Sparse G I ∧ sInf (domSizes G) ≤ I.card := by
  have sp : Sparse G {x,y} := by
    intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact G.loopless.irrefl _
    · exact hna
    · exact fun h => hna h.symm
    · exact G.loopless.irrefl _
  obtain ⟨I,hI,_,hs,hd⟩ := extend univ {x,y} (subset_univ _) sp
  refine ⟨I, hI (by simp), hI (by simp), hs, Nat.sInf_le ?_⟩
  exact ⟨I,rfl,hs,fun u => hd u (mem_univ u)⟩

namespace LongRoute

def missed (I : Finset V) (F : ℕ → V) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => F i ∉ I)

/- Every selected path index except zero accounts for a distinct
  unselected predecessor. -/
lemma missing {x : V} {I : Finset V} (hs : Sparse G I)
    {F : ℕ → V} {n : ℕ} (hl : Leg G x F n) :
    n ≤ 2 * (missed I F n).card + (if F 0 ∈ I then 1 else 0) := by
  let C := (range n).filter (fun i => F i ∈ I)
  let T := missed I F n
  have hct : C.card + T.card = n := by
    simpa only [C,T,missed,card_range] using card_filter_add_card_filter_not
      (s := range n) (fun i => F i ∈ I)
  have hshift : (C.erase 0).card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => i - 1)
    · intro i hi
      obtain ⟨hi0,hi'⟩ := mem_erase.mp hi
      obtain ⟨hir,hfi⟩ := mem_filter.mp hi'
      have hin := mem_range.mp hir
      refine mem_filter.mpr ⟨mem_range.mpr (by change i - 1 < n; omega), ?_⟩
      intro he
      have had := hl.2.2 (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at had
      exact hs _ he _ hfi had
    · intro i hi j hj he
      have hi' := (mem_erase.mp hi).1
      have hj' := (mem_erase.mp hj).1
      change i - 1 = j - 1 at he
      omega
  change n ≤ 2 * T.card + _
  split
  · have := card_le_card (show C ⊆ insert 0 (C.erase 0) from by
      intro i hi
      by_cases h : i = 0
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_erase.mpr ⟨h,hi⟩))
    have := this.trans (card_insert_le 0 _)
    omega
  · next hn =>
      have hn0 : 0 ∉ C := fun h => hn (mem_filter.mp h).2
      rw [erase_eq_of_notMem hn0] at hshift
      omega

lemma miss_image [Fintype V] [DecidableRel G.Adj] {x : V} (I : Finset V)
    {F : ℕ → V} {n : ℕ} (hl : Leg G x F n) :
    ((missed I F n).image F).card = (missed I F n).card ∧
    Disjoint (I ∪ univ.filter (G.Adj x)) ((missed I F n).image F) := by
  constructor
  · apply card_image_of_injOn
    intro i hi j hj he
    exact hl.2.1 i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) he
  · apply Finset.disjoint_left.mpr
    intro u hu hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    obtain ⟨hir,hni⟩ := mem_filter.mp hi
    rcases mem_union.mp hu with h|h
    · exact hni h
    have ht := hl.1 i (mem_range.mp hir)
    have h1 := dist_eq_one_iff_adj.mpr (mem_filter.mp h).2
    omega

end LongRoute
open LongRoute

theorem many [Fintype V] [DecidableRel G.Adj] (h : G.Connected) (v : V)
    (r : ℕ) (hr : 3 ≤ r) (ha : ∀ c ∈ G.center, r ≤ G.dist v c) :
    sInf (domSizes G) + r ≤ sSup (swSizes G) + 2 := by
  apply sw_from_degree univ ⟨v,mem_univ _⟩
  intro x _
  obtain ⟨p,q,P,Q,hp,hsum,hl,hm,hdis⟩ := legs h v x r hr ha
  have hn : ¬ G.Adj x (P 1) := by
    intro had
    have hd := dist_eq_one_iff_adj.mpr had
    have := hl.1 1 hp
    omega
  obtain ⟨I,hx,h1,hI,hdom⟩ := pair x _ hn
  have h0 : P 0 ∉ I := fun he => hI _ he _ h1 (hl.2.2 0 hp)
  have hc := missing hI hl
  rw [ite_eq_right h0] at hc
  have hd := missing hI hm
  have hI' : Disjoint I (univ.filter (G.Adj x)) :=
    Finset.disjoint_left.mpr fun u hu ha' => hI x hx u hu (mem_filter.mp ha').2
  obtain ⟨hpc,hpi⟩ := miss_image I hl
  obtain ⟨hqc,hqi⟩ := miss_image I hm
  have hcross : Disjoint ((missed I P p).image P) ((missed I Q q).image Q) := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,he⟩ := mem_image.mp hu'
    exact hdis i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) he.symm
  have hdj := disjoint_union_right.mpr ⟨hpi,hqi⟩
  have hcount := card_le_univ ((I ∪ univ.filter (G.Adj x)) ∪
    ((missed I P p).image P ∪ (missed I Q q).image Q))
  rw [card_union_of_disjoint hdj,card_union_of_disjoint hI',
    card_union_of_disjoint hcross,hpc,hqc] at hcount
  rw [card_univ]
  split at hd <;> omega

/- At distance two, choose a minimum-degree vertex among those with no
  center in the closed neighbourhood. For every neighbor x a farthest
  vertex z from x has a neighbor u outside the original neighborhood:
  otherwise z would be a better minimum-degree choice. -/
omit [DecidableEq V] in
lemma remote [Fintype V] [DecidableRel G.Adj] (h : G.Connected) (v : V)
    (ha : ∀ c ∈ G.center, 2 ≤ G.dist v c) :
    ∃ w : V, ∀ x, G.Adj w x → ∃ z u, 2 < G.dist x z ∧ G.Adj z u ∧ ¬ G.Adj w u := by
  classical
  let A := univ.filter (fun w => w ∉ G.center ∧ ∀ c, G.Adj w c → c ∉ G.center)
  have hv : v ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro hc
      have := ha v hc
      rw [dist_self] at this
      omega
    · intro c had hc
      have := ha c hc
      rw [dist_eq_one_iff_adj.mpr had] at this
      omega
  obtain ⟨w,hw,hmin⟩ := A.exists_min_image (fun w => (univ.filter (G.Adj w)).card) ⟨v,hv⟩
  refine ⟨w,?_⟩
  intro x hx
  have hn := (mem_filter.mp hw).2.2
  have hnx := hn x hx
  obtain ⟨z,hz⟩ := G.exists_edist_eq_eccent_of_finite x
  have hlt : G.radius < G.eccent x :=
    lt_of_le_of_ne G.radius_le_eccent (fun he => hnx ((G.mem_center_iff x).mpr he.symm))
  have hnz : z ∉ G.center := by
    intro hzc
    have hle := G.edist_le_eccent (u := z) (v := x)
    rw [edist_comm,hz,(G.mem_center_iff z).mp hzc] at hle
    exact hlt.not_ge hle
  have hdist : 2 < G.dist x z := by
    obtain ⟨b,hb⟩ := (depths h v 2 ha).2 x hnx
    have hle := G.edist_le_eccent (u := x) (v := b)
    rw [← hz,← (h x b).coe_dist_eq_edist,← (h x z).coe_dist_eq_edist] at hle
    have hh : G.dist x b ≤ G.dist x z := by exact_mod_cast hle
    omega
  have hout : ∃ u, G.Adj z u ∧ ¬ G.Adj w u := by
    by_contra! hsub
    have hmz : z ∈ A := mem_filter.mpr ⟨mem_univ _,hnz,fun y hy => hn y (hsub y hy)⟩
    have hss : univ.filter (G.Adj z) ⊂ univ.filter (G.Adj w) := by
      constructor
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,hsub y (mem_filter.mp hy).2⟩
      · intro hs
        have had := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,hx⟩))).2
        have := dist_eq_one_iff_adj.mpr had.symm
        omega
    exact (card_lt_card hss).not_ge (hmin _ hmz)
  obtain ⟨u,hu,hnu⟩ := hout
  exact ⟨z,u,hdist,hu,hnu⟩

lemma extra [DecidableRel G.Adj] {S I : Finset V} {t q : V}
    (ht : t ∈ I) (hs : Sparse G I) (hsub : I ⊆ S)
    (hq : q ∈ S) (hout : q ∉ I) (hna : ¬ G.Adj t q) :
    I.card ≤ (S.filter (fun u => u ≠ t ∧ ¬ G.Adj t u)).card := by
  have hin : insert q (I.erase t) ⊆ S.filter (fun u => u ≠ t ∧ ¬ G.Adj t u) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact mem_filter.mpr ⟨hq,fun he => hout (he.symm ▸ ht),hna⟩
    obtain ⟨hne,hi⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨hsub hi,hne,hs t ht u hi⟩
  have hn : q ∉ I.erase t := fun h => hout (mem_erase.mp h).2
  have hcard := card_le_card hin
  rw [card_insert_of_notMem hn,card_erase_add_one ht] at hcard
  exact hcard

omit [DecidableEq V] in
lemma apart (h : G.Connected) {x z u : V} (hd : 2 < G.dist x z) (had : G.Adj z u) :
    ¬ G.Adj x u := by
  intro hu
  have ht := h.dist_triangle (u := x) (v := u) (w := z)
  rw [dist_eq_one_iff_adj.mpr hu,dist_eq_one_iff_adj.mpr had.symm] at ht
  omega

lemma two [Fintype V] [DecidableRel G.Adj] [Nontrivial V]
    (h : G.Connected) (v : V) (ha : ∀ c ∈ G.center, 2 ≤ G.dist v c) :
    sInf (domSizes G) ≤ sSup (swSizes G) := by
  classical
  obtain ⟨w,hw⟩ := remote h v ha
  obtain ⟨y,hy⟩ := exists_ne w
  obtain ⟨x,hx⟩ := (h w y).nonempty_neighborSet_left hy.symm
  change G.Adj w x at hx
  obtain ⟨z,u,hz,hzu,hwu⟩ := hw x hx
  obtain ⟨J,hwJ,huJ,hJ,hj⟩ := pair _ _ hwu
  let S := J ∪ univ.filter (fun t => ∃ a, G.Adj w a ∧ ¬ G.Adj a t)
  have hJS : J ⊆ S := subset_union_left
  have includeS : ∀ {a t}, G.Adj w a → ¬ G.Adj a t → t ∈ S :=
    fun {a _} hwa hat => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,hwa,hat⟩)
  have bounded : BddAbove (swSizes G) := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨T, ⟨a,hA⟩, hm⟩
    exact (hm a hA).trans (card_le_univ _)
  apply le_csSup bounded
  refine ⟨S,⟨w,hJS hwJ⟩,?_⟩
  intro t ht
  by_cases hwt : G.Adj w t
  · obtain ⟨b,a,hb,hba,_⟩ := hw t hwt
    have htb : ¬ G.Adj t b := by
      intro had
      rw [dist_eq_one_iff_adj.mpr had] at hb
      omega
    obtain ⟨K,htK,hbK,hs,hk⟩ := pair _ _ htb
    have hKS : K ⊆ S := fun e he => includeS hwt (hs t htK e he)
    have hta := apart h hb hba
    exact hk.trans (extra htK hs hKS (includeS hwt hta) (fun he => hs b hbK a he hba) hta)
  by_cases hmem : ∃ a, G.Adj w a ∧ ¬ G.Adj a t
  · obtain ⟨a,hwa,hat⟩ := hmem
    obtain ⟨K,haK,htK,hs,hk⟩ := pair _ _ hat
    have hKS : K ⊆ S := fun e he => includeS hwa (hs a haK e he)
    exact hk.trans (extra htK hs hKS (hJS hwJ) (fun he => hs w he a haK hwa)
      (fun he => hwt he.symm))
  have htJ : t ∈ J := (mem_union.mp ht).resolve_right (fun he => hmem (mem_filter.mp he).2)
  have hxt : G.Adj x t := by
    by_contra hn
    exact hmem ⟨x,hx,hn⟩
  have hxz : ¬ G.Adj x z := by
    intro had
    rw [dist_eq_one_iff_adj.mpr had] at hz
    omega
  exact hj.trans (extra htJ hJ hJS (includeS hx hxz) (fun he => hJ z he u huJ hzu)
    (fun he => apart h hz he.symm hxt))

lemma small [Fintype V] [DecidableRel G.Adj] (v : V) :
    sInf (domSizes G) + 1 ≤ sSup (swSizes G) + 2 := by
  obtain ⟨I,hv,_,hs,hi⟩ := pair v v (G.loopless.irrefl _)
  apply sw_from_degree I ⟨v,hv⟩
  intro u hu
  have he : I.filter (G.Adj u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hs u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  rw [he,card_empty]
  omega

end Wall434E

theorem Conjectures.WrittenOnTheWall.CentralDistanceDegeneracy : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V → 
      let ι := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        (∀ v ∈ D, ∀ w ∈ D, ¬ G.Adj v w) ∧
        ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}
      let W := sSup {k : ℕ | ∃ S : Finset V, S.Nonempty ∧
        ∀ v ∈ S, k ≤ (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card}
      let R := fun v : V => sInf {k : ℕ | ∃ u ∈ G.center, G.dist v u = k}
      ∀ v : V, ι + R v ≤ W + 2) := by
  intro V fV dV G dG h hn ι W R v
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r := sInf {k : ℕ | ∃ u ∈ G.center, G.dist v u = k}
  have ha : ∀ c ∈ G.center, r ≤ G.dist v c :=
    fun c hc => Nat.sInf_le ⟨c,hc,rfl⟩
  change sInf (Wall434E.domSizes G) + r ≤ sSup (Wall434E.swSizes G) + 2
  by_cases hr : 3 ≤ r
  · exact Wall434E.many h v r hr ha
  by_cases h2 : 2 ≤ r
  · have he := Wall434E.two h v (fun c hc => h2.trans (ha c hc))
    omega
  have he := Wall434E.small (G := G) v
  omega
