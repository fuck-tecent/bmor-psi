import Mathlib

/-!
# Tuza Conjecture for Graphs with 4-Degenerate High-Multiplicity Edges

We prove `Conjectures.Erdos.TuzaFourDegenerateHighEdges`:
for any finite simple graph `E` whose subgraph `H` of edges belonging to at least
three triangles is 4-degenerate, there exist an edge-disjoint triangle packing `P`
and an edge triangle-cover `B` with `B.card ≤ 2 * P.card`.
-/

namespace TuzaFourDegenerateAux

open Finset

section BasicGraph

variable {V : Type} [DecidableEq V]

/-- Vertices incident to at least one edge of `F`. -/
def supp (F : Finset (Finset V)) : Finset V :=
  F.biUnion id

/-- Degree of vertex `x` in edge set `F`. -/
def deg (F : Finset (Finset V)) (x : V) : ℕ :=
  (F.filter (fun e => x ∈ e)).card

/-- Vertices of degree at least 3 in `F`. -/
def high (F : Finset (Finset V)) : Finset V :=
  (supp F).filter (fun x => 3 ≤ deg F x)

/-- Every element of `E` is a 2-element set. -/
def IsGraph (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2

/-- Neighborhood of `x` in `F`. -/
def nbrs (F : Finset (Finset V)) (x : V) : Finset V :=
  (F.filter (fun e => x ∈ e)).biUnion (fun e => e.erase x)

lemma mem_supp_iff {F : Finset (Finset V)} {x : V} :
    x ∈ supp F ↔ ∃ e ∈ F, x ∈ e := by
  simp [supp]

lemma deg_pos_iff_mem_supp {F : Finset (Finset V)} {x : V} :
    0 < deg F x ↔ x ∈ supp F := by
  simp [deg, Finset.card_pos, Finset.Nonempty, mem_supp_iff]

lemma deg_eq_zero_of_not_mem_supp {F : Finset (Finset V)} {x : V} (hx : x ∉ supp F) :
    deg F x = 0 := by
  by_contra h
  exact hx (deg_pos_iff_mem_supp.mp (Nat.pos_of_ne_zero h))

lemma deg_mono {D F : Finset (Finset V)} (h : D ⊆ F) (x : V) :
    deg D x ≤ deg F x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma supp_mono {D F : Finset (Finset V)} (h : D ⊆ F) :
    supp D ⊆ supp F :=
  Finset.biUnion_subset_biUnion_of_subset_left id h

lemma other_of_mem_edge {e : Finset V} {x : V} (he : e.card = 2) (hx : x ∈ e) :
    ∃ y : V, y ≠ x ∧ e = {x, y} := by
  rcases Finset.card_eq_two.mp he with ⟨a, b, hab, rfl⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, by rw [pair_comm]⟩

lemma mem_nbrs_iff {F : Finset (Finset V)} (hG : IsGraph F) {x y : V} :
    y ∈ nbrs F x ↔ y ≠ x ∧ {x, y} ∈ F := by
  simp only [nbrs, mem_biUnion, mem_filter, mem_erase]
  constructor
  · rintro ⟨e, ⟨heF, hxe⟩, hyx, hye⟩
    obtain ⟨z, hzx, rfl⟩ := other_of_mem_edge (hG e heF) hxe
    simp only [mem_insert, mem_singleton] at hye
    rcases hye with rfl | rfl
    · exact False.elim (hyx rfl)
    · exact ⟨hzx, heF⟩
  · rintro ⟨hyx, hxy⟩
    exact ⟨{x, y}, ⟨hxy, by simp⟩, hyx, by simp⟩

lemma deg_eq_card_nbrs {F : Finset (Finset V)} (hG : IsGraph F) (x : V) :
    deg F x = (nbrs F x).card := by
  unfold deg
  refine Finset.card_bij
    (fun e he => Classical.choose (other_of_mem_edge (hG e (mem_filter.mp he).1) (mem_filter.mp he).2))
    ?_ ?_ ?_
  · intro e he
    have heF := (mem_filter.mp he).1
    have hxe := (mem_filter.mp he).2
    have hspec := Classical.choose_spec (other_of_mem_edge (hG e heF) hxe)
    rw [mem_nbrs_iff hG]
    exact ⟨hspec.1, hspec.2 ▸ heF⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := Classical.choose_spec (other_of_mem_edge (hG e₁ (mem_filter.mp he₁).1) (mem_filter.mp he₁).2)
    have h2 := Classical.choose_spec (other_of_mem_edge (hG e₂ (mem_filter.mp he₂).1) (mem_filter.mp he₂).2)
    rw [h1.2, h2.2, heq]
  · intro y hy
    rw [mem_nbrs_iff hG] at hy
    refine ⟨{x, y}, mem_filter.mpr ⟨hy.2, by simp⟩, ?_⟩
    set z := Classical.choose (other_of_mem_edge (hG {x, y} hy.2) (by simp : x ∈ ({x, y} : Finset V)))
    have hspec : z ≠ x ∧ ({x, y} : Finset V) = {x, z} :=
      Classical.choose_spec (other_of_mem_edge (hG {x, y} hy.2) (by simp : x ∈ ({x, y} : Finset V)))
    have hmem : z ∈ ({x, y} : Finset V) := by
      have : z ∈ ({x, z} : Finset V) := by simp
      rwa [← hspec.2] at this
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact False.elim (hspec.1 h1)
    · exact h2

lemma sum_deg_eq_two_mul_card {F : Finset (Finset V)} (hG : IsGraph F) :
    ∑ x ∈ supp F, deg F x = 2 * F.card := by
  classical
  have h1 : ∑ x ∈ supp F, deg F x = ∑ e ∈ F, ∑ x ∈ supp F, if x ∈ e then 1 else 0 := by
    simp_rw [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : ∀ e ∈ F, (∑ x ∈ supp F, if x ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← Finset.card_filter]
    have hsub : (supp F).filter (fun x => x ∈ e) = e := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      intro hxe
      exact mem_supp_iff.mpr ⟨e, he, hxe⟩
    rw [hsub]
    exact hG e he
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_superset {F : Finset (Finset V)} {S : Finset V} (hG : IsGraph F) (hS : supp F ⊆ S) :
    ∑ x ∈ S, deg F x = 2 * F.card := by
  rw [← Finset.sum_subset hS]
  · exact sum_deg_eq_two_mul_card hG
  · intro x _ hx
    exact deg_eq_zero_of_not_mem_supp hx

lemma deg_le_pred_card_of_subset {F : Finset (Finset V)} {S : Finset V}
    (hG : IsGraph F) (hS : supp F ⊆ S) {x : V} (hx : x ∈ S) :
    deg F x + 1 ≤ S.card := by
  rw [deg_eq_card_nbrs hG]
  have hsub : insert x (nbrs F x) ⊆ S := by
    intro y hy
    simp only [mem_insert] at hy
    rcases hy with rfl | hy
    · exact hx
    · rw [mem_nbrs_iff hG] at hy
      exact hS (mem_supp_iff.mpr ⟨{x, y}, hy.2, by simp⟩)
  have hnot : x ∉ nbrs F x := by
    rw [mem_nbrs_iff hG]
    intro h
    exact h.1 rfl
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  exact hcard

lemma card_le_pred_of_forest {F : Finset (Finset V)} {S : Finset V}
    (hG : IsGraph F) (hS : supp F ⊆ S) (hSne : S.Nonempty)
    (hfor : ∀ D : Finset (Finset V), D ⊆ F → D.Nonempty → ∃ x ∈ supp D, deg D x = 1) :
    F.card + 1 ≤ S.card := by
  classical
  induction hcard : F.card generalizing F S with
  | zero =>
    have := hSne.card_pos
    omega
  | succ k ih =>
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxD, hdeg1⟩ := hfor F Subset.rfl hFne
    have hfx : (F.filter (fun e => x ∈ e)).card = 1 := hdeg1
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hfx
    have he_mem : e ∈ F.filter (fun e => x ∈ e) := by rw [he_eq]; simp
    have heF : e ∈ F := (mem_filter.mp he_mem).1
    have hxe : x ∈ e := (mem_filter.mp he_mem).2
    have hxS : x ∈ S := hS (mem_supp_iff.mpr ⟨e, heF, hxe⟩)
    let F' := F.erase e
    let S' := S.erase x
    have hF'G : IsGraph F' := fun f hf => hG f (mem_of_mem_erase hf)
    have hF'card : F'.card = k := by
      rw [Finset.card_erase_of_mem heF, hcard]
      omega
    have hF'S' : supp F' ⊆ S' := by
      intro y hy
      obtain ⟨f, hfF', hyf⟩ := mem_supp_iff.mp hy
      have hfF : f ∈ F := mem_of_mem_erase hfF'
      have hfe : f ≠ e := ne_of_mem_erase hfF'
      have hyS : y ∈ S := hS (mem_supp_iff.mpr ⟨f, hfF, hyf⟩)
      refine mem_erase.mpr ⟨?_, hyS⟩
      intro hyx
      subst hyx
      have hf_in : f ∈ F.filter (fun g => y ∈ g) := mem_filter.mpr ⟨hfF, hyf⟩
      rw [he_eq, mem_singleton] at hf_in
      exact hfe hf_in
    obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (hG e heF) hxe
    have hyS' : y ∈ S' := mem_erase.mpr ⟨hyx, hS (mem_supp_iff.mpr ⟨{x, y}, heF, by simp⟩)⟩
    have hF'for : ∀ D ⊆ F', D.Nonempty → ∃ z ∈ supp D, deg D z = 1 :=
      fun D hD hDne => hfor D (hD.trans (erase_subset _ _)) hDne
    have hih := ih hF'G hF'S' ⟨y, hyS'⟩ hF'for hF'card
    have hScard : S'.card + 1 = S.card := Finset.card_erase_add_one hxS
    omega

end BasicGraph

/-! ### Part 2: Short-Forest Matching Cover -/

section ShortForest

variable {V : Type} [DecidableEq V]

/-- Hypotheses for `short_forest_matching_cover` (excluding `H.card ≤ 4` and `E.Nonempty`). -/
structure ShortForestHyp (E : Finset (Finset V)) : Prop where
  isGraph : IsGraph E
  deg_ge_two : ∀ x ∈ supp E, 2 ≤ deg E x
  forest_J : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
    (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1
  LL_disj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
    Disjoint e (high E) → Disjoint f (high E) → Disjoint e f

def EHH (E : Finset (Finset V)) : Finset (Finset V) :=
  E.filter (fun e => e ⊆ high E)

def EHL (E : Finset (Finset V)) : Finset (Finset V) :=
  E.filter (fun e => (e ∩ high E).card = 1)

def ELL (E : Finset (Finset V)) : Finset (Finset V) :=
  E.filter (fun e => Disjoint e (high E))

def Jset (E : Finset (Finset V)) : Finset (Finset V) :=
  E.filter (fun e => ¬ e ⊆ high E)

def Vshort (E : Finset (Finset V)) : Finset V :=
  (supp E \ high E).filter (fun x => nbrs E x ⊆ high E)

def Fshort (E : Finset (Finset V)) : Finset (Finset V) :=
  (Vshort E).image (nbrs E)

def longEnds (E : Finset (Finset V)) (e : Finset V) : Finset V :=
  (e.biUnion (nbrs E)) ∩ high E

def Flong (E : Finset (Finset V)) : Finset (Finset V) :=
  (ELL E).image (longEnds E)

def Fgraph (E : Finset (Finset V)) : Finset (Finset V) :=
  Fshort E ∪ Flong E

def shortPath (E : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  E.filter (fun e => x ∈ e)

def longPath (E : Finset (Finset V)) (l : Finset V) : Finset (Finset V) :=
  E.filter (fun e => ¬ Disjoint e l)

lemma low_deg {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x : V} (hx : x ∈ supp E) (hxH : x ∉ high E) : deg E x = 2 := by
  have h2 := h.deg_ge_two x hx
  have h3 : ¬ 3 ≤ deg E x := fun hge => hxH (mem_filter.mpr ⟨hx, hge⟩)
  omega

lemma edge_partition {E : Finset (Finset V)} (h : ShortForestHyp E) {e : Finset V} (he : e ∈ E) :
    e ∈ EHH E ∨ e ∈ EHL E ∨ e ∈ ELL E := by
  have hc2 : e.card = 2 := h.isGraph e he
  have hle : (e ∩ high E).card ≤ 2 := (Finset.card_le_card inter_subset_left).trans hc2.le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · right; right
      refine mem_filter.mpr ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ?_)⟩
      omega
    · right; left
      exact mem_filter.mpr ⟨he, h1⟩
  · left
    refine mem_filter.mpr ⟨he, ?_⟩
    have hsub : e ∩ high E = e :=
      Finset.eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := high E)) (by omega)
    rw [← hsub]
    exact inter_subset_right

lemma low_nbrs_meet_H {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x : V} (hx : x ∈ supp E) (hxH : x ∉ high E) :
    (nbrs E x ∩ high E).Nonempty := by
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  have hdegx : (nbrs E x).card = 2 := by rw [← deg_eq_card_nbrs h.isGraph, low_deg h hx hxH]
  obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp hdegx
  have hy : y ∈ nbrs E x := by rw [hyz_eq]; simp
  have hz : z ∈ nbrs E x := by rw [hyz_eq]; simp
  have hyH : y ∉ high E := fun h' => by
    have : y ∈ nbrs E x ∩ high E := mem_inter.mpr ⟨hy, h'⟩
    rw [hno] at this; exact notMem_empty _ this
  have hzH : z ∉ high E := fun h' => by
    have : z ∈ nbrs E x ∩ high E := mem_inter.mpr ⟨hz, h'⟩
    rw [hno] at this; exact notMem_empty _ this
  have hxyE : {x, y} ∈ E := ((mem_nbrs_iff h.isGraph).mp hy).2
  have hxzE : {x, z} ∈ E := ((mem_nbrs_iff h.isGraph).mp hz).2
  have hne : ({x, y} : Finset V) ≠ {x, z} := by
    intro heq
    have hy_in : y ∈ ({x, z} : Finset V) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hy_in
    rcases hy_in with rfl | rfl
    · exact ((mem_nbrs_iff h.isGraph).mp hy).1 rfl
    · exact hyz rfl
  have hdj1 : Disjoint ({x, y} : Finset V) (high E) := by
    rw [Finset.disjoint_left]; intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hdj2 : Disjoint ({x, z} : Finset V) (high E) := by
    rw [Finset.disjoint_left]; intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  exact Finset.disjoint_left.mp (h.LL_disj _ hxyE _ hxzE hne hdj1 hdj2)
    (by simp : x ∈ ({x, y} : Finset V)) (by simp)

lemma mem_EHL_other {E : Finset (Finset V)} (h : ShortForestHyp E) {e : Finset V} (he : e ∈ EHL E) :
    ∃ a x : V, a ∈ high E ∧ x ∉ high E ∧ e = {a, x} := by
  have heE : e ∈ E := (mem_filter.mp he).1
  have hc1 : (e ∩ high E).card = 1 := (mem_filter.mp he).2
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
  have ha_mem : a ∈ e ∩ high E := by rw [ha_eq]; simp
  obtain ⟨hae, haH⟩ := mem_inter.mp ha_mem
  obtain ⟨x, hxa, he_eq⟩ := other_of_mem_edge (h.isGraph e heE) hae
  refine ⟨a, x, haH, ?_, he_eq⟩
  intro hxH
  have hx_mem : x ∈ e ∩ high E := mem_inter.mpr ⟨he_eq.symm ▸ by simp, hxH⟩
  rw [ha_eq, mem_singleton] at hx_mem
  exact hxa hx_mem

lemma Vshort_not_mem_ELL {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x : V} (hx : x ∈ Vshort E) {l : Finset V} (hl : l ∈ ELL E) : x ∉ l := by
  intro hxl
  have hlE : l ∈ E := (mem_filter.mp hl).1
  have hlH : Disjoint l (high E) := (mem_filter.mp hl).2
  obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (h.isGraph l hlE) hxl
  have hy_nbr : y ∈ nbrs E x := (mem_nbrs_iff h.isGraph).mpr ⟨hyx, hlE⟩
  have hyH : y ∈ high E := (mem_filter.mp hx).2 hy_nbr
  exact Finset.disjoint_left.mp hlH (by simp) hyH

lemma ELL_unique_mem {E : Finset (Finset V)} (h : ShortForestHyp E)
    {l₁ l₂ : Finset V} (h1 : l₁ ∈ ELL E) (h2 : l₂ ∈ ELL E) {x : V} (hx1 : x ∈ l₁) (hx2 : x ∈ l₂) :
    l₁ = l₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (h.LL_disj l₁ (mem_filter.mp h1).1 l₂ (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2)
    hx1 hx2

lemma ELL_endpoint_nbrs {E : Finset (Finset V)} (h : ShortForestHyp E)
    {l : Finset V} (hl : l ∈ ELL E) {u v : V} (huv : u ≠ v) (hl_eq : l = {u, v}) :
    ∃ a b : V, a ∈ high E ∧ b ∈ high E ∧ a ≠ b ∧
      nbrs E u = {a, v} ∧ nbrs E v = {b, u} ∧ longEnds E l = {a, b} := by
  have hlE : l ∈ E := (mem_filter.mp hl).1
  have hlH : Disjoint l (high E) := (mem_filter.mp hl).2
  have huH : u ∉ high E := Finset.disjoint_left.mp hlH (by rw [hl_eq]; simp)
  have hvH : v ∉ high E := Finset.disjoint_left.mp hlH (by rw [hl_eq]; simp)
  have hu_supp : u ∈ supp E := mem_supp_iff.mpr ⟨l, hlE, by rw [hl_eq]; simp⟩
  have hv_supp : v ∈ supp E := mem_supp_iff.mpr ⟨l, hlE, by rw [hl_eq]; simp⟩
  have hv_nu : v ∈ nbrs E u := (mem_nbrs_iff h.isGraph).mpr ⟨huv.symm, hl_eq ▸ hlE⟩
  have hu_nv : u ∈ nbrs E v := (mem_nbrs_iff h.isGraph).mpr ⟨huv, by rw [pair_comm]; exact hl_eq ▸ hlE⟩
  have hcu : (nbrs E u).card = 2 := by rw [← deg_eq_card_nbrs h.isGraph, low_deg h hu_supp huH]
  have hcv : (nbrs E v).card = 2 := by rw [← deg_eq_card_nbrs h.isGraph, low_deg h hv_supp hvH]
  obtain ⟨a, hav, hnu_eq⟩ := other_of_mem_edge hcu hv_nu
  obtain ⟨b, hbu, hnv_eq⟩ := other_of_mem_edge hcv hu_nv
  rw [pair_comm] at hnu_eq hnv_eq
  have haH : a ∈ high E := by
    obtain ⟨w, hw⟩ := low_nbrs_meet_H h hu_supp huH
    obtain ⟨hwnu, hwH⟩ := mem_inter.mp hw
    rw [hnu_eq] at hwnu
    simp only [mem_insert, mem_singleton] at hwnu
    rcases hwnu with rfl | rfl
    · exact hwH
    · exact False.elim (hvH hwH)
  have hbH : b ∈ high E := by
    obtain ⟨w, hw⟩ := low_nbrs_meet_H h hv_supp hvH
    obtain ⟨hwnv, hwH⟩ := mem_inter.mp hw
    rw [hnv_eq] at hwnv
    simp only [mem_insert, mem_singleton] at hwnv
    rcases hwnv with rfl | rfl
    · exact hwH
    · exact False.elim (huH hwH)
  have hauE : {a, u} ∈ E := by
    have ha_nu : a ∈ nbrs E u := by rw [hnu_eq]; simp
    rw [pair_comm]
    exact ((mem_nbrs_iff h.isGraph).mp ha_nu).2
  have hbvE : {b, v} ∈ E := by
    have hb_nv : b ∈ nbrs E v := by rw [hnv_eq]; simp
    rw [pair_comm]
    exact ((mem_nbrs_iff h.isGraph).mp hb_nv).2
  have hab : a ≠ b := by
    intro heq; subst heq
    -- 3-cycle {a, u}, {u, v}, {a, v} in J contradicts h.forest_J
    let D : Finset (Finset V) := {{a, u}, {u, v}, {a, v}}
    have hDE : D ⊆ E := by
      intro f hf; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hauE
      · exact hl_eq ▸ hlE
      · exact hbvE
    have hDJ : ∀ f ∈ D, ¬ f ⊆ high E := by
      intro f hf; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact fun hs => huH (hs (by simp))
      · exact fun hs => huH (hs (by simp))
      · exact fun hs => hvH (hs (by simp))
    obtain ⟨w, hwD, hdeg1⟩ := h.forest_J D hDE ⟨{u, v}, by simp [D]⟩ hDJ
    have hne1 : ({a, u} : Finset V) ≠ {u, v} := fun h' =>
      huH (by have : a ∈ ({u, v} : Finset V) := by rw [← h']; simp
              simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exact haH; exact False.elim (hvH haH))
    have hne2 : ({a, u} : Finset V) ≠ {a, v} := fun h' =>
      huv (by have : u ∈ ({a, v} : Finset V) := by rw [← h']; simp
              simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exact False.elim (huH haH); rfl)
    have hne3 : ({u, v} : Finset V) ≠ {a, v} := fun h' =>
      huH (by have : a ∈ ({u, v} : Finset V) := by rw [h']; simp
              simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exact haH; exact False.elim (hvH haH))
    obtain ⟨f, hfD, hwf⟩ := mem_supp_iff.mp hwD
    have hw_cases : w = a ∨ w = u ∨ w = v := by
      simp only [D, mem_insert, mem_singleton] at hfD
      rcases hfD with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hwf
      · rcases hwf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · rcases hwf with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      · rcases hwf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl)]
    have h2le : 2 ≤ deg D w := by
      rcases hw_cases with hwa | hwu | hwv
      · rw [hwa]
        have hsub : ({({a, u} : Finset V), {a, v}} : Finset (Finset V)) ⊆ D.filter (fun g => a ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne2] at this
      · rw [hwu]
        have hsub : ({({a, u} : Finset V), {u, v}} : Finset (Finset V)) ⊆ D.filter (fun g => u ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne1] at this
      · rw [hwv]
        have hsub : ({({u, v} : Finset V), {a, v}} : Finset (Finset V)) ⊆ D.filter (fun g => v ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne3] at this
    omega
  refine ⟨a, b, haH, hbH, hab, hnu_eq, hnv_eq, ?_⟩
  ext w
  simp only [longEnds, hl_eq, mem_inter, mem_biUnion, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨z, rfl | rfl, hwz⟩, hwH⟩
    · rw [hnu_eq] at hwz; simp only [mem_insert, mem_singleton] at hwz
      rcases hwz with rfl | rfl; exact Or.inl rfl; exact False.elim (hvH hwH)
    · rw [hnv_eq] at hwz; simp only [mem_insert, mem_singleton] at hwz
      rcases hwz with rfl | rfl; exact Or.inr rfl; exact False.elim (huH hwH)
  · rintro (rfl | rfl)
    · exact ⟨⟨u, Or.inl rfl, by rw [hnu_eq]; simp⟩, haH⟩
    · exact ⟨⟨v, Or.inr rfl, by rw [hnv_eq]; simp⟩, hbH⟩

lemma shortPath_props {E : Finset (Finset V)} (h : ShortForestHyp E) {x : V} (hx : x ∈ Vshort E) :
    shortPath E x ⊆ E ∧
    (∀ e ∈ shortPath E x, ¬ e ⊆ high E) ∧
    (shortPath E x).Nonempty ∧
    deg (shortPath E x) x = 2 ∧
    (∀ u ∈ supp (shortPath E x), u ≠ x → u ∈ nbrs E x) ∧
    (∀ a ∈ nbrs E x, deg (shortPath E x) a = 1) ∧
    (∀ a ∉ nbrs E x, a ≠ x → deg (shortPath E x) a = 0) := by
  have hxS : x ∈ supp E := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hxH : x ∉ high E := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hsubH : nbrs E x ⊆ high E := (mem_filter.mp hx).2
  have hdegx : deg E x = 2 := low_deg h hxS hxH
  have hsp_eq : (shortPath E x).filter (fun e => x ∈ e) = shortPath E x := by
    ext e; simp [shortPath]
  refine ⟨filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hs
    exact hxH (hs (mem_filter.mp he).2)
  · rw [← Finset.card_pos]
    change 0 < deg E x
    omega
  · unfold deg; rw [hsp_eq]; exact hdegx
  · intro u hu hux
    obtain ⟨e, he, hue⟩ := mem_supp_iff.mp hu
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hxe
    simp only [mem_insert, mem_singleton] at hue
    rcases hue with rfl | rfl
    · exact False.elim (hux rfl)
    · exact (mem_nbrs_iff h.isGraph).mpr ⟨hyx, heE⟩
  · intro a ha
    have hax := (mem_nbrs_iff h.isGraph).mp ha
    have hfl : (shortPath E x).filter (fun e => a ∈ e) = {{x, a}} := by
      ext e
      simp only [shortPath, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨heE, hxe⟩, hae⟩
        obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hxe
        simp only [mem_insert, mem_singleton] at hae
        rcases hae with rfl | rfl
        · exact False.elim (hax.1 rfl)
        · rfl
      · rintro rfl
        exact ⟨⟨hax.2, by simp⟩, by simp⟩
    unfold deg; rw [hfl, card_singleton]
  · intro a ha hax
    apply deg_eq_zero_of_not_mem_supp
    intro hmem
    obtain ⟨e, he, hae⟩ := mem_supp_iff.mp hmem
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hxe
    simp only [mem_insert, mem_singleton] at hae
    rcases hae with rfl | rfl
    · exact hax rfl
    · exact ha ((mem_nbrs_iff h.isGraph).mpr ⟨hyx, heE⟩)

lemma longPath_props {E : Finset (Finset V)} (h : ShortForestHyp E) {l : Finset V} (hl : l ∈ ELL E) :
    longPath E l ⊆ E ∧
    (∀ e ∈ longPath E l, ¬ e ⊆ high E) ∧
    (longPath E l).Nonempty ∧
    (∀ w ∈ l, deg (longPath E l) w = 2) ∧
    (∀ u ∈ supp (longPath E l), u ∉ l → u ∈ longEnds E l) ∧
    (∀ a ∈ longEnds E l, deg (longPath E l) a = 1) ∧
    (∀ a ∉ longEnds E l, a ∉ l → deg (longPath E l) a = 0) := by
  have hlE : l ∈ E := (mem_filter.mp hl).1
  have hlH : Disjoint l (high E) := (mem_filter.mp hl).2
  obtain ⟨u, v, huv, hl_eq⟩ := Finset.card_eq_two.mp (h.isGraph l hlE)
  obtain ⟨a, b, haH, hbH, hab, hnu, hnv, hle⟩ := ELL_endpoint_nbrs h hl huv hl_eq
  have hauE : {a, u} ∈ E := by
    have : a ∈ nbrs E u := by rw [hnu]; simp
    rw [pair_comm]; exact ((mem_nbrs_iff h.isGraph).mp this).2
  have hbvE : {b, v} ∈ E := by
    have : b ∈ nbrs E v := by rw [hnv]; simp
    rw [pair_comm]; exact ((mem_nbrs_iff h.isGraph).mp this).2
  have huH : u ∉ high E := Finset.disjoint_left.mp hlH (by rw [hl_eq]; simp)
  have hvH : v ∉ high E := Finset.disjoint_left.mp hlH (by rw [hl_eq]; simp)
  have hlp_eq : longPath E l = {{u, v}, {a, u}, {b, v}} := by
    ext e
    simp only [longPath, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨heE, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hwe, hwl⟩ := hnd
      rw [hl_eq] at hwl; simp only [mem_insert, mem_singleton] at hwl
      rcases hwl with hwu | hwv
      · rw [hwu] at hwe
        obtain ⟨y, hyu, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hwe
        have hy_nu : y ∈ nbrs E u := (mem_nbrs_iff h.isGraph).mpr ⟨hyu, heE⟩
        rw [hnu] at hy_nu; simp only [mem_insert, mem_singleton] at hy_nu
        rcases hy_nu with rfl | rfl
        · exact Or.inr (Or.inl (pair_comm _ _))
        · exact Or.inl rfl
      · rw [hwv] at hwe
        obtain ⟨y, hyv, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hwe
        have hy_nv : y ∈ nbrs E v := (mem_nbrs_iff h.isGraph).mpr ⟨hyv, heE⟩
        rw [hnv] at hy_nv; simp only [mem_insert, mem_singleton] at hy_nv
        rcases hy_nv with rfl | rfl
        · exact Or.inr (Or.inr (pair_comm _ _))
        · exact Or.inl (pair_comm _ _)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hl_eq ▸ hlE, Finset.not_disjoint_iff.mpr ⟨u, by simp, by rw [hl_eq]; simp⟩⟩
      · exact ⟨hauE, Finset.not_disjoint_iff.mpr ⟨u, by simp, by rw [hl_eq]; simp⟩⟩
      · exact ⟨hbvE, Finset.not_disjoint_iff.mpr ⟨v, by simp, by rw [hl_eq]; simp⟩⟩
  have hne1 : ({u, v} : Finset V) ≠ {a, u} := fun h' => huH (by
    have : a ∈ ({u, v} : Finset V) := by rw [h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact haH; exact False.elim (hvH haH))
  have hne2 : ({u, v} : Finset V) ≠ {b, v} := fun h' => hvH (by
    have : b ∈ ({u, v} : Finset V) := by rw [h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact False.elim (huH hbH); exact hbH)
  refine ⟨filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hs
    rw [hlp_eq] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact huH (hs (by simp))
    · exact huH (hs (by simp))
    · exact hvH (hs (by simp))
  · exact ⟨{u, v}, by rw [hlp_eq]; simp⟩
  · intro w hw
    rw [hl_eq] at hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with hwu | hwv
    · rw [hwu]
      have hfl : (longPath E l).filter (fun e => u ∈ e) = {{u, v}, {a, u}} := by
        ext e; rw [hlp_eq]; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hue⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp only [mem_insert, mem_singleton] at hue
            rcases hue with rfl | rfl
            · exact False.elim (huH hbH)
            · exact False.elim (huv rfl)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inl rfl), by simp⟩
      unfold deg; rw [hfl, Finset.card_pair hne1]
    · rw [hwv]
      have hfl : (longPath E l).filter (fun e => v ∈ e) = {{u, v}, {b, v}} := by
        ext e; rw [hlp_eq]; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hve⟩
          · exact Or.inl rfl
          · simp only [mem_insert, mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact False.elim (hvH haH)
            · exact False.elim (huv rfl)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      unfold deg; rw [hfl, Finset.card_pair hne2]
  · intro w hw hwl
    obtain ⟨e, he, hwe⟩ := mem_supp_iff.mp hw
    rw [hlp_eq] at he; simp only [mem_insert, mem_singleton] at he
    rw [hle]
    rcases he with rfl | rfl | rfl
    · exact False.elim (hwl (hl_eq ▸ hwe))
    · simp only [mem_insert, mem_singleton] at hwe
      rcases hwe with rfl | rfl
      · simp
      · exact False.elim (hwl (by rw [hl_eq]; simp))
    · simp only [mem_insert, mem_singleton] at hwe
      rcases hwe with rfl | rfl
      · simp
      · exact False.elim (hwl (by rw [hl_eq]; simp))
  · intro c hc
    rw [hle] at hc; simp only [mem_insert, mem_singleton] at hc
    rcases hc with hca | hcb
    · rw [hca]
      have hfl : (longPath E l).filter (fun e => a ∈ e) = {{a, u}} := by
        ext e; rw [hlp_eq]; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hae⟩
          · simp only [mem_insert, mem_singleton] at hae
            rcases hae with rfl | rfl <;> [exact False.elim (huH haH); exact False.elim (hvH haH)]
          · rfl
          · simp only [mem_insert, mem_singleton] at hae
            rcases hae with rfl | rfl <;> [exact False.elim (hab rfl); exact False.elim (hvH haH)]
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by simp⟩
      unfold deg; rw [hfl, card_singleton]
    · rw [hcb]
      have hfl : (longPath E l).filter (fun e => b ∈ e) = {{b, v}} := by
        ext e; rw [hlp_eq]; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hbe⟩
          · simp only [mem_insert, mem_singleton] at hbe
            rcases hbe with rfl | rfl <;> [exact False.elim (huH hbH); exact False.elim (hvH hbH)]
          · simp only [mem_insert, mem_singleton] at hbe
            rcases hbe with rfl | rfl <;> [exact False.elim (hab rfl); exact False.elim (huH hbH)]
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp⟩
      unfold deg; rw [hfl, card_singleton]
  · intro c hc hcl
    apply deg_eq_zero_of_not_mem_supp
    intro hmem
    obtain ⟨e, he, hce⟩ := mem_supp_iff.mp hmem
    rw [hlp_eq] at he; simp only [mem_insert, mem_singleton] at he
    rw [hle] at hc
    rcases he with rfl | rfl | rfl
    · exact hcl (hl_eq ▸ hce)
    · simp only [mem_insert, mem_singleton] at hce
      rcases hce with rfl | rfl
      · exact hc (by simp)
      · exact hcl (by rw [hl_eq]; simp)
    · simp only [mem_insert, mem_singleton] at hce
      rcases hce with rfl | rfl
      · exact hc (by simp)
      · exact hcl (by rw [hl_eq]; simp)

lemma shortPath_disj_shortPath {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x₁ x₂ : V} (h1 : x₁ ∈ Vshort E) (h2 : x₂ ∈ Vshort E) (hne : x₁ ≠ x₂) :
    Disjoint (shortPath E x₁) (shortPath E x₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have heE : e ∈ E := (mem_filter.mp he1).1
  have hx1e : x₁ ∈ e := (mem_filter.mp he1).2
  have hx2e : x₂ ∈ e := (mem_filter.mp he2).2
  obtain ⟨y, hyx1, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hx1e
  simp only [mem_insert, mem_singleton] at hx2e
  rcases hx2e with rfl | rfl
  · exact hne rfl
  · have hx2H : x₂ ∈ high E := (mem_filter.mp h1).2 ((mem_nbrs_iff h.isGraph).mpr ⟨hyx1, heE⟩)
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 hx2H

lemma shortPath_disj_longPath {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x : V} (hx : x ∈ Vshort E) {l : Finset V} (hl : l ∈ ELL E) :
    Disjoint (shortPath E x) (longPath E l) := by
  rw [Finset.disjoint_left]
  intro e hex hel
  have heE : e ∈ E := (mem_filter.mp hex).1
  have hxe : x ∈ e := (mem_filter.mp hex).2
  obtain ⟨y, hyx, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hxe
  have hyH : y ∈ high E := (mem_filter.mp hx).2 ((mem_nbrs_iff h.isGraph).mpr ⟨hyx, heE⟩)
  have hnd : ¬ Disjoint ({x, y} : Finset V) l := (mem_filter.mp hel).2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨w, hwe, hwl⟩ := hnd
  simp only [mem_insert, mem_singleton] at hwe
  rcases hwe with rfl | rfl
  · exact Vshort_not_mem_ELL h hx hl hwl
  · exact Finset.disjoint_left.mp (mem_filter.mp hl).2 hwl hyH

lemma longPath_disj_longPath {E : Finset (Finset V)} (h : ShortForestHyp E)
    {l₁ l₂ : Finset V} (h1 : l₁ ∈ ELL E) (h2 : l₂ ∈ ELL E) (hne : l₁ ≠ l₂) :
    Disjoint (longPath E l₁) (longPath E l₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have heE : e ∈ E := (mem_filter.mp he1).1
  have hdj12 : Disjoint l₁ l₂ :=
    h.LL_disj l₁ (mem_filter.mp h1).1 l₂ (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2
  obtain ⟨u₁, hu1e, hu1l⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp he1).2
  obtain ⟨u₂, hu2e, hu2l⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp he2).2
  have hu12 : u₁ ≠ u₂ := fun h' => Finset.disjoint_left.mp hdj12 hu1l (h' ▸ hu2l)
  have he_eq : e = {u₁, u₂} := by
    obtain ⟨y, hy1, rfl⟩ := other_of_mem_edge (h.isGraph e heE) hu1e
    simp only [mem_insert, mem_singleton] at hu2e
    rcases hu2e with rfl | rfl
    · exact False.elim (hu12 rfl)
    · rfl
  have heLL : e ∈ ELL E := by
    refine mem_filter.mpr ⟨heE, ?_⟩
    rw [he_eq, Finset.disjoint_left]
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.disjoint_left.mp (mem_filter.mp h1).2 hu1l
    · exact Finset.disjoint_left.mp (mem_filter.mp h2).2 hu2l
  have h1e : l₁ = e := ELL_unique_mem h h1 heLL hu1l hu1e
  have h2e : l₂ = e := ELL_unique_mem h h2 heLL hu2l hu2e
  exact hne (h1e.trans h2e.symm)

lemma no_two_disj_paths {E : Finset (Finset V)} (h : ShortForestHyp E)
    {p : Finset V} {D₁ D₂ : Finset (Finset V)}
    (h1E : D₁ ⊆ E) (h2E : D₂ ⊆ E) (h1J : ∀ e ∈ D₁, ¬ e ⊆ high E) (h2J : ∀ e ∈ D₂, ¬ e ⊆ high E)
    (h1ne : D₁.Nonempty) (hdisj : Disjoint D₁ D₂)
    (hi1 : ∀ u ∈ supp D₁, u ∉ p → deg D₁ u = 2)
    (hi2 : ∀ u ∈ supp D₂, u ∉ p → deg D₂ u = 2)
    (hp1 : ∀ a ∈ p, deg D₁ a = 1) (hp2 : ∀ a ∈ p, deg D₂ a = 1) : False := by
  let D := D₁ ∪ D₂
  have hDE : D ⊆ E := union_subset h1E h2E
  have hDJ : ∀ e ∈ D, ¬ e ⊆ high E := fun e he => by
    rcases mem_union.mp he with h1 | h2
    · exact h1J e h1
    · exact h2J e h2
  obtain ⟨u, huD, hdeg1⟩ := h.forest_J D hDE (h1ne.mono subset_union_left) hDJ
  have hdeg_add : deg D u = deg D₁ u + deg D₂ u := by
    unfold deg D
    rw [Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  have h2le : 2 ≤ deg D u := by
    rw [hdeg_add]
    by_cases hup : u ∈ p
    · have := hp1 u hup; have := hp2 u hup; omega
    · obtain ⟨e, heD, hue⟩ := mem_supp_iff.mp huD
      rcases mem_union.mp heD with h1 | h2
      · have := hi1 u (mem_supp_iff.mpr ⟨e, h1, hue⟩) hup; omega
      · have := hi2 u (mem_supp_iff.mpr ⟨e, h2, hue⟩) hup; omega
  omega

lemma Vshort_nbrs_inj {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x₁ x₂ : V} (h1 : x₁ ∈ Vshort E) (h2 : x₂ ∈ Vshort E) (heq : nbrs E x₁ = nbrs E x₂) :
    x₁ = x₂ := by
  by_contra hne
  have p1 := shortPath_props h h1
  have p2 := shortPath_props h h2
  refine no_two_disj_paths h p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 (shortPath_disj_shortPath h h1 h2 hne)
    ?_ ?_ p1.2.2.2.2.2.1 (fun a ha => p2.2.2.2.2.2.1 a (heq ▸ ha))
  · intro u hu hup
    by_cases hux : u = x₁
    · exact hux ▸ p1.2.2.2.1
    · exact False.elim (hup (p1.2.2.2.2.1 u hu hux))
  · intro u hu hup
    by_cases hux : u = x₂
    · exact hux ▸ p2.2.2.2.1
    · exact False.elim (hup (heq.symm ▸ p2.2.2.2.2.1 u hu hux))

lemma ELL_longEnds_inj {E : Finset (Finset V)} (h : ShortForestHyp E)
    {l₁ l₂ : Finset V} (h1 : l₁ ∈ ELL E) (h2 : l₂ ∈ ELL E) (heq : longEnds E l₁ = longEnds E l₂) :
    l₁ = l₂ := by
  by_contra hne
  have p1 := longPath_props h h1
  have p2 := longPath_props h h2
  refine no_two_disj_paths h p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 (longPath_disj_longPath h h1 h2 hne)
    ?_ ?_ p1.2.2.2.2.2.1 (fun a ha => p2.2.2.2.2.2.1 a (heq ▸ ha))
  · intro u hu hup
    by_cases hul : u ∈ l₁
    · exact p1.2.2.2.1 u hul
    · exact False.elim (hup (p1.2.2.2.2.1 u hu hul))
  · intro u hu hup
    by_cases hul : u ∈ l₂
    · exact p2.2.2.2.1 u hul
    · exact False.elim (hup (heq.symm ▸ p2.2.2.2.2.1 u hu hul))

lemma Fshort_disj_Flong {E : Finset (Finset V)} (h : ShortForestHyp E) :
    Disjoint (Fshort E) (Flong E) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp1
  obtain ⟨l, hl, heq⟩ := mem_image.mp hp2
  have p1 := shortPath_props h hx
  have p2 := longPath_props h hl
  refine no_two_disj_paths h p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 (shortPath_disj_longPath h hx hl)
    ?_ ?_ p1.2.2.2.2.2.1 (fun a ha => p2.2.2.2.2.2.1 a (heq.symm ▸ ha))
  · intro u hu hup
    by_cases hux : u = x
    · exact hux ▸ p1.2.2.2.1
    · exact False.elim (hup (p1.2.2.2.2.1 u hu hux))
  · intro u hu hup
    by_cases hul : u ∈ l
    · exact p2.2.2.2.1 u hul
    · exact False.elim (hup (heq ▸ p2.2.2.2.2.1 u hu hul))

lemma Fgraph_isGraph {E : Finset (Finset V)} (h : ShortForestHyp E) :
    IsGraph (Fgraph E) := by
  intro p hp
  rcases mem_union.mp hp with hp1 | hp2
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp1
    rw [← deg_eq_card_nbrs h.isGraph]
    exact low_deg h (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_sdiff.mp (mem_filter.mp hx).1).2
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hp2
    obtain ⟨u, v, huv, hl_eq⟩ := Finset.card_eq_two.mp (h.isGraph l (mem_filter.mp hl).1)
    obtain ⟨a, b, _, _, hab, _, _, hle⟩ := ELL_endpoint_nbrs h hl huv hl_eq
    rw [hle, Finset.card_pair hab]

lemma Fgraph_supp_subset {E : Finset (Finset V)} (_h : ShortForestHyp E) :
    supp (Fgraph E) ⊆ high E := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_supp_iff.mp ha
  rcases mem_union.mp hp with hp1 | hp2
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp1
    exact (mem_filter.mp hx).2 hap
  · obtain ⟨l, _, rfl⟩ := mem_image.mp hp2
    exact (mem_inter.mp hap).2

/-- The unique path in `J` corresponding to an edge `p ∈ Fgraph E`. -/
noncomputable def fPath (E : Finset (Finset V)) (p : Finset V) : Finset (Finset V) := by
  classical
  exact if h1 : p ∈ Fshort E then
    shortPath E (Classical.choose (mem_image.mp h1))
  else if h2 : p ∈ Flong E then
    longPath E (Classical.choose (mem_image.mp h2))
  else ∅

lemma fPath_of_short {E : Finset (Finset V)} (h : ShortForestHyp E)
    {x : V} (hx : x ∈ Vshort E) : fPath E (nbrs E x) = shortPath E x := by
  classical
  have hmem : nbrs E x ∈ Fshort E := mem_image.mpr ⟨x, hx, rfl⟩
  dsimp only [fPath]
  split_ifs
  have hspec := Classical.choose_spec (mem_image.mp hmem)
  rw [Vshort_nbrs_inj h hspec.1 hx hspec.2]

lemma fPath_of_long {E : Finset (Finset V)} (h : ShortForestHyp E)
    {l : Finset V} (hl : l ∈ ELL E) : fPath E (longEnds E l) = longPath E l := by
  classical
  have hmem : longEnds E l ∈ Flong E := mem_image.mpr ⟨l, hl, rfl⟩
  have hnot : longEnds E l ∉ Fshort E := Finset.disjoint_right.mp (Fshort_disj_Flong h) hmem
  dsimp only [fPath]
  split_ifs
  have hspec := Classical.choose_spec (mem_image.mp hmem)
  rw [ELL_longEnds_inj h hspec.1 hl hspec.2]

lemma fPath_props {E : Finset (Finset V)} (h : ShortForestHyp E) {p : Finset V} (hp : p ∈ Fgraph E) :
    fPath E p ⊆ E ∧
    (∀ e ∈ fPath E p, ¬ e ⊆ high E) ∧
    (fPath E p).Nonempty ∧
    (∀ u ∈ supp (fPath E p), u ∉ high E → deg (fPath E p) u = 2) ∧
    (∀ a ∈ high E, deg (fPath E p) a = if a ∈ p then 1 else 0) := by
  rcases mem_union.mp hp with hp1 | hp2
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp1
    rw [fPath_of_short h hx]
    have pr := shortPath_props h hx
    have hxH : x ∉ high E := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hsubH : nbrs E x ⊆ high E := (mem_filter.mp hx).2
    refine ⟨pr.1, pr.2.1, pr.2.2.1, ?_, ?_⟩
    · intro u hu huH
      by_cases hux : u = x
      · exact hux ▸ pr.2.2.2.1
      · exact False.elim (huH (hsubH (pr.2.2.2.2.1 u hu hux)))
    · intro a haH
      split_ifs with ha
      · exact pr.2.2.2.2.2.1 a ha
      · exact pr.2.2.2.2.2.2 a ha (fun h' => hxH (h' ▸ haH))
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hp2
    rw [fPath_of_long h hl]
    have pr := longPath_props h hl
    have hlH : Disjoint l (high E) := (mem_filter.mp hl).2
    refine ⟨pr.1, pr.2.1, pr.2.2.1, ?_, ?_⟩
    · intro u hu huH
      by_cases hul : u ∈ l
      · exact pr.2.2.2.1 u hul
      · exact False.elim (huH (mem_inter.mp (pr.2.2.2.2.1 u hu hul)).2)
    · intro a haH
      split_ifs with ha
      · exact pr.2.2.2.2.2.1 a ha
      · exact pr.2.2.2.2.2.2 a ha (fun hal => Finset.disjoint_left.mp hlH hal haH)

lemma fPath_pairwise_disj {E : Finset (Finset V)} (h : ShortForestHyp E)
    {p₁ p₂ : Finset V} (h1 : p₁ ∈ Fgraph E) (h2 : p₂ ∈ Fgraph E) (hne : p₁ ≠ p₂) :
    Disjoint (fPath E p₁) (fPath E p₂) := by
  rcases mem_union.mp h1 with h1s | h1l <;> rcases mem_union.mp h2 with h2s | h2l
  · obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp h1s
    obtain ⟨x₂, hx2, rfl⟩ := mem_image.mp h2s
    rw [fPath_of_short h hx1, fPath_of_short h hx2]
    exact shortPath_disj_shortPath h hx1 hx2 (fun h' => hne (by rw [h']))
  · obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp h1s
    obtain ⟨l₂, hl2, rfl⟩ := mem_image.mp h2l
    rw [fPath_of_short h hx1, fPath_of_long h hl2]
    exact shortPath_disj_longPath h hx1 hl2
  · obtain ⟨l₁, hl1, rfl⟩ := mem_image.mp h1l
    obtain ⟨x₂, hx2, rfl⟩ := mem_image.mp h2s
    rw [fPath_of_long h hl1, fPath_of_short h hx2]
    exact (shortPath_disj_longPath h hx2 hl1).symm
  · obtain ⟨l₁, hl1, rfl⟩ := mem_image.mp h1l
    obtain ⟨l₂, hl2, rfl⟩ := mem_image.mp h2l
    rw [fPath_of_long h hl1, fPath_of_long h hl2]
    exact longPath_disj_longPath h hl1 hl2 (fun h' => hne (by rw [h']))

lemma Fgraph_forest {E : Finset (Finset V)} (h : ShortForestHyp E) :
    ∀ D : Finset (Finset V), D ⊆ Fgraph E → D.Nonempty → ∃ a ∈ supp D, deg D a = 1 := by
  classical
  intro D hDF hDne
  let DJ : Finset (Finset V) := D.biUnion (fPath E)
  have hDJE : DJ ⊆ E := by
    intro e he
    obtain ⟨p, hpD, hep⟩ := mem_biUnion.mp he
    exact (fPath_props h (hDF hpD)).1 hep
  have hDJJ : ∀ e ∈ DJ, ¬ e ⊆ high E := by
    intro e he
    obtain ⟨p, hpD, hep⟩ := mem_biUnion.mp he
    exact (fPath_props h (hDF hpD)).2.1 e hep
  have hDJne : DJ.Nonempty := by
    obtain ⟨p, hpD⟩ := hDne
    obtain ⟨e, hep⟩ := (fPath_props h (hDF hpD)).2.2.1
    exact ⟨e, mem_biUnion.mpr ⟨p, hpD, hep⟩⟩
  obtain ⟨u, huDJ, hdeg1⟩ := h.forest_J DJ hDJE hDJne hDJJ
  have hdeg_sum : ∀ w : V, deg DJ w = ∑ p ∈ D, deg (fPath E p) w := by
    intro w
    unfold deg DJ
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    intro p₁ hp1 p₂ hp2 hne
    exact (fPath_pairwise_disj h (hDF hp1) (hDF hp2) hne).mono (filter_subset _ _) (filter_subset _ _)
  have huH : u ∈ high E := by
    by_contra huH
    obtain ⟨e, heDJ, hue⟩ := mem_supp_iff.mp huDJ
    obtain ⟨p, hpD, hep⟩ := mem_biUnion.mp heDJ
    have h2 := (fPath_props h (hDF hpD)).2.2.2.1 u (mem_supp_iff.mpr ⟨e, hep, hue⟩) huH
    have hle : deg (fPath E p) u ≤ deg DJ u := deg_mono (subset_biUnion_of_mem (fPath E) hpD) u
    omega
  have hdegD : deg D u = deg DJ u := by
    rw [hdeg_sum u]
    have hcongr : ∀ p ∈ D, deg (fPath E p) u = if u ∈ p then 1 else 0 :=
      fun p hp => (fPath_props h (hDF hp)).2.2.2.2 u huH
    rw [Finset.sum_congr rfl hcongr, ← Finset.card_filter]
    rfl
  refine ⟨u, deg_pos_iff_mem_supp.mp (by omega), by omega⟩

lemma EHL_mem_unique_fPath {E : Finset (Finset V)} (h : ShortForestHyp E)
    {e : Finset V} (he : e ∈ EHL E) :
    ∃ p ∈ Fgraph E, e ∈ fPath E p := by
  obtain ⟨a, x, haH, hxH, rfl⟩ := mem_EHL_other h he
  have heE : {a, x} ∈ E := (mem_filter.mp he).1
  have hxS : x ∈ supp E := mem_supp_iff.mpr ⟨{a, x}, heE, by simp⟩
  by_cases hsub : nbrs E x ⊆ high E
  · have hxV : x ∈ Vshort E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxH⟩, hsub⟩
    refine ⟨nbrs E x, mem_union_left _ (mem_image.mpr ⟨x, hxV, rfl⟩), ?_⟩
    rw [fPath_of_short h hxV]
    exact mem_filter.mpr ⟨heE, by simp⟩
  · obtain ⟨y, hynx, hyH⟩ : ∃ y ∈ nbrs E x, y ∉ high E := by
      by_contra hall; push Not at hall; exact hsub hall
    have hxyE : {x, y} ∈ E := ((mem_nbrs_iff h.isGraph).mp hynx).2
    have hxyLL : {x, y} ∈ ELL E := by
      refine mem_filter.mpr ⟨hxyE, ?_⟩
      rw [Finset.disjoint_left]; intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    refine ⟨longEnds E {x, y}, mem_union_right _ (mem_image.mpr ⟨{x, y}, hxyLL, rfl⟩), ?_⟩
    rw [fPath_of_long h hxyLL]
    exact mem_filter.mpr ⟨heE, Finset.not_disjoint_iff.mpr ⟨x, by simp, by simp⟩⟩

lemma deg_EHL_eq_deg_Fgraph {E : Finset (Finset V)} (h : ShortForestHyp E)
    {a : V} (haH : a ∈ high E) : deg (EHL E) a = deg (Fgraph E) a := by
  classical
  have h1 : (Fgraph E).biUnion (fun p => (fPath E p).filter (fun e => a ∈ e)) =
      (EHL E).filter (fun e => a ∈ e) := by
    ext e
    simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨p, hp, hep, hae⟩
      have heE : e ∈ E := (fPath_props h hp).1 hep
      have henotH : ¬ e ⊆ high E := (fPath_props h hp).2.1 e hep
      rcases edge_partition h heE with hHH | hHL | hLL
      · exact False.elim (henotH (mem_filter.mp hHH).2)
      · exact ⟨hHL, hae⟩
      · exact False.elim (Finset.disjoint_left.mp (mem_filter.mp hLL).2 hae haH)
    · rintro ⟨heHL, hae⟩
      obtain ⟨p, hp, hep⟩ := EHL_mem_unique_fPath h heHL
      exact ⟨p, hp, hep, hae⟩
  unfold deg
  rw [← h1, Finset.card_biUnion]
  · have hcongr : ∀ p ∈ Fgraph E,
        ((fPath E p).filter (fun e => a ∈ e)).card = if a ∈ p then 1 else 0 :=
      fun p hp => (fPath_props h hp).2.2.2.2 a haH
    rw [Finset.sum_congr rfl hcongr, ← Finset.card_filter]
  · intro p₁ hp1 p₂ hp2 hne
    exact (fPath_pairwise_disj h hp1 hp2 hne).mono (filter_subset _ _) (filter_subset _ _)

lemma deg_split_high {E : Finset (Finset V)} (h : ShortForestHyp E)
    {a : V} (haH : a ∈ high E) : deg E a = deg (EHH E) a + deg (Fgraph E) a := by
  rw [← deg_EHL_eq_deg_Fgraph h haH]
  unfold deg
  have hun : E.filter (fun e => a ∈ e) =
      (EHH E).filter (fun e => a ∈ e) ∪ (EHL E).filter (fun e => a ∈ e) := by
    ext e
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨heE, hae⟩
      rcases edge_partition h heE with hHH | hHL | hLL
      · exact Or.inl ⟨hHH, hae⟩
      · exact Or.inr ⟨hHL, hae⟩
      · exact False.elim (Finset.disjoint_left.mp (mem_filter.mp hLL).2 hae haH)
    · rintro (⟨hHH, hae⟩ | ⟨hHL, hae⟩)
      · exact ⟨(mem_filter.mp hHH).1, hae⟩
      · exact ⟨(mem_filter.mp hHL).1, hae⟩
  have hdj : Disjoint ((EHH E).filter (fun e => a ∈ e)) ((EHL E).filter (fun e => a ∈ e)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hsub : e ⊆ high E := (mem_filter.mp (mem_filter.mp h1).1).2
    have hc1 : (e ∩ high E).card = 1 := (mem_filter.mp (mem_filter.mp h2).1).2
    have heq : e ∩ high E = e := Finset.inter_eq_left.mpr hsub
    have hc2 : e.card = 2 := h.isGraph e (mem_filter.mp (mem_filter.mp h1).1).1
    rw [heq] at hc1; omega
  rw [hun, Finset.card_union_of_disjoint hdj]

lemma high_card_ge_three {E : Finset (Finset V)} (h : ShortForestHyp E) (hEne : E.Nonempty) :
    3 ≤ (high E).card := by
  by_contra hlt
  have hle2 : (high E).card ≤ 2 := by omega
  have hEHH_le : (EHH E).card ≤ 1 := by
    have hsub : EHH E ⊆ (high E).powersetCard 2 := by
      intro e he
      exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, h.isGraph e (mem_filter.mp he).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard] at hc
    have : Nat.choose (high E).card 2 ≤ 1 := by
      rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
      · rcases Nat.eq_zero_or_pos (high E).card with h0 | h1
        · rw [h0]; decide
        · have : (high E).card = 1 := by omega
          rw [this]; decide
      · rw [h2]; decide
    omega
  have hHne : (high E).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨u, huE, hdeg1⟩ := h.forest_J E Subset.rfl hEne (fun e he hs => by
      rw [hemp] at hs
      have := Finset.card_le_card hs
      rw [h.isGraph e he, card_empty] at this; omega)
    have := h.deg_ge_two u huE
    omega
  have hF_le : (Fgraph E).card + 1 ≤ (high E).card :=
    card_le_pred_of_forest (Fgraph_isGraph h) (Fgraph_supp_subset h) hHne (Fgraph_forest h)
  obtain ⟨a, haH⟩ := hHne
  have hdeg3 : 3 ≤ deg E a := (mem_filter.mp haH).2
  have hsp := deg_split_high h haH
  have hEHH_deg : deg (EHH E) a ≤ (EHH E).card := Finset.card_le_card (filter_subset _ _)
  have hF_deg : deg (Fgraph E) a ≤ (Fgraph E).card := Finset.card_le_card (filter_subset _ _)
  omega

/-- Unified matching builder from an injective endpoint picker on `Fshort E` and a disjoint matching `M_H ⊆ EHH E`. -/
lemma build_matching_props {E : Finset (Finset V)} (h : ShortForestHyp E)
    (pick : Finset V → V)
    (hpick_mem : ∀ p ∈ Fshort E, pick p ∈ p)
    (hpick_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pick p₁ = pick p₂ → p₁ = p₂)
    (MH : Finset (Finset V))
    (hMH_sub : MH ⊆ EHH E)
    (hMH_match : ∀ e ∈ MH, ∀ f ∈ MH, e ≠ f → Disjoint e f)
    (hMH_free : ∀ p ∈ Fshort E, pick p ∉ supp MH) :
    let Mshort := (Vshort E).image (fun x => ({pick (nbrs E x), x} : Finset V))
    let M := ELL E ∪ Mshort ∪ MH
    M ⊆ E ∧
    M.card = (Fgraph E).card + MH.card ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) := by
  intro Mshort M
  have hMshort_sub : Mshort ⊆ E := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    have hp : nbrs E x ∈ Fshort E := mem_image.mpr ⟨x, hx, rfl⟩
    have hpx : pick (nbrs E x) ∈ nbrs E x := hpick_mem _ hp
    rw [pair_comm]
    exact ((mem_nbrs_iff h.isGraph).mp hpx).2
  have hM_sub : M ⊆ E :=
    union_subset (union_subset (filter_subset _ _) hMshort_sub) (hMH_sub.trans (filter_subset _ _))
  have hpick_H : ∀ x ∈ Vshort E, pick (nbrs E x) ∈ high E := fun x hx =>
    (mem_filter.mp hx).2 (hpick_mem _ (mem_image.mpr ⟨x, hx, rfl⟩))
  have hdj_LL_short : ∀ l ∈ ELL E, ∀ s ∈ Mshort, Disjoint l s := by
    intro l hl s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    rw [Finset.disjoint_right]
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact fun hmem => Finset.disjoint_left.mp (mem_filter.mp hl).2 hmem (hpick_H x hx)
    · exact Vshort_not_mem_ELL h hx hl
  have hdj_LL_MH : ∀ l ∈ ELL E, ∀ m ∈ MH, Disjoint l m := by
    intro l hl m hm
    exact (mem_filter.mp hl).2.mono_right (mem_filter.mp (hMH_sub hm)).2
  have hdj_short_MH : ∀ s ∈ Mshort, ∀ m ∈ MH, Disjoint s m := by
    intro s hs m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    rw [Finset.disjoint_left]
    intro w hw hwm
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hMH_free (nbrs E x) (mem_image.mpr ⟨x, hx, rfl⟩) (mem_supp_iff.mpr ⟨m, hm, hwm⟩)
    · exact (mem_sdiff.mp (mem_filter.mp hx).1).2 ((mem_filter.mp (hMH_sub hm)).2 hwm)
  have hshort_inj : ∀ x₁ ∈ Vshort E, ∀ x₂ ∈ Vshort E,
      ({pick (nbrs E x₁), x₁} : Finset V) = {pick (nbrs E x₂), x₂} → x₁ = x₂ := by
    intro x₁ h1 x₂ h2 heq
    have hx1_in : x₁ ∈ ({pick (nbrs E x₂), x₂} : Finset V) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hx1_in
    rcases hx1_in with h' | h'
    · exact False.elim ((mem_sdiff.mp (mem_filter.mp h1).1).2 (h' ▸ hpick_H x₂ h2))
    · exact h'
  have hMshort_match : ∀ s₁ ∈ Mshort, ∀ s₂ ∈ Mshort, s₁ ≠ s₂ → Disjoint s₁ s₂ := by
    intro s₁ hs1 s₂ hs2 hne
    obtain ⟨x₁, h1, rfl⟩ := mem_image.mp hs1
    obtain ⟨x₂, h2, rfl⟩ := mem_image.mp hs2
    have hx12 : x₁ ≠ x₂ := fun heq => hne (by rw [heq])
    have hp12 : nbrs E x₁ ≠ nbrs E x₂ := fun heq => hx12 (Vshort_nbrs_inj h h1 h2 heq)
    have hpk12 : pick (nbrs E x₁) ≠ pick (nbrs E x₂) := fun heq =>
      hp12 (hpick_inj _ (mem_image.mpr ⟨x₁, h1, rfl⟩) _ (mem_image.mpr ⟨x₂, h2, rfl⟩) heq)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_insert, mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h' | h'
    · exact hpk12 h'
    · exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (h' ▸ hpick_H x₁ h1)
    · exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (h' ▸ hpick_H x₂ h2)
    · exact hx12 h'
  have hM_match : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
    intro e he f hf hef
    rcases mem_union.mp he with he1 | he3 <;> rcases mem_union.mp hf with hf1 | hf3
    · rcases mem_union.mp he1 with heL | heS <;> rcases mem_union.mp hf1 with hfL | hfS
      · exact h.LL_disj e (mem_filter.mp heL).1 f (mem_filter.mp hfL).1 hef (mem_filter.mp heL).2 (mem_filter.mp hfL).2
      · exact hdj_LL_short e heL f hfS
      · exact (hdj_LL_short f hfL e heS).symm
      · exact hMshort_match e heS f hfS hef
    · rcases mem_union.mp he1 with heL | heS
      · exact hdj_LL_MH e heL f hf3
      · exact hdj_short_MH e heS f hf3
    · rcases mem_union.mp hf1 with hfL | hfS
      · exact (hdj_LL_MH f hfL e he3).symm
      · exact (hdj_short_MH f hfS e he3).symm
    · exact hMH_match e he3 f hf3 hef
  have hdj_sets1 : Disjoint (ELL E) Mshort := by
    rw [Finset.disjoint_left]; intro e heL heS
    have hc := h.isGraph e (mem_filter.mp heL).1
    have hdj := hdj_LL_short e heL e heS
    rw [disjoint_self] at hdj
    rw [hdj] at hc; simp at hc
  have hdj_sets2 : Disjoint (ELL E ∪ Mshort) MH := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have hc := h.isGraph e (hM_sub (mem_union_right _ he2))
    have hdj : Disjoint e e := by
      rcases mem_union.mp he1 with heL | heS
      · exact hdj_LL_MH e heL e he2
      · exact hdj_short_MH e heS e he2
    rw [disjoint_self] at hdj
    rw [hdj] at hc; simp at hc
  have hMshort_card : Mshort.card = (Fshort E).card := by
    have h1 : Mshort.card = (Vshort E).card := Finset.card_image_of_injOn (fun x₁ h1 x₂ h2 heq => hshort_inj x₁ h1 x₂ h2 heq)
    have h2 : (Fshort E).card = (Vshort E).card := Finset.card_image_of_injOn (fun x₁ h1 x₂ h2 heq => Vshort_nbrs_inj h h1 h2 heq)
    omega
  have hELL_card : (ELL E).card = (Flong E).card :=
    (Finset.card_image_of_injOn (fun l₁ h1 l₂ h2 heq => ELL_longEnds_inj h h1 h2 heq)).symm
  have hM_card : M.card = (Fgraph E).card + MH.card := by
    change ((ELL E ∪ Mshort) ∪ MH).card = (Fshort E ∪ Flong E).card + MH.card
    rw [Finset.card_union_of_disjoint hdj_sets2, Finset.card_union_of_disjoint hdj_sets1,
        Finset.card_union_of_disjoint (Fshort_disj_Flong h), hMshort_card, hELL_card]
    omega
  exact ⟨hM_sub, hM_card, hM_match⟩

lemma build_cover_full {E : Finset (Finset V)} (h : ShortForestHyp E)
    (pick : Finset V → V)
    (hpick_mem : ∀ p ∈ Fshort E, pick p ∈ p)
    (hpick_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pick p₁ = pick p₂ → p₁ = p₂)
    (MH : Finset (Finset V))
    (hMH_sub : MH ⊆ EHH E)
    (hMH_match : ∀ e ∈ MH, ∀ f ∈ MH, e ≠ f → Disjoint e f)
    (hMH_free : ∀ p ∈ Fshort E, pick p ∉ supp MH)
    (hcard : (high E).card ≤ (Fgraph E).card + MH.card)
    (hne : 0 < (Fgraph E).card + MH.card) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  let Mshort := (Vshort E).image (fun x => ({pick (nbrs E x), x} : Finset V))
  let M := ELL E ∪ Mshort ∪ MH
  have hp := build_matching_props h pick hpick_mem hpick_inj MH hMH_sub hMH_match hMH_free
  have hMc : M.card = (Fgraph E).card + MH.card := hp.2.1
  refine ⟨M, high E, Finset.card_pos.mp (by omega), hp.1, filter_subset _ _, by omega, hp.2.2, ?_⟩
  intro e he
  obtain ⟨heE, heM⟩ := mem_sdiff.mp he
  rcases edge_partition h heE with hHH | hHL | hLL
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (h.isGraph e heE)
    exact ⟨u, mem_inter.mpr ⟨by simp, (mem_filter.mp hHH).2 (by simp)⟩⟩
  · obtain ⟨a, x, haH, _, rfl⟩ := mem_EHL_other h hHL
    exact ⟨a, mem_inter.mpr ⟨by simp, haH⟩⟩
  · exact False.elim (heM (mem_union_left _ (mem_union_left _ hLL)))

lemma build_cover_erase {E : Finset (Finset V)} (h : ShortForestHyp E)
    (pick : Finset V → V)
    (hpick_mem : ∀ p ∈ Fshort E, pick p ∈ p)
    (hpick_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pick p₁ = pick p₂ → p₁ = p₂)
    (MH : Finset (Finset V))
    (hMH_sub : MH ⊆ EHH E)
    (hMH_match : ∀ e ∈ MH, ∀ f ∈ MH, e ≠ f → Disjoint e f)
    (hMH_free : ∀ p ∈ Fshort E, pick p ∉ supp MH)
    (u : V) (huH : u ∈ high E)
    (hu_ok : ∀ p ∈ Fgraph E, u ∈ p → p ∈ Fshort E ∧ pick p = u)
    (hcard : (high E).card - 1 ≤ (Fgraph E).card + MH.card)
    (hne : 0 < (Fgraph E).card + MH.card) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  let Mshort := (Vshort E).image (fun x => ({pick (nbrs E x), x} : Finset V))
  let M := ELL E ∪ Mshort ∪ MH
  have hp := build_matching_props h pick hpick_mem hpick_inj MH hMH_sub hMH_match hMH_free
  have hMc : M.card = (Fgraph E).card + MH.card := hp.2.1
  have hCcard : ((high E).erase u).card = (high E).card - 1 := Finset.card_erase_of_mem huH
  refine ⟨M, (high E).erase u, Finset.card_pos.mp (by omega), hp.1,
    (erase_subset _ _).trans (filter_subset _ _), by omega, hp.2.2, ?_⟩
  intro e he
  obtain ⟨heE, heM⟩ := mem_sdiff.mp he
  rcases edge_partition h heE with hHH | hHL | hLL
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (h.isGraph e heE)
    have haH : a ∈ high E := (mem_filter.mp hHH).2 (by simp)
    have hbH : b ∈ high E := (mem_filter.mp hHH).2 (by simp)
    by_cases hau : a = u
    · exact ⟨b, mem_inter.mpr ⟨by simp, mem_erase.mpr ⟨fun h' => hab (hau.trans h'.symm), hbH⟩⟩⟩
    · exact ⟨a, mem_inter.mpr ⟨by simp, mem_erase.mpr ⟨hau, haH⟩⟩⟩
  · obtain ⟨a, x, haH, hxH, rfl⟩ := mem_EHL_other h hHL
    by_cases hau : a = u
    · subst hau
      exfalso
      obtain ⟨p, hpF, hep⟩ := EHL_mem_unique_fPath h hHL
      have ha_in_p : a ∈ p := by
        have hpos : 0 < deg (fPath E p) a := deg_pos_iff_mem_supp.mpr (mem_supp_iff.mpr ⟨{a, x}, hep, by simp⟩)
        have hval := (fPath_props h hpF).2.2.2.2 a haH
        split_ifs at hval with hmem
        · exact hmem
        · omega
      obtain ⟨hpS, hpick_eq⟩ := hu_ok p hpF ha_in_p
      obtain ⟨y, hyV, rfl⟩ := mem_image.mp hpS
      rw [fPath_of_short h hyV] at hep
      have hy_in : y ∈ ({a, x} : Finset V) := (mem_filter.mp hep).2
      simp only [mem_insert, mem_singleton] at hy_in
      have hyx : y = x := hy_in.resolve_left (fun h' => (mem_sdiff.mp (mem_filter.mp hyV).1).2 (h' ▸ haH))
      subst hyx
      have hinM : ({a, y} : Finset V) ∈ Mshort :=
        mem_image.mpr ⟨y, hyV, by rw [hpick_eq]⟩
      exact heM (mem_union_left _ (mem_union_right _ hinM))
    · exact ⟨a, mem_inter.mpr ⟨by simp, mem_erase.mpr ⟨hau, haH⟩⟩⟩
  · exact False.elim (heM (mem_union_left _ (mem_union_left _ hLL)))

end ShortForest

end TuzaFourDegenerateAux
