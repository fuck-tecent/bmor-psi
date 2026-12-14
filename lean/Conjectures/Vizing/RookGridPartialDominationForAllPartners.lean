import Mathlib

open scoped Classical BigOperators
open Finset

noncomputable section

namespace RookGridMax

variable {Y : Type} [Fintype Y]

def near (H : SimpleGraph Y) (z y : Y) : Prop :=
  z = y ∨ H.Adj z y

def reached (H : SimpleGraph Y) (D : Finset Y) : Finset Y :=
  univ.filter fun y => ∃ z ∈ D, near H z y

theorem mem_reached {H : SimpleGraph Y} {D : Finset Y} {y : Y} :
    y ∈ reached H D ↔ ∃ z ∈ D, near H z y := by
  simp [reached]

theorem outside {H : SimpleGraph Y} {D : Finset Y} {z y : Y}
    (hy : y ∉ reached H D) (hz : near H z y) : z ∉ D :=
  fun h => hy (mem_reached.mpr ⟨z, h, hz⟩)

def limit (H : SimpleGraph Y) (r b : Y → ℕ) (D : Finset Y) : Prop :=
  ∀ z : Y, z ∉ D → ∀ S : Finset Y,
    (∀ y ∈ S, y ∉ reached H D ∧ near H z y) →
    r z + (∑ y ∈ S, b y) ≤ 2

theorem chooseBase (H : SimpleGraph Y) (r b : Y → ℕ) :
    ∃ D : Finset Y,
      3 * D.card ≤ (∑ z ∈ D, r z) + (∑ y ∈ reached H D, b y) ∧
      limit H r b D := by
  let good (D : Finset Y) :=
    3 * D.card ≤ (∑ z ∈ D, r z) + (∑ y ∈ reached H D, b y)
  let A : Finset (Finset Y) := univ.filter good
  have hn : A.Nonempty := by
    have hg0 : good ∅ := by simp [good]
    exact ⟨∅, mem_filter.mpr ⟨mem_univ _, hg0⟩⟩
  obtain ⟨D, hd, hm⟩ := Finset.exists_max_image A (fun s => s.card) hn
  have hg : 3 * D.card ≤ (∑ z ∈ D, r z) + (∑ y ∈ reached H D, b y) :=
    (mem_filter.mp hd).2
  apply Exists.intro D
  apply And.intro hg
  intro z hz S hs
  have dis : Disjoint (reached H D) S := by
    apply Finset.disjoint_left.mpr
    intro y hy hys
    exact (hs y hys).1 hy
  have sub : reached H D ∪ S ⊆ reached H (insert z D) := by
    intro y hy
    apply mem_reached.mpr
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, hwy⟩ := mem_reached.mp hy
      exact ⟨w, mem_insert.mpr (Or.inr hw), hwy⟩
    · exact ⟨z, mem_insert_self _ _, (hs y hy).2⟩
  have inc : (∑ y ∈ reached H D, b y) + (∑ y ∈ S, b y) ≤
      ∑ y ∈ reached H (insert z D), b y := by
    rw [← Finset.sum_union dis]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  by_contra bad
  have hn' : good (insert z D) := by
    unfold good
    rw [Finset.sum_insert hz, Finset.card_insert_of_notMem hz]
    omega
  have hmax : (insert z D).card ≤ D.card :=
    hm _ (mem_filter.mpr ⟨mem_univ _, hn'⟩)
  rw [Finset.card_insert_of_notMem hz] at hmax
  omega

theorem limit.one {H : SimpleGraph Y} {r b : Y → ℕ} {D : Finset Y}
    (hl : limit H r b D) {z y : Y}
    (hy : y ∉ reached H D) (hz : near H z y) : r z + b y ≤ 2 := by
  have hu := hl z (outside hy hz) {y} (by
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨hy, hz⟩)
  simpa only [Finset.sum_singleton] using hu

def extra (H : SimpleGraph Y) (D : Finset Y) (b : Y → ℕ) : Finset Y :=
  univ.filter fun y => y ∉ reached H D ∧ 0 < b y

theorem mem_extra {H : SimpleGraph Y} {D : Finset Y} {b : Y → ℕ} {y : Y} :
    y ∈ extra H D b ↔ y ∉ reached H D ∧ 0 < b y := by
  simp [extra]

theorem limit.unique {H : SimpleGraph Y} {r b : Y → ℕ} {D : Finset Y}
    (hl : limit H r b D) {z x y : Y} (hr : 0 < r z)
    (hx : x ∈ extra H D b) (hy : y ∈ extra H D b)
    (hzx : near H z x) (hzy : near H z y) : x = y := by
  obtain ⟨hx', hbx⟩ := mem_extra.mp hx
  obtain ⟨hy', hby⟩ := mem_extra.mp hy
  by_contra hne
  have hu := hl z (outside hx' hzx) {x, y} (by
    intro w hw
    rcases mem_insert.mp hw with h | h
    · rw [h]
      exact ⟨hx', hzx⟩
    · rw [mem_singleton.mp h]
      exact ⟨hy', hzy⟩)
  have hnot : x ∉ ({y} : Finset Y) := fun hm => hne (mem_singleton.mp hm)
  rw [Finset.sum_insert hnot, Finset.sum_singleton] at hu
  omega

theorem budget (H : SimpleGraph Y) (D : Finset Y) (r b : Y → ℕ)
    (hd : 3 * D.card ≤ (∑ z ∈ D, r z) + (∑ y ∈ reached H D, b y)) :
    3 * D.card + (∑ z ∈ univ \ D, r z) + (extra H D b).card ≤
      ∑ y, (r y + b y) := by
  have dis : Disjoint (reached H D) (extra H D b) := by
    apply Finset.disjoint_left.mpr
    intro y hy he
    exact (mem_extra.mp he).1 hy
  have inc : (∑ y ∈ reached H D, b y) + (∑ y ∈ extra H D b, b y) ≤ ∑ y, b y := by
    rw [← Finset.sum_union dis]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have he : (extra H D b).card ≤ ∑ y ∈ extra H D b, b y := by
    calc
      _ = ∑ _y ∈ extra H D b, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun y hy => (mem_extra.mp hy).2
  have hr : (∑ z ∈ univ \ D, r z) + (∑ z ∈ D, r z) = ∑ z, r z :=
    Finset.sum_sdiff (subset_univ D)
  rw [Finset.sum_add_distrib]
  omega

def around (H : SimpleGraph Y) (R : Y → Finset (Fin 4)) (y : Y) : Finset (Fin 4) :=
  univ.filter fun i => ∃ z, near H z y ∧ i ∈ R z

theorem mem_around {H : SimpleGraph Y} {R : Y → Finset (Fin 4)} {y : Y} {i : Fin 4} :
    i ∈ around H R y ↔ ∃ z, near H z y ∧ i ∈ R z := by
  simp [around]

omit [Fintype Y] in
theorem count_rows (s : Finset Y) (R : Y → Finset (Fin 4)) :
    (∑ i : Fin 4, (s.filter fun y => i ∈ R y).card) = ∑ y ∈ s, (R y).card := by
  calc
    _ = ∑ i : Fin 4, ∑ y ∈ s, if i ∈ R y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ y ∈ s, ∑ i : Fin 4, if i ∈ R y then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have h : (univ.filter fun i => i ∈ R y) = R y := by
        ext i
        simp
      rw [← Finset.sum_filter, h]
      simp

omit [Fintype Y] in
theorem distinct_cost (H : SimpleGraph Y) (C P : Finset Y)
    (hc : ∀ y ∈ C, ∃ z ∈ P, near H z y)
    (hu : ∀ z ∈ P, ∀ x ∈ C, ∀ y ∈ C, near H z x → near H z y → x = y) :
    C.card ≤ P.card := by
  let f (y : Y) : Y := if hy : y ∈ C then Classical.choose (hc y hy) else y
  have hf (y : Y) (hy : y ∈ C) : f y ∈ P ∧ near H (f y) y := by
    dsimp only [f]
    rw [dite_eq_left hy]
    exact Classical.choose_spec (hc y hy)
  apply Finset.card_le_card_of_injOn f
  · intro y hy
    exact (hf y hy).1
  · intro x hx y hy heq
    have hfy : near H (f x) y := by
      rw [heq]
      exact (hf y hy).2
    exact hu (f x) (hf x hx).1 x hx y hy (hf x hx).2 hfy

theorem projections (H : SimpleGraph Y) (h : ℕ)
    (hh : ∀ S : Finset Y, (∀ y, ∃ z ∈ S, near H z y) → h ≤ S.card)
    (D : Finset Y) (R : Y → Finset (Fin 4)) (b : Y → ℕ)
    (hl : limit H (fun z => (R z).card) b D)
    (hf : ∀ y, y ∉ reached H D → b y = 0 → ∀ i : Fin 4, i ∈ around H R y)
    (he : ∀ y ∈ extra H D b, 2 ≤ (around H R y).card) :
    3 * h ≤ 3 * D.card + (∑ z ∈ univ \ D, (R z).card) + (extra H D b).card := by
  let E := extra H D b
  let P (i : Fin 4) := (univ \ D).filter fun z => i ∈ R z
  let C (i : Fin 4) := E.filter fun y => i ∈ around H R y
  have cover (i : Fin 4) (y : Y) (hy : y ∉ reached H D) (hi : i ∈ around H R y) :
      ∃ z ∈ P i, near H z y := by
    obtain ⟨z, hz, hzi⟩ := mem_around.mp hi
    exact ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, outside hy hz⟩, hzi⟩, hz⟩
  have bound (i : Fin 4) : (C i).card ≤ (P i).card := by
    apply distinct_cost H
    · intro y hy
      obtain ⟨hyE, hiy⟩ := mem_filter.mp hy
      exact cover i y (mem_extra.mp hyE).1 hiy
    · intro z hz x hx y hy hzx hzy
      have hr : 0 < (R z).card := Finset.card_pos.mpr ⟨i, (mem_filter.mp hz).2⟩
      exact limit.unique hl hr (mem_filter.mp hx).1 (mem_filter.mp hy).1 hzx hzy
  have per (i : Fin 4) : h + (C i).card ≤ D.card + (P i).card + E.card := by
    have dom : ∀ y, ∃ z ∈ (D ∪ P i) ∪ (E \ C i), near H z y := by
      intro y
      by_cases hy : y ∈ reached H D
      · obtain ⟨z, hz, hzy⟩ := mem_reached.mp hy
        exact ⟨z, mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hz))), hzy⟩
      by_cases hi : i ∈ around H R y
      · obtain ⟨z, hz, hzy⟩ := cover i y hy hi
        exact ⟨z, mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hz))), hzy⟩
      have hb : 0 < b y := Nat.pos_of_ne_zero fun h0 => hi (hf y hy h0 i)
      have hE : y ∈ E := mem_extra.mpr ⟨hy, hb⟩
      have hn : y ∉ C i := fun hc => hi (mem_filter.mp hc).2
      exact ⟨y, mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hE, hn⟩)), Or.inl rfl⟩
    have lhs := hh _ dom
    have hu := Finset.card_union_le (D ∪ P i) (E \ C i)
    have hv := Finset.card_union_le D (P i)
    have sub : C i ⊆ E := fun _ hy => (mem_filter.mp hy).1
    have hs := Finset.card_sdiff_add_card_eq_card sub
    omega
  have hsum : (∑ i : Fin 4, (h + (C i).card)) ≤
      ∑ i : Fin 4, (D.card + (P i).card + E.card) :=
    Finset.sum_le_sum fun i _ => per i
  have four (a : ℕ) : (∑ _i : Fin 4, a) = 4 * a := by
    simp [Finset.sum_const]
  simp only [Finset.sum_add_distrib, four] at hsum
  have ht : (∑ i : Fin 4, (P i).card) = ∑ z ∈ univ \ D, (R z).card :=
    count_rows (univ \ D) R
  have hc : (∑ i : Fin 4, (C i).card) ≤ ∑ i : Fin 4, (P i).card :=
    Finset.sum_le_sum fun i _ => bound i
  have hlower : 2 * E.card ≤ ∑ i : Fin 4, (C i).card := by
    calc
      _ = ∑ _y ∈ E, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ E, (around H R y).card := Finset.sum_le_sum he
      _ = _ := (count_rows E (around H R)).symm
  change 3 * h ≤ 3 * D.card + (∑ z ∈ univ \ D, (R z).card) + E.card
  omega

variable {V : Type}

def cells (e : Fin 4 × Fin 4 → V) (S : Finset V) : Finset (Fin 4 × Fin 4) :=
  univ.filter fun p => e p ∈ S

def rows (e : Fin 4 × Fin 4 → V) (S : Finset V) : Finset (Fin 4) :=
  (cells e S).image Prod.fst

def covers (G : SimpleGraph V) (S : Finset V) (w : V) : Prop :=
  ∃ u ∈ S, u = w ∨ G.Adj u w

theorem row_of_cell {e : Fin 4 × Fin 4 → V} {S : Finset V} {p : Fin 4 × Fin 4}
    (hp : e p ∈ S) : p.1 ∈ rows e S :=
  mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

theorem cells_sub (e : Fin 4 × Fin 4 → V) (S : Finset V) :
    (cells e S).image e ⊆ S := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  exact (mem_filter.mp hp).2

theorem cells_le {e : Fin 4 × Fin 4 → V} (hin : Function.Injective e) (S : Finset V) :
    (cells e S).card ≤ S.card := by
  have h := Finset.card_le_card (cells_sub e S)
  rw [Finset.card_image_of_injective _ hin] at h
  exact h

theorem rows_le {e : Fin 4 × Fin 4 → V} (hin : Function.Injective e) (S : Finset V) :
    (rows e S).card ≤ S.card :=
  le_trans (show (rows e S).card ≤ (cells e S).card from Finset.card_image_le)
    (cells_le hin S)

theorem all_four (G : SimpleGraph V) (e : Fin 4 × Fin 4 → V)
    (hin : Function.Injective e)
    (hg : ∀ p q, (e p = e q ∨ G.Adj (e p) (e q)) ↔
      (p.1 = q.1 ∨ p.2 = q.2))
    (S : Finset V) (Q : Finset (Fin 4))
    (hr : rows e S ⊆ Q)
    (ht : ∀ p, ¬ covers G S (e p) → p.1 ∈ Q)
    (hs : S.card ≤ 2) (hb : S.card - (rows e S).card = 0) :
    ∀ i : Fin 4, i ∈ Q := by
  have hc := cells_le hin S
  have hrow : (rows e S).card ≤ (cells e S).card := Finset.card_image_le
  have heq : (cells e S).image e = S := by
    apply Finset.eq_of_subset_of_card_le (cells_sub e S)
    rw [Finset.card_image_of_injective _ hin]
    omega
  have misscol : ∃ j : Fin 4, j ∉ (cells e S).image Prod.snd := by
    by_contra hn
    have hsub : (univ : Finset (Fin 4)) ⊆ (cells e S).image Prod.snd := by
      intro j _
      by_contra hj
      exact hn ⟨j, hj⟩
    have hmin := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hmin
    have hmax : ((cells e S).image Prod.snd).card ≤ (cells e S).card :=
      Finset.card_image_le
    omega
  obtain ⟨j, hj⟩ := misscol
  intro i
  by_contra hi
  have hmiss : ¬ covers G S (e (i, j)) := by
    rintro ⟨w, hw, hadj⟩
    rw [← heq] at hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    rcases (hg p (i, j)).mp hadj with h | h
    · exact hi (hr (mem_image.mpr ⟨p, hp, h⟩))
    · exact hj (mem_image.mpr ⟨p, hp, h⟩)
  exact hi (ht (i, j) hmiss)

theorem two_rows (G : SimpleGraph V) (U : Finset V) (e : Fin 4 × Fin 4 → V)
    (hu : ∀ p, e p ∈ U)
    (hg : ∀ p q, (e p = e q ∨ G.Adj (e p) (e q)) ↔
      (p.1 = q.1 ∨ p.2 = q.2))
    (miss : ∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ p, ¬ covers G S (e p))
    (S : Finset V) (Q : Finset (Fin 4))
    (hsub : S ⊆ U) (hr : rows e S ⊆ Q)
    (ht : ∀ p, ¬ covers G S (e p) → p.1 ∈ Q)
    (hs : S.card ≤ 2) (hb : S.card - (rows e S).card ≤ 1) :
    2 ≤ Q.card := by
  have hpick : ∃ p : Fin 4 × Fin 4, p.1 ∈ Q ∧ (insert (e p) S).card ≤ 2 := by
    by_cases hrow : 0 < (rows e S).card
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hrow
      change i ∈ (cells e S).image Prod.fst at hi
      obtain ⟨p, hp, _⟩ := mem_image.mp hi
      have hmem : e p ∈ S := (mem_filter.mp hp).2
      apply Exists.intro p
      apply And.intro (hr (row_of_cell hmem))
      rw [Finset.insert_eq_of_mem hmem]
      exact hs
    · obtain ⟨p, hp⟩ := miss S hsub hs
      apply Exists.intro p
      apply And.intro (ht p hp)
      by_cases hmem : e p ∈ S
      · rw [Finset.insert_eq_of_mem hmem]
        exact hs
      · rw [Finset.card_insert_of_notMem hmem]
        omega
  obtain ⟨p, hp, hi⟩ := hpick
  have hU : insert (e p) S ⊆ U := by
    intro w hw
    rcases mem_insert.mp hw with h | h
    · rw [h]
      exact hu p
    · exact hsub h
  obtain ⟨q, hq⟩ := miss _ hU hi
  have hq' : ¬ covers G S (e q) := by
    rintro ⟨w, hw, hadj⟩
    exact hq ⟨w, mem_insert.mpr (Or.inr hw), hadj⟩
  have hne : p.1 ≠ q.1 := by
    intro h
    exact hq ⟨e p, mem_insert_self _ _, (hg p q).mpr (Or.inl h)⟩
  have hpair : ({p.1, q.1} : Finset (Fin 4)) ⊆ Q := by
    intro i hi'
    rcases mem_insert.mp hi' with h | h
    · rw [h]
      exact hp
    · rw [mem_singleton.mp h]
      exact ht q hq'
  have hcard := Finset.card_le_card hpair
  have hnot : p.1 ∉ ({q.1} : Finset (Fin 4)) := fun h => hne (mem_singleton.mp h)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton] at hcard
  exact hcard

theorem boundForPartner (G : SimpleGraph V) (U : Finset V) (e : Fin 4 × Fin 4 → V)
    (hin : Function.Injective e) (hu : univ.image e ⊆ U)
    (hg : ∀ p q, (e p = e q ∨ G.Adj (e p) (e q)) ↔
      (p.1 = q.1 ∨ p.2 = q.2))
    (hm : ∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ univ.image e, ¬ covers G S w)
    (H : SimpleGraph Y) (h : ℕ)
    (hh : ∀ S : Finset Y, (∀ y, ∃ z ∈ S, near H z y) → h ≤ S.card)
    (X : Y → Finset V) (hx : ∀ y, X y ⊆ U)
    (hp : ∀ y, ∀ w ∈ univ.image e, covers G (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) :
    3 * h ≤ ∑ y, (X y).card := by
  have hw (p : Fin 4 × Fin 4) : e p ∈ univ.image e := mem_image.mpr ⟨p, mem_univ _, rfl⟩
  have hU (p : Fin 4 × Fin 4) : e p ∈ U := hu (hw p)
  have miss (S : Finset V) (hs : S ⊆ U) (hc : S.card ≤ 2) :
      ∃ p, ¬ covers G S (e p) := by
    obtain ⟨w, hw', hmiss⟩ := hm S hs hc
    obtain ⟨p, _, rfl⟩ := mem_image.mp hw'
    exact ⟨p, hmiss⟩
  let R (y : Y) := rows e (X y)
  let r (y : Y) := (R y).card
  let b (y : Y) := (X y).card - r y
  have cost (y : Y) : r y + b y = (X y).card := by
    have hle : r y ≤ (X y).card := rows_le hin (X y)
    change r y + ((X y).card - r y) = (X y).card
    omega
  have localRows (y : Y) : R y ⊆ around H R y := by
    intro i hi
    exact mem_around.mpr ⟨y, Or.inl rfl, hi⟩
  have transferred (y : Y) (p : Fin 4 × Fin 4) (hn : ¬ covers G (X y) (e p)) :
      p.1 ∈ around H R y := by
    obtain ⟨z, hyz, hz⟩ := (hp y (e p) (hw p)).resolve_left hn
    exact mem_around.mpr ⟨z, Or.inr hyz.symm, row_of_cell hz⟩
  obtain ⟨D, hd, hl⟩ := chooseBase H r b
  have small (y : Y) (hy : y ∉ reached H D) : (X y).card ≤ 2 := by
    rw [← cost y]
    exact limit.one hl hy (show near H y y from Or.inl rfl)
  have hf (y : Y) (hy : y ∉ reached H D) (h0 : b y = 0) :
      ∀ i : Fin 4, i ∈ around H R y :=
    all_four G e hin hg (X y) (around H R y) (localRows y) (transferred y) (small y hy) h0
  have he (y : Y) (hey : y ∈ extra H D b) : 2 ≤ (around H R y).card := by
    have hy := (mem_extra.mp hey).1
    have hs := small y hy
    obtain ⟨p, hmiss⟩ := miss (X y) (hx y) hs
    obtain ⟨z, hzy, hi⟩ := mem_around.mp (transferred y p hmiss)
    have hr : 0 < r z := Finset.card_pos.mpr ⟨p.1, hi⟩
    have hlz : r z + b y ≤ 2 := limit.one hl hy hzy
    have hb : b y ≤ 1 := by omega
    exact two_rows G U e hU hg miss (X y) (around H R y) (hx y)
      (localRows y) (transferred y) hs hb
  calc
    3 * h ≤ 3 * D.card + (∑ z ∈ univ \ D, r z) + (extra H D b).card :=
      projections H h hh D R b hl hf he
    _ ≤ ∑ y, (r y + b y) := budget H D r b hd
    _ = ∑ y, (X y).card := Finset.sum_congr rfl fun y _ => cost y

end RookGridMax

end

theorem Conjectures.Vizing.RookGridPartialDominationForAllPartners : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Finset V)
      (e : Fin 4 × Fin 4 → V),
    let W := Finset.univ.image e
    let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
    let minD := fun {A : Type} (K : SimpleGraph A) (m : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧
        ∀ z : A, ∃ t ∈ S, t = z ∨ K.Adj t z} m
    Function.Injective e → W ⊆ U →
    (∀ p q, ((e p = e q ∨ G.Adj (e p) (e q)) ↔
      (p.1 = q.1 ∨ p.2 = q.2))) →
    (∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ W, ¬ cov S w) →
    ∀ (Y : Type) [Fintype Y] (H : SimpleGraph Y) (h : ℕ), minD H h →
    ∀ X : Y → Finset V, (∀ y, X y ⊆ U) →
      (∀ y, ∀ w ∈ W, cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) →
      3 * h ≤ ∑ y, (X y).card) := by
  classical
  intro V instV G U e
  dsimp only
  intro hin hu hg hm Y instY H h hmin X hx hp
  have lower (S : Finset Y) (hs : ∀ y, ∃ z ∈ S, RookGridMax.near H z y) : h ≤ S.card := by
    apply hmin.2
    exact ⟨S, rfl, hs⟩
  exact RookGridMax.boundForPartner G U e hin hu hg hm H h lower X hx hp
