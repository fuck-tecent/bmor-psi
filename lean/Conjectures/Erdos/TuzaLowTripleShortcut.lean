import Mathlib

namespace Shortcut5

open Finset

variable {V : Type} [DecidableEq V]

private def deg (A : Finset (Finset V)) (v : V) : ℕ := (A.filter fun e => v ∈ e).card

private def supp (A : Finset (Finset V)) := A.biUnion (fun e => e)

private def high (A : Finset (Finset V)) := (supp A).filter fun v => 3 ≤ deg A v

private def forest (A : Finset (Finset V)) (H : Finset V) : Prop :=
  ∀ D : Finset (Finset V), D ⊆ A → D.Nonempty →
    (∀ e ∈ D, ¬ e ⊆ H) → ∃ v, deg D v = 1

private lemma memsupp {A : Finset (Finset V)} {v : V} : v ∈ supp A ↔ 0 < deg A v := by
  simp [supp, deg, card_pos, Finset.Nonempty]

private lemma memhigh {A : Finset (Finset V)} {v : V} : v ∈ high A ↔ 3 ≤ deg A v := by
  rw [high, mem_filter, memsupp]
  omega

private lemma degUnion {A B : Finset (Finset V)} (hd : Disjoint A B) (v : V) :
    deg (A ∪ B) v = deg A v + deg B v := by
  unfold deg
  rw [filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

private lemma degIns {A : Finset (Finset V)} {x y : V} (hxy : x ≠ y)
    (h : ({x,y} : Finset V) ∉ A) (v : V) :
    deg (insert {x,y} A) v = deg A v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  unfold deg
  rw [filter_insert]
  have hn : ({x,y} : Finset V) ∉ A.filter fun e => v ∈ e := fun hv => h (mem_filter.mp hv).1
  by_cases hv : v = x
  · subst v
    simp [hxy, card_insert_of_notMem hn]
  · by_cases hv' : v = y
    · subst v
      simp [hv, card_insert_of_notMem hn]
    · simp [hv, hv']

private lemma otherEnd {e : Finset V} {a : V} (he : e.card = 2) (ha : a ∈ e) :
    ∃ b : V, a ≠ b ∧ e = {a,b} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy, rfl⟩
  · exact ⟨x, hxy.symm, pair_comm _ _⟩

private def path (x a b y : V) : Finset (Finset V) := {{x,a}, {a,b}, {b,y}}

private lemma pathSize {x a b y : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hay : a ≠ y) (hby : b ≠ y) :
    (path x a b y).card = 3 ∧
    ∀ v : V, deg (path x a b y) v = (if v = x then 1 else 0) +
      (if v = y then 1 else 0) + (if v = a then 2 else 0) + (if v = b then 2 else 0) := by
  have h1 : ({x,a} : Finset V) ≠ {a,b} := by
    intro he
    have : x ∈ ({a,b} : Finset V) := he ▸ mem_insert_self _ _
    simp [hxa, hxb] at this
  have h2 : ({x,a} : Finset V) ≠ {b,y} := by
    intro he
    have ha : a ∈ ({x,a} : Finset V) := by simp
    rw [he] at ha
    simp [hab, hay] at ha
  have h3 : ({a,b} : Finset V) ≠ {b,y} := by
    intro he
    have ha : a ∈ ({a,b} : Finset V) := by simp
    rw [he] at ha
    simp [hab, hay] at ha
  have n1 : ({x,a} : Finset V) ∉ ({{a,b}, {b,y}} : Finset (Finset V)) := by simp [h1, h2]
  have n2 : ({a,b} : Finset V) ∉ ({{b,y}} : Finset (Finset V)) := by simp [h3]
  constructor
  · unfold path
    rw [card_insert_of_notMem n1, card_pair h3]
  · intro v
    unfold path
    rw [degIns hxa n1, degIns hab n2]
    have hs := degIns hby (A := ∅) (by simp) v
    simp only [insert_empty_eq] at hs
    rw [hs, show deg (∅ : Finset (Finset V)) v = 0 by simp [deg]]
    split_ifs <;> omega

private lemma noClosure {E : Finset (Finset V)} {x a b y : V}
    (P : Finset (Finset V)) (hsub : P ⊆ E) (hP : P.Nonempty)
    (hd : ∀ v : V, deg P v = (if v = x then 1 else 0) +
      (if v = y then 1 else 0) + (if v = a then 2 else 0) + (if v = b then 2 else 0))
    (hf : forest E (high E)) (hsmall : ∀ e ∈ P, ¬ e ⊆ high E)
    (hx : x ∉ high E) (hn : ({x,y} : Finset V) ∉ P) :
    x ≠ y ∧ ({x,y} : Finset V) ∉ E := by
  have hxy : x ≠ y := by
    intro he
    obtain ⟨v, hv⟩ := hf P hsub hP hsmall
    rw [hd, he] at hv
    split_ifs at hv <;> omega
  refine ⟨hxy, fun hE => ?_⟩
  have hlow : ∀ e ∈ insert ({x,y} : Finset V) P, ¬ e ⊆ high E := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact fun h => hx (h (mem_insert_self _ _))
    · exact hsmall e he
  obtain ⟨v, hv⟩ := hf _ (insert_subset hE hsub) (insert_nonempty _ _) hlow
  rw [degIns hxy hn, hd] at hv
  split_ifs at hv <;> omega

private lemma newForest {E P : Finset (Finset V)} {x a b y : V}
    (hsub : P ⊆ E) (hP : P.Nonempty) (hxy : x ≠ y)
    (hd : ∀ v : V, deg P v = (if v = x then 1 else 0) +
      (if v = y then 1 else 0) + (if v = a then 2 else 0) + (if v = b then 2 else 0))
    (hf : forest E (high E)) (hsmall : ∀ e ∈ P, ¬ e ⊆ high E) :
    forest (insert {x,y} (E \ P)) (high E) := by
  intro D hD hn hlow
  by_cases he : ({x,y} : Finset V) ∈ D
  · let U := D.erase {x,y}
    have hu : U ⊆ E \ P := by
      intro e he'
      obtain ⟨hne, hmem⟩ := mem_erase.mp he'
      exact (mem_insert.mp (hD hmem)).resolve_left hne
    have hdis : Disjoint U P := disjoint_sdiff.symm.mono_left hu
    have hsmall' : ∀ e ∈ U ∪ P, ¬ e ⊆ high E := by
      intro e he'
      rcases mem_union.mp he' with hu' | hp'
      · exact hlow _ (mem_erase.mp hu').2
      · exact hsmall _ hp'
    obtain ⟨v, hv⟩ := hf (U ∪ P) (union_subset (hu.trans sdiff_subset) hsub)
      (hP.mono subset_union_right) hsmall'
    have heq : insert ({x,y} : Finset V) U = D := insert_erase he
    have hne : ({x,y} : Finset V) ∉ U := notMem_erase _ _
    refine ⟨v, ?_⟩
    rw [← heq, degIns hxy hne]
    rw [degUnion hdis, hd] at hv
    split_ifs at * <;> omega
  · refine hf D ?_ hn hlow
    intro e h
    rcases mem_insert.mp (hD h) with rfl | h'
    · exact (he h).elim
    · exact (mem_sdiff.mp h').1

private lemma newDegrees {E P : Finset (Finset V)} {x a b y : V}
    (hsub : P ⊆ E) (hxy : x ≠ y) (hne : ({x,y} : Finset V) ∉ E)
    (hd : ∀ v : V, deg P v = (if v = x then 1 else 0) +
      (if v = y then 1 else 0) + (if v = a then 2 else 0) + (if v = b then 2 else 0))
    (ha : deg E a = 2) (hb : deg E b = 2) (he : ∀ v ∈ supp E, 2 ≤ deg E v) :
    let F := insert ({x,y} : Finset V) (E \ P)
    (∀ v ∈ supp F, 2 ≤ deg F v) ∧ high F = high E ∧ a ∉ supp F ∧ b ∉ supp F := by
  intro F
  have hn : ({x,y} : Finset V) ∉ E \ P := fun h => hne (mem_sdiff.mp h).1
  have hdif (v : V) : deg E v = deg F v + (if v = a then 2 else 0) +
      (if v = b then 2 else 0) := by
    have hu := degUnion (disjoint_sdiff (s := P) (t := E)).symm v
    rw [sdiff_union_of_subset hsub, hd] at hu
    unfold F
    rw [degIns hxy hn]
    omega
  have hda : deg F a = 0 := by
    have := hdif a
    simp only [ite_true] at this
    omega
  have hdb : deg F b = 0 := by
    have := hdif b
    simp only [ite_true] at this
    omega
  have heq (v : V) (hva : v ≠ a) (hvb : v ≠ b) : deg E v = deg F v := by
    simpa [hva, hvb] using hdif v
  refine ⟨?_, ?_, by simp [memsupp, hda], by simp [memsupp, hdb]⟩
  · intro v hv
    rw [memsupp] at hv
    have hva : v ≠ a := by rintro rfl; omega
    have hvb : v ≠ b := by rintro rfl; omega
    rw [← heq v hva hvb] at hv ⊢
    exact he _ (memsupp.mpr hv)
  · ext v
    rw [memhigh, memhigh]
    by_cases hva : v = a
    · subst v
      omega
    by_cases hvb : v = b
    · subst v
      omega
    rw [heq v hva hvb]

private def core (F : Finset (Finset V)) : Prop :=
  F.Nonempty ∧ (∀ e ∈ F, e.card = 2) ∧ (∀ x ∈ supp F, 2 ≤ deg F x) ∧
  (∀ D : Finset (Finset V), D ⊆ F → D.Nonempty →
    (∀ e ∈ D, ¬ e ⊆ high F) → ∃ x ∈ supp D, deg D x = 1)

private lemma shorten {E : Finset (Finset V)} {x a b y : V}
    (hmin : ∀ v ∈ supp E, 2 ≤ deg E v) (hsize : ∀ e ∈ E, e.card = 2)
    (hf : forest E (high E)) (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b)
    (hay : a ≠ y) (hby : b ≠ y)
    (he : ({x,a} : Finset V) ∈ E) (hfe : ({a,b} : Finset V) ∈ E) (hge : ({b,y} : Finset V) ∈ E)
    (dx : deg E x = 2) (da : deg E a = 2) (db : deg E b = 2) :
      ({x, a, b, y} : Finset V).card = 4 ∧
      ({x, a} : Finset V) ∈ E ∧ ({a, b} : Finset V) ∈ E ∧ ({b, y} : Finset V) ∈ E ∧
      (∀ v ∈ ({x, a, b} : Finset V), deg E v = 2) ∧ ({x, y} : Finset V) ∉ E ∧
      (let F := insert ({x, y} : Finset V) (E \ path x a b y)
       core F ∧ high F = high E ∧ F.card + 2 = E.card ∧ a ∉ supp F ∧ b ∉ supp F) := by
  have hxa := hax.symm
  have nx : x ∉ high E := by simp [memhigh, dx]
  have na : a ∉ high E := by simp [memhigh, da]
  have nb : b ∉ high E := by simp [memhigh, db]
  let P := path x a b y
  have hsub : P ⊆ E := by
    intro e he'
    simp only [P, path, mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact he
    · exact hfe
    · exact hge
  have hsmall : ∀ e ∈ P, ¬ e ⊆ high E := by
    intro e he'
    simp only [P, path, mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact fun h => nx (h (mem_insert_self _ _))
    · exact fun h => na (h (mem_insert_self _ _))
    · exact fun h => nb (h (mem_insert_self _ _))
  have hneP : ({x,y} : Finset V) ∉ P := by
    intro h
    have n1 : a ∉ ({x,y} : Finset V) := by simp [hax, hay]
    have n2 : b ∉ ({x,y} : Finset V) := by simp [hxb.symm, hby]
    simp only [P, path, mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact n1 (by rw [h]; simp)
    · exact n1 (by rw [h]; simp)
    · exact n2 (by rw [h]; simp)
  have hp : P.Nonempty := insert_nonempty _ _
  obtain ⟨hcard, hd⟩ := pathSize hxa hxb hab hay hby
  obtain ⟨hxy, hne⟩ := noClosure P hsub hp hd hf hsmall nx hneP
  have hn : ({x,y} : Finset V) ∉ E \ P := fun h => hne (mem_sdiff.mp h).1
  obtain ⟨hminF, hhigh, haF, hbF⟩ := newDegrees hsub hxy hne hd da db hmin
  refine ⟨?_, he, hfe, hge, ?_, hne, ?_⟩
  · simp [hxa, hxb, hxy, hab, hay, hby]
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact dx
    · exact da
    · exact db
  · let F := insert ({x,y} : Finset V) (E \ P)
    refine ⟨⟨insert_nonempty _ _, ?_, hminF, ?_⟩, hhigh, ?_, haF, hbF⟩
    · intro e he'
      rcases mem_insert.mp he' with rfl | he'
      · exact card_pair hxy
      · exact hsize _ (mem_sdiff.mp he').1
    · have hfF : forest F (high F) := by
        have hh : high F = high E := hhigh
        rw [hh]
        exact newForest hsub hp hxy hd hf hsmall
      intro D hD hD' hlow
      obtain ⟨v, hv⟩ := hfF D hD hD' hlow
      exact ⟨v, memsupp.mpr (by rw [hv]; decide), hv⟩
    · change F.card + 2 = E.card
      unfold F
      rw [card_insert_of_notMem hn]
      change P.card = 3 at hcard
      have := card_sdiff_add_card_eq_card hsub
      omega

end Shortcut5

open Shortcut5 Finset

theorem Conjectures.Erdos.TuzaLowTripleShortcut : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let deg := fun (F : Finset (Finset V)) (x : V) => (F.filter (fun e => x ∈ e)).card
    let high := fun F : Finset (Finset V) => (supp F).filter (fun x => 3 ≤ deg F x)
    let core := fun F : Finset (Finset V) =>
      F.Nonempty ∧ (∀ e ∈ F, e.card = 2) ∧ (∀ x ∈ supp F, 2 ≤ deg F x) ∧
      (∀ D : Finset (Finset V), D ⊆ F → D.Nonempty →
        (∀ e ∈ D, ¬ e ⊆ high F) → ∃ x ∈ supp D, deg D x = 1)
    core E →
    (∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ (e ∩ f).Nonempty ∧
      Disjoint e (high E) ∧ Disjoint f (high E)) →
    ∃ x a b y : V,
      ({x, a, b, y} : Finset V).card = 4 ∧
      ({x, a} : Finset V) ∈ E ∧ ({a, b} : Finset V) ∈ E ∧ ({b, y} : Finset V) ∈ E ∧
      (∀ v ∈ ({x, a, b} : Finset V), deg E v = 2) ∧ ({x, y} : Finset V) ∉ E ∧
      (let F := insert ({x, y} : Finset V) (E \ {{x, a}, {a, b}, {b, y}})
       core F ∧ high F = high E ∧ F.card + 2 = E.card ∧ a ∉ supp F ∧ b ∉ supp F)) := by
  classical
  intro V _ _ E supp' deg' high' core' hc hlo
  obtain ⟨_, hsize, hmin, hforest⟩ := hc
  have hf : forest E (high E) := by
    intro D hD hn hl
    obtain ⟨v, _, hv⟩ := hforest D hD hn hl
    exact ⟨v, hv⟩
  have low (e : Finset V) (he : e ∈ E) (hd : Disjoint e (high E)) (v : V)
      (hv : v ∈ e) : deg E v = 2 := by
    have hsup : v ∈ supp E := mem_biUnion.mpr ⟨e, he, hv⟩
    have h1 : 2 ≤ deg E v := hmin v hsup
    have h2 : ¬ 3 ≤ deg E v := fun h => disjoint_left.mp hd hv (memhigh.mpr h)
    omega
  obtain ⟨e, he, f, hfe, hef, ⟨a, ha⟩, hde, hdf⟩ := hlo
  obtain ⟨hae, haf⟩ := mem_inter.mp ha
  obtain ⟨x, hax, heq⟩ := otherEnd (hsize _ he) hae
  rw [pair_comm] at heq
  obtain ⟨b, hab, hfq⟩ := otherEnd (hsize _ hfe) haf
  subst e f
  have hxb : x ≠ b := by
    intro h
    exact hef (by rw [h, pair_comm])
  have dx := low _ he hde x (by simp)
  have da := low _ hfe hdf a (by simp)
  have db := low _ hfe hdf b (by simp)
  have hb2 : 1 < (E.filter fun e => b ∈ e).card := by
    change 1 < deg E b
    omega
  obtain ⟨g, hg, hg'⟩ := exists_mem_ne hb2 ({a,b} : Finset V)
  obtain ⟨hge, hbg⟩ := mem_filter.mp hg
  obtain ⟨y, hby, rfl⟩ := otherEnd (hsize _ hge) hbg
  have hay : a ≠ y := by
    intro h
    exact hg' (by rw [h, pair_comm])
  refine ⟨x, a, b, y, ?_⟩
  exact shorten hmin hsize hf hax hxb hab hay hby he hfe hge dx da db
