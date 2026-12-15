import Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open Finset
open scoped BigOperators Classical

namespace KostochkaNonuniquenessAux

private lemma choose_two_int (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma fin3_ne_add_one (c : Fin 3) : c ≠ c + 1 := by
  decide +revert

private lemma fin3_add_one_asym (a b : Fin 3) : b = a + 1 → a ≠ b + 1 := by
  decide +revert

private lemma fin3_ne_iff (a b : Fin 3) : a ≠ b ↔ b = a + 1 ∨ a = b + 1 := by
  decide +revert

private lemma fin3_add_two_add_one (c : Fin 3) : c + 2 + 1 = c := by
  decide +revert

private lemma fin3_add_one_ne_add_two (c : Fin 3) : c + 1 ≠ c + 2 := by
  decide +revert

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  decide +revert

private lemma fin3_eq_add_two_iff (a b : Fin 3) : a = b + 1 ↔ b = a + 2 := by
  decide +revert

private def eEquiv (n : ℕ) : Fin 3 × Fin n ≃ Fin (3 * n) :=
  finProdFinEquiv

private def partOf (n : ℕ) (u : Fin (3 * n)) : Fin 3 :=
  ((eEquiv n).symm u).1

private def idxOf (n : ℕ) (u : Fin (3 * n)) : Fin n :=
  ((eEquiv n).symm u).2

private lemma partOf_mk (n : ℕ) (c : Fin 3) (i : Fin n) :
    partOf n (eEquiv n (c, i)) = c := by
  simp [partOf]

private lemma idxOf_mk (n : ℕ) (c : Fin 3) (i : Fin n) :
    idxOf n (eEquiv n (c, i)) = i := by
  simp [idxOf]

private lemma mk_partOf_idxOf (n : ℕ) (u : Fin (3 * n)) :
    eEquiv n (partOf n u, idxOf n u) = u := by
  simp [partOf, idxOf]

private def Vpart (n : ℕ) (c : Fin 3) : Finset (Fin (3 * n)) :=
  (Finset.univ : Finset (Fin n)).image (fun i => eEquiv n (c, i))

private lemma mem_Vpart (n : ℕ) (c : Fin 3) (u : Fin (3 * n)) :
    u ∈ Vpart n c ↔ partOf n u = c := by
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact partOf_mk n c i
  · intro hc
    refine Finset.mem_image.mpr ⟨idxOf n u, Finset.mem_univ _, ?_⟩
    rw [← hc, mk_partOf_idxOf]

private lemma card_Vpart (n : ℕ) (c : Fin 3) : (Vpart n c).card = n := by
  dsimp [Vpart]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have h := (eEquiv n).injective hij
    exact congrArg Prod.snd h

private lemma disjoint_Vpart (n : ℕ) {c1 c2 : Fin 3} (h : c1 ≠ c2) :
    Disjoint (Vpart n c1) (Vpart n c2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_Vpart] at hu1 hu2
  exact h (hu1.symm.trans hu2)

private lemma cover_Vpart (n : ℕ) : Vpart n 0 ∪ Vpart n 1 ∪ Vpart n 2 = Finset.univ := by
  ext u
  simp only [Finset.mem_union, mem_Vpart, Finset.mem_univ, iff_true]
  rcases fin3_cases (partOf n u) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private def Aside (n k : ℕ) (c : Fin 3) : Finset (Fin (3 * n)) :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < k)).image (fun i => eEquiv n (c, i))

private def Bside (n k : ℕ) (c : Fin 3) : Finset (Fin (3 * n)) :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.1)).image (fun i => eEquiv n (c, i))

private lemma mem_Aside (n k : ℕ) (c : Fin 3) (u : Fin (3 * n)) :
    u ∈ Aside n k c ↔ partOf n u = c ∧ (idxOf n u).1 < k := by
  constructor
  · intro hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨partOf_mk n c i, by rw [idxOf_mk]; exact (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hc, hik⟩
    refine Finset.mem_image.mpr ⟨idxOf n u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, ?_⟩
    rw [← hc, mk_partOf_idxOf]

private lemma mem_Bside (n k : ℕ) (c : Fin 3) (u : Fin (3 * n)) :
    u ∈ Bside n k c ↔ partOf n u = c ∧ k ≤ (idxOf n u).1 := by
  constructor
  · intro hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨partOf_mk n c i, by rw [idxOf_mk]; exact (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hc, hik⟩
    refine Finset.mem_image.mpr ⟨idxOf n u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, ?_⟩
    rw [← hc, mk_partOf_idxOf]

private lemma card_Aside (n k : ℕ) (hk : k ≤ n) (c : Fin 3) : (Aside n k c).card = k := by
  dsimp [Aside]
  rw [Finset.card_image_of_injective]
  · have hbij : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < k)).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hmk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  · intro i j hij
    exact congrArg Prod.snd ((eEquiv n).injective hij)

private lemma card_Bside (n k : ℕ) (hk : k ≤ n) (c : Fin 3) : (Bside n k c).card = n - k := by
  have hunion : Aside n k c ∪ Bside n k c = Vpart n c := by
    ext u
    simp only [Finset.mem_union, mem_Aside, mem_Bside, mem_Vpart]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hi : (idxOf n u).1 < k
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨h, Nat.le_of_not_lt hi⟩
  have hdisj : Disjoint (Aside n k c) (Bside n k c) := by
    rw [Finset.disjoint_left]
    intro u hA hB
    rw [mem_Aside] at hA
    rw [mem_Bside] at hB
    omega
  have hsum : (Aside n k c).card + (Bside n k c).card = (Vpart n c).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_Aside n k hk c, card_Vpart n c] at hsum
  omega

private def Gamma (n k : ℕ) (u v : Fin (3 * n)) : Prop :=
  (partOf n v = partOf n u + 1 ∧ ¬ ((idxOf n u).1 < k ∧ (idxOf n v).1 < k)) ∨
  (partOf n u = partOf n v + 1 ∧ ((idxOf n u).1 < k ∧ (idxOf n v).1 < k))

private lemma Gamma_irr (n k : ℕ) (u : Fin (3 * n)) : ¬ Gamma n k u u := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact fin3_ne_add_one (partOf n u) h
  · exact fin3_ne_add_one (partOf n u) h

private lemma Gamma_asym (n k : ℕ) (u v : Fin (3 * n)) : Gamma n k u v → ¬ Gamma n k v u := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact fin3_add_one_asym (partOf n u) (partOf n v) h1 h3
  · exact h2 ⟨h4.2, h4.1⟩
  · exact h4 ⟨h2.2, h2.1⟩
  · exact fin3_add_one_asym (partOf n v) (partOf n u) h1 h3

private lemma Gamma_tripartite (n k : ℕ) (u v : Fin (3 * n)) :
    (Gamma n k u v ∨ Gamma n k v u) ↔
    ¬ ((u ∈ Vpart n 0 ∧ v ∈ Vpart n 0) ∨ (u ∈ Vpart n 1 ∧ v ∈ Vpart n 1) ∨
       (u ∈ Vpart n 2 ∧ v ∈ Vpart n 2)) := by
  have hrhs : ¬ ((u ∈ Vpart n 0 ∧ v ∈ Vpart n 0) ∨ (u ∈ Vpart n 1 ∧ v ∈ Vpart n 1) ∨
      (u ∈ Vpart n 2 ∧ v ∈ Vpart n 2)) ↔ partOf n u ≠ partOf n v := by
    simp only [mem_Vpart]
    constructor
    · intro h heq
      rcases fin3_cases (partOf n u) with h0 | h1 | h2
      · exact h (Or.inl ⟨h0, heq.symm.trans h0⟩)
      · exact h (Or.inr (Or.inl ⟨h1, heq.symm.trans h1⟩))
      · exact h (Or.inr (Or.inr ⟨h2, heq.symm.trans h2⟩))
    · intro hne
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hne (h1.trans h2.symm)
  rw [hrhs, fin3_ne_iff]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · by_cases hi : (idxOf n u).1 < k ∧ (idxOf n v).1 < k
      · exact Or.inr (Or.inr ⟨h, hi.2, hi.1⟩)
      · exact Or.inl (Or.inl ⟨h, hi⟩)
    · by_cases hi : (idxOf n u).1 < k ∧ (idxOf n v).1 < k
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inl ⟨h, fun h' => hi ⟨h'.2, h'.1⟩⟩)

private lemma Gamma_noC4 (n k : ℕ) :
    ¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Gamma n k a b ∧ Gamma n k b c ∧ Gamma n k c d ∧ Gamma n k d a ∧
      ¬ Gamma n k a c ∧ ¬ Gamma n k c a ∧ ¬ Gamma n k b d ∧ ¬ Gamma n k d b := by
  rintro ⟨a, b, c, d, _, _, _, _, _, _, hab, hbc, hcd, hda, hnac, hnca, hnbd, hndb⟩
  have hpart_eq : ∀ u v : Fin (3 * n), ¬ Gamma n k u v → ¬ Gamma n k v u →
      partOf n u = partOf n v := by
    intro u v h1 h2
    have h := (Gamma_tripartite n k u v).not.mp (not_or.mpr ⟨h1, h2⟩)
    rw [not_not] at h
    simp only [mem_Vpart] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact hu.trans hv.symm
  have hac : partOf n a = partOf n c := hpart_eq a c hnac hnca
  have hbd : partOf n b = partOf n d := hpart_eq b d hnbd hndb
  rcases hab with ⟨h1, hnab_low⟩ | ⟨h1, ha_low, hb_low⟩
  · have hbc_low : (idxOf n b).1 < k ∧ (idxOf n c).1 < k := by
      rcases hbc with ⟨hbc1, _⟩ | ⟨_, hbc2⟩
      · rw [← hac] at hbc1
        exact absurd hbc1 (fin3_add_one_asym (partOf n a) (partOf n b) h1)
      · exact hbc2
    have hda_low : (idxOf n d).1 < k ∧ (idxOf n a).1 < k := by
      rcases hda with ⟨hda1, _⟩ | ⟨_, hda2⟩
      · rw [← hbd] at hda1
        exact absurd hda1 (fin3_add_one_asym (partOf n a) (partOf n b) h1)
      · exact hda2
    exact hnab_low ⟨hda_low.2, hbc_low.1⟩
  · have hbc_nlow : ¬ ((idxOf n b).1 < k ∧ (idxOf n c).1 < k) := by
      rcases hbc with ⟨_, hbc2⟩ | ⟨hbc1, _⟩
      · exact hbc2
      · rw [← hac] at hbc1
        exact absurd hbc1 (fin3_add_one_asym (partOf n b) (partOf n a) h1)
    have hcd_low : (idxOf n c).1 < k ∧ (idxOf n d).1 < k := by
      rcases hcd with ⟨hcd1, _⟩ | ⟨_, hcd2⟩
      · rw [← hbd, ← hac] at hcd1
        exact absurd hcd1 (fin3_add_one_asym (partOf n b) (partOf n a) h1)
      · exact hcd2
    exact hbc_nlow ⟨hb_low, hcd_low.1⟩

private lemma Gamma_outdeg (n k : ℕ) (v : Fin (3 * n)) :
    ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k v w)).card = n := by
  let c := partOf n v
  by_cases hv : (idxOf n v).1 < k
  · let f : Fin n → Fin (3 * n) := fun j =>
      if j.1 < k then eEquiv n (c + 2, j) else eEquiv n (c + 1, j)
    have hfilt : (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k v w) =
        (Finset.univ : Finset (Fin n)).image f := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hvw
        refine ⟨idxOf n w, ?_⟩
        dsimp [f]
        rcases hvw with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
        · have hnot : ¬ (idxOf n w).1 < k := fun hw => h2 ⟨hv, hw⟩
          simp only [hnot, ↓reduceIte]
          rw [← h1, mk_partOf_idxOf]
        · simp only [h2, ↓reduceIte]
          have hpw : partOf n w = c + 2 := (fin3_eq_add_two_iff c (partOf n w)).mp h1
          rw [← hpw, mk_partOf_idxOf]
      · rintro ⟨j, rfl⟩
        dsimp [f, Gamma]
        split_ifs with hj
        · right
          rw [partOf_mk, idxOf_mk]
          exact ⟨(fin3_add_two_add_one c).symm, hv, hj⟩
        · left
          rw [partOf_mk, idxOf_mk]
          exact ⟨rfl, fun h => hj h.2⟩
    rw [hfilt, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro j1 j2 hEq
      dsimp [f] at hEq
      split_ifs at hEq with h1 h2
      · exact congrArg Prod.snd ((eEquiv n).injective hEq)
      · have hpart := congrArg Prod.fst ((eEquiv n).injective hEq)
        exact absurd hpart.symm (fin3_add_one_ne_add_two c)
      · have hpart := congrArg Prod.fst ((eEquiv n).injective hEq)
        exact absurd hpart (fin3_add_one_ne_add_two c)
      · exact congrArg Prod.snd ((eEquiv n).injective hEq)
  · have hfilt : (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k v w) =
        Vpart n (c + 1) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Vpart]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
        · exact h1
        · exact absurd h2 hv
      · intro hw
        left
        exact ⟨hw, fun h => hv h.1⟩
    rw [hfilt, card_Vpart]

private lemma Gamma_indeg (n k : ℕ) (v : Fin (3 * n)) :
    ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w v)).card = n := by
  let c := partOf n v
  by_cases hv : (idxOf n v).1 < k
  · let f : Fin n → Fin (3 * n) := fun j =>
      if j.1 < k then eEquiv n (c + 1, j) else eEquiv n (c + 2, j)
    have hfilt : (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w v) =
        (Finset.univ : Finset (Fin n)).image f := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hwv
        refine ⟨idxOf n w, ?_⟩
        dsimp [f]
        rcases hwv with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
        · have hnot : ¬ (idxOf n w).1 < k := fun hw => h2 ⟨hw, hv⟩
          have hpw : partOf n w = c + 2 := (fin3_eq_add_two_iff c (partOf n w)).mp h1
          simp only [hnot, ↓reduceIte]
          rw [← hpw, mk_partOf_idxOf]
        · simp only [h2, ↓reduceIte]
          rw [← h1, mk_partOf_idxOf]
      · rintro ⟨j, rfl⟩
        dsimp [f, Gamma]
        split_ifs with hj
        · right
          rw [partOf_mk, idxOf_mk]
          exact ⟨rfl, hj, hv⟩
        · left
          rw [partOf_mk, idxOf_mk]
          exact ⟨(fin3_add_two_add_one c).symm, fun h => hj h.1⟩
    rw [hfilt, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro j1 j2 hEq
      dsimp [f] at hEq
      split_ifs at hEq with h1 h2
      · exact congrArg Prod.snd ((eEquiv n).injective hEq)
      · have hpart := congrArg Prod.fst ((eEquiv n).injective hEq)
        exact absurd hpart (fin3_add_one_ne_add_two c)
      · have hpart := congrArg Prod.fst ((eEquiv n).injective hEq)
        exact absurd hpart.symm (fin3_add_one_ne_add_two c)
      · exact congrArg Prod.snd ((eEquiv n).injective hEq)
  · have hfilt : (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w v) =
        Vpart n (c + 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Vpart]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, _, h2⟩)
        · exact (fin3_eq_add_two_iff c (partOf n w)).mp h1
        · exact absurd h2 hv
      · intro hw
        left
        exact ⟨(fin3_eq_add_two_iff c (partOf n w)).mpr hw, fun h => hv h.2⟩
    rw [hfilt, card_Vpart]

private noncomputable def FDFk (n k : ℕ) : Finset (Finset (Fin (3 * n))) :=
  ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
    (∀ u ∈ e, ∃ v ∈ e, Gamma n k u v ∨ Gamma n k v u) ∧
    (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Gamma n k u v → Gamma n k u w → v = w))

private noncomputable def highCompPairs (n : ℕ) (F : Finset (Finset (Fin (3 * n)))) :
    Finset (Finset (Fin (3 * n))) :=
  ((Finset.univ : Finset (Fin (3 * n))).powersetCard 2).filter (fun p =>
    (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ F).filter (fun e => p ⊆ e)).card =
      2 * n - 2)

private lemma highCompPairs_perm (n : ℕ) (F : Finset (Finset (Fin (3 * n))))
    (σ : Equiv.Perm (Fin (3 * n))) :
    (highCompPairs n (F.image (fun e => e.image σ))).card = (highCompPairs n F).card := by
  let φ : Finset (Fin (3 * n)) → Finset (Fin (3 * n)) := fun s => s.image σ
  have hφ_inj : Function.Injective φ := by
    intro s1 s2 h
    ext x
    have hx : σ x ∈ φ s1 ↔ σ x ∈ φ s2 := by rw [h]
    simp only [φ, Finset.mem_image] at hx
    constructor
    · intro h1
      obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h1, rfl⟩
      exact (σ.injective hyx) ▸ hy
    · intro h2
      obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h2, rfl⟩
      exact (σ.injective hyx) ▸ hy
  have hφ_sub : ∀ s t : Finset (Fin (3 * n)), φ s ⊆ φ t ↔ s ⊆ t := by
    intro s t
    constructor
    · intro h x hx
      have hmem : σ x ∈ φ t := h (Finset.mem_image_of_mem σ hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      exact (σ.injective hyx) ▸ hy
    · intro h
      exact Finset.image_subset_image h
  have hφ_card : ∀ s : Finset (Fin (3 * n)), (φ s).card = s.card := fun s =>
    Finset.card_image_of_injective s σ.injective
  have hφ_all : ∀ r : ℕ, ((Finset.univ : Finset (Fin (3 * n))).powersetCard r).image φ =
      (Finset.univ : Finset (Fin (3 * n))).powersetCard r := by
    intro r
    ext t
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hφ_card, hs]
    · intro ht
      refine ⟨t.image σ.symm, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ σ.symm.injective, ht]
      · ext x
        simp only [φ, Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
  have hset : highCompPairs n (F.image φ) = (highCompPairs n F).image φ := by
    ext q
    constructor
    · intro hq
      obtain ⟨hq2, hcodeg⟩ := Finset.mem_filter.mp hq
      rw [← hφ_all 2] at hq2
      obtain ⟨p, hp2, rfl⟩ := Finset.mem_image.mp hq2
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp2, ?_⟩, rfl⟩
      have hfilt_eq :
          (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ F.image φ).filter
            (fun e => φ p ⊆ e)) =
          (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ F).filter
            (fun e => p ⊆ e)).image φ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨⟨he3, heF⟩, hsub⟩
          rw [← hφ_all 3] at he3
          obtain ⟨e0, he03, rfl⟩ := Finset.mem_image.mp he3
          refine ⟨e0, ⟨⟨he03, fun h => heF ⟨e0, h, rfl⟩⟩, (hφ_sub p e0).mp hsub⟩, rfl⟩
        · rintro ⟨e0, ⟨⟨he03, he0F⟩, hsub⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, (hφ_sub p e0).mpr hsub⟩
          · rw [← hφ_all 3]
            exact Finset.mem_image_of_mem φ he03
          · rintro ⟨e1, he1F, heq⟩
            exact he0F (hφ_inj heq ▸ he1F)
      rw [hfilt_eq, Finset.card_image_of_injective _ hφ_inj] at hcodeg
      exact hcodeg
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp2, hcodeg⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [← hφ_all 2]
        exact Finset.mem_image_of_mem φ hp2
      · have hfilt_eq :
            (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ F.image φ).filter
              (fun e => φ p ⊆ e)) =
            (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ F).filter
              (fun e => p ⊆ e)).image φ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨he3, heF⟩, hsub⟩
            rw [← hφ_all 3] at he3
            obtain ⟨e0, he03, rfl⟩ := Finset.mem_image.mp he3
            refine ⟨e0, ⟨⟨he03, fun h => heF ⟨e0, h, rfl⟩⟩, (hφ_sub p e0).mp hsub⟩, rfl⟩
          · rintro ⟨e0, ⟨⟨he03, he0F⟩, hsub⟩, rfl⟩
            refine ⟨⟨?_, ?_⟩, (hφ_sub p e0).mpr hsub⟩
            · rw [← hφ_all 3]
              exact Finset.mem_image_of_mem φ he03
            · rintro ⟨e1, he1F, heq⟩
              exact he0F (hφ_inj heq ▸ he1F)
        rw [hfilt_eq, Finset.card_image_of_injective _ hφ_inj]
        exact hcodeg
  rw [hset, Finset.card_image_of_injective _ hφ_inj]

private lemma comp_triple_iff (n k : ℕ) (u v w : Fin (3 * n))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset (Fin (3 * n))) ∈
      ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k) ↔
    (partOf n u = partOf n v ∧ partOf n v = partOf n w) ∨
    (Gamma n k u v ∧ Gamma n k u w) ∨
    (Gamma n k v u ∧ Gamma n k v w) ∨
    (Gamma n k w u ∧ Gamma n k w v) := by
  let e : Finset (Fin (3 * n)) := {u, v, w}
  have he_card : e.card = 3 := by
    dsimp [e]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw]
    · simp [huv, huw]
  have he_all : e ∈ (Finset.univ : Finset (Fin (3 * n))).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he_card⟩
  have hnot_adj : ∀ x y : Fin (3 * n), ¬ (Gamma n k x y ∨ Gamma n k y x) ↔
      partOf n x = partOf n y := by
    intro x y
    rw [Gamma_tripartite]
    simp only [not_not, mem_Vpart]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h1.trans h2.symm
    · intro h
      rcases fin3_cases (partOf n x) with h0 | h1 | h2
      · exact Or.inl ⟨h0, h.symm.trans h0⟩
      · exact Or.inr (Or.inl ⟨h1, h.symm.trans h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h.symm.trans h2⟩)
  change e ∈ _ ↔ _
  simp only [Finset.mem_sdiff, FDFk, Finset.mem_filter, he_all, true_and]
  constructor
  · intro hnot
    by_cases h1 : ∀ x ∈ e, ∃ y ∈ e, Gamma n k x y ∨ Gamma n k y x
    · have h2 : ¬ ∀ x ∈ e, ∀ y ∈ e, ∀ z ∈ e, Gamma n k x y → Gamma n k x z → y = z :=
        fun h => hnot ⟨h1, h⟩
      push Not at h2
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := h2
      have hxy_ne : x ≠ y := fun h => Gamma_irr n k x (h ▸ hxy)
      have hxz_ne : x ≠ z := fun h => Gamma_irr n k x (h ▸ hxz)
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl
      · right; left
        rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy_ne
        · rcases hz with rfl | rfl | rfl
          · exact absurd rfl hxz_ne
          · exact absurd rfl hyz
          · exact ⟨hxy, hxz⟩
        · rcases hz with rfl | rfl | rfl
          · exact absurd rfl hxz_ne
          · exact ⟨hxz, hxy⟩
          · exact absurd rfl hyz
      · right; right; left
        rcases hy with rfl | rfl | rfl
        · rcases hz with rfl | rfl | rfl
          · exact absurd rfl hyz
          · exact absurd rfl hxz_ne
          · exact ⟨hxy, hxz⟩
        · exact absurd rfl hxy_ne
        · rcases hz with rfl | rfl | rfl
          · exact ⟨hxz, hxy⟩
          · exact absurd rfl hxz_ne
          · exact absurd rfl hyz
      · right; right; right
        rcases hy with rfl | rfl | rfl
        · rcases hz with rfl | rfl | rfl
          · exact absurd rfl hyz
          · exact ⟨hxy, hxz⟩
          · exact absurd rfl hxz_ne
        · rcases hz with rfl | rfl | rfl
          · exact ⟨hxz, hxy⟩
          · exact absurd rfl hyz
          · exact absurd rfl hxz_ne
        · exact absurd rfl hxy_ne
    · left
      push Not at h1
      obtain ⟨x, hx, hiso⟩ := h1
      have hpe : ∀ y ∈ e, partOf n x = partOf n y := fun y hy =>
        (hnot_adj x y).mp (not_or.mpr (hiso y hy))
      exact ⟨(hpe u (by simp [e])).symm.trans (hpe v (by simp [e])),
        (hpe v (by simp [e])).symm.trans (hpe w (by simp [e]))⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rintro ⟨hnoiso, _⟩
      obtain ⟨y, hy, hadj⟩ := hnoiso u (by simp [e])
      have hpy : partOf n u = partOf n y := by
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rfl
        · exact h1
        · exact h1.trans h2
      exact (hnot_adj u y).mpr hpy hadj
    · rintro ⟨_, hout⟩
      exact hvw (hout u (by simp [e]) v (by simp [e]) w (by simp [e]) h1 h2)
    · rintro ⟨_, hout⟩
      exact huw (hout v (by simp [e]) u (by simp [e]) w (by simp [e]) h1 h2)
    · rintro ⟨_, hout⟩
      exact huv (hout w (by simp [e]) u (by simp [e]) v (by simp [e]) h1 h2)

private lemma codeg_pair_eq (n k : ℕ) (u v : Fin (3 * n)) (huv : u ≠ v) :
    (((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k).filter
      (fun e => ({u, v} : Finset (Fin (3 * n))) ⊆ e)).card =
    ((Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
      w ≠ u ∧ w ≠ v ∧
      ({u, v, w} : Finset (Fin (3 * n))) ∈
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k))).card := by
  symm
  refine Finset.card_bij (fun w _ => ({u, v, w} : Finset (Fin (3 * n)))) ?_ ?_ ?_
  · intro w hw
    obtain ⟨_, _, _, hmem⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro w1 hw1 w2 hw2 heq
    obtain ⟨_, hw1u, hw1v, _⟩ := Finset.mem_filter.mp hw1
    have hmem : w1 ∈ ({u, v, w2} : Finset (Fin (3 * n))) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h hw1u
    · exact absurd h hw1v
    · exact h
  · intro e he
    obtain ⟨heComp, hsub⟩ := Finset.mem_filter.mp he
    have he3 : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp heComp).1).2
    have hdiff : (e \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, he3, Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (e \ {u, v}).card)
    have hwe : w ∈ e := (Finset.mem_sdiff.mp hw).1
    have hwn : w ∉ ({u, v} : Finset (Fin (3 * n))) := (Finset.mem_sdiff.mp hw).2
    have hwu : w ≠ u := fun h => hwn (by simp [h])
    have hwv : w ≠ v := fun h => hwn (by simp [h])
    have he_eq : ({u, v, w} : Finset (Fin (3 * n))) = e := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hwe
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, he3]
        · simp [hwv.symm]
        · simp [huv, hwu.symm]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwv, he_eq.symm ▸ heComp⟩, he_eq⟩

private lemma common_in_card_lt_of_arc (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n / 2)
    (u v : Fin (3 * n)) (huv : Gamma n k u v) :
    ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w u ∧ Gamma n k w v)).card ≤
      n - 2 := by
  let S := (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w u ∧ Gamma n k w v)
  change S.card ≤ n - 2
  rcases huv with ⟨hp_vu, hnab⟩ | ⟨hp_uv, hu_low, hv_low⟩
  · -- partOf v = partOf u + 1, ¬ (idx u < k ∧ idx v < k)
    by_cases hv_low : (idxOf n v).1 < k
    · -- Then ¬ (idxOf u < k), so S ⊆ Aside n k (partOf u + 2)
      have hu_nlow : ¬ (idxOf n u).1 < k := fun hu => hnab ⟨hu, hv_low⟩
      have hsub : S ⊆ Aside n k (partOf n u + 2) := by
        intro w hw
        obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw).2
        have hpw : partOf n w = partOf n u + 2 := by
          rcases hwu with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact (fin3_eq_add_two_iff (partOf n u) (partOf n w)).mp h1
          · exact absurd h2 hu_nlow
        have hw_low : (idxOf n w).1 < k := by
          rcases hwv with ⟨h1, _⟩ | ⟨_, h2, _⟩
          · rw [hpw, hp_vu] at h1
            have : ∀ c : Fin 3, c + 1 ≠ c + 2 + 1 := by decide
            exact absurd h1 (this (partOf n u))
          · exact h2
        exact (mem_Aside n k (partOf n u + 2) w).mpr ⟨hpw, hw_low⟩
      have hle : S.card ≤ k := by
        calc
          S.card ≤ (Aside n k (partOf n u + 2)).card := Finset.card_le_card hsub
          _ = k := card_Aside n k (by omega) _
      omega
    · -- ¬ (idxOf v < k), so S = ∅
      have hemp : S = ∅ := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hwu, hwv⟩
        have hpw_v : partOf n w = partOf n v + 2 := by
          rcases hwv with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact (fin3_eq_add_two_iff (partOf n v) (partOf n w)).mp h1
          · exact absurd h2 hv_low
        rw [hp_vu] at hpw_v
        have hpw_eq : partOf n w = partOf n u := by
          have : ∀ c : Fin 3, c + 1 + 2 = c := by decide
          rw [hpw_v, this]
        rcases hwu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact fin3_ne_add_one (partOf n u) (hpw_eq ▸ h1)
        · exact fin3_ne_add_one (partOf n u) (hpw_eq ▸ h1)
      rw [hemp, Finset.card_empty]
      omega
  · -- partOf u = partOf v + 1, idx u < k, idx v < k, so S = ∅
    have hemp : S = ∅ := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hwu, hwv⟩
      rcases hwu with ⟨h1, h2⟩ | ⟨h1, hw_low, _⟩
      · have hw_nlow : ¬ (idxOf n w).1 < k := fun hw => h2 ⟨hw, hu_low⟩
        have hpw : partOf n w = partOf n v := by
          have hpw2 := (fin3_eq_add_two_iff (partOf n u) (partOf n w)).mp h1
          rw [hp_uv] at hpw2
          have : ∀ c : Fin 3, c + 1 + 2 = c := by decide
          rw [hpw2, this]
        rcases hwv with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact fin3_ne_add_one (partOf n v) (hpw ▸ h3)
        · exact fin3_ne_add_one (partOf n v) (hpw ▸ h3)
      · rcases hwv with ⟨h3, h4⟩ | ⟨h3, _⟩
        · exact h4 ⟨hw_low, hv_low⟩
        · rw [hp_uv] at h1
          have : ∀ c : Fin 3, c + 1 + 1 ≠ c + 1 := by decide
          exact this (partOf n v) (h1.symm.trans h3)
    rw [hemp, Finset.card_empty]
    omega

private lemma highCompPairs_eq_union (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n / 2) :
    highCompPairs n (FDFk n k) =
      (Finset.univ : Finset (Fin 3)).biUnion (fun c =>
        (Aside n k c).powersetCard 2 ∪ (Bside n k c).powersetCard 2) := by
  have hpair_iff : ∀ u v : Fin (3 * n), u ≠ v →
      ((((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k).filter
        (fun e => ({u, v} : Finset (Fin (3 * n))) ⊆ e)).card = 2 * n - 2 ↔
      partOf n u = partOf n v ∧ ((idxOf n u).1 < k ↔ (idxOf n v).1 < k)) := by
    intro u v huv
    rw [codeg_pair_eq n k u v huv]
    let W := (Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
      w ≠ u ∧ w ≠ v ∧
      ({u, v, w} : Finset (Fin (3 * n))) ∈
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k))
    change W.card = 2 * n - 2 ↔ _
    by_cases hpart : partOf n u = partOf n v
    · have hn_uv : ¬ Gamma n k u v := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact fin3_ne_add_one (partOf n u) (hpart ▸ h)
      have hn_vu : ¬ Gamma n k v u := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact fin3_ne_add_one (partOf n u) (hpart ▸ h)
      let W1 := ((Vpart n (partOf n u)).erase u).erase v
      let W2 := (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w u ∧ Gamma n k w v)
      have hW_eq : W = W1 ∪ W2 := by
        ext w
        simp only [W, W1, W2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, mem_Vpart]
        constructor
        · rintro ⟨hwu, hwv, hcomp⟩
          rw [comp_triple_iff n k u v w huv hwu.symm hwv.symm] at hcomp
          rcases hcomp with ⟨_, hvw⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hwv, hwu, (hpart.trans hvw).symm⟩
          · exact absurd h1 hn_uv
          · exact absurd h1 hn_vu
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨hwv, hwu, hpw⟩ | ⟨hwu_arc, hwv_arc⟩)
          · refine ⟨hwu, hwv, ?_⟩
            rw [comp_triple_iff n k u v w huv hwu.symm hwv.symm]
            exact Or.inl ⟨hpart, hpart.symm.trans hpw.symm⟩
          · have hwu : w ≠ u := fun h => Gamma_irr n k u (h ▸ hwu_arc)
            have hwv : w ≠ v := fun h => Gamma_irr n k v (h ▸ hwv_arc)
            refine ⟨hwu, hwv, ?_⟩
            rw [comp_triple_iff n k u v w huv hwu.symm hwv.symm]
            exact Or.inr (Or.inr (Or.inr ⟨hwu_arc, hwv_arc⟩))
      have hdisj : Disjoint W1 W2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hpw : partOf n w = partOf n u := (mem_Vpart n _ w).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1))
        have hwu_arc : Gamma n k w u := (Finset.mem_filter.mp hw2).2.1
        rcases hwu_arc with ⟨h, _⟩ | ⟨h, _⟩ <;> exact fin3_ne_add_one (partOf n u) (hpw ▸ h)
      have hW1_card : W1.card = n - 2 := by
        have huV : u ∈ Vpart n (partOf n u) := (mem_Vpart n _ u).mpr rfl
        have hvV : v ∈ (Vpart n (partOf n u)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, (mem_Vpart n _ v).mpr hpart.symm⟩
        dsimp [W1]
        rw [Finset.card_erase_of_mem hvV, Finset.card_erase_of_mem huV, card_Vpart]
        omega
      have hW_card : W.card = n - 2 + W2.card := by
        rw [hW_eq, Finset.card_union_of_disjoint hdisj, hW1_card]
      rw [hW_card]
      by_cases hsame : (idxOf n u).1 < k ↔ (idxOf n v).1 < k
      · have hW2_eq : W2 = (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w u) := by
          ext w
          simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hwu
          dsimp [Gamma] at hwu ⊢
          rw [← hpart]
          rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, fun h => h2 ⟨h.1, hsame.mpr h.2⟩⟩
          · exact Or.inr ⟨h1, h2, hsame.mp h3⟩
        have hW2_card : W2.card = n := by
          rw [hW2_eq]
          exact Gamma_indeg n k u
        rw [hW2_card]
        constructor
        · intro _; exact ⟨hpart, hsame⟩
        · intro _; omega
      · have hW2_lt : W2.card < n := by
          have hsub : W2 ⊆ Vpart n (partOf n u + 2) := by
            intro w hw
            obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw).2
            by_cases hu_low : (idxOf n u).1 < k
            · have hv_nlow : ¬ (idxOf n v).1 < k := fun hv => hsame ⟨fun _ => hv, fun _ => hu_low⟩
              rcases hwv with ⟨h1, _⟩ | ⟨_, _, h2⟩
              · exact (mem_Vpart n _ w).mpr ((fin3_eq_add_two_iff (partOf n u) (partOf n w)).mp (hpart ▸ h1))
              · exact absurd h2 hv_nlow
            · rcases hwu with ⟨h1, _⟩ | ⟨_, _, h2⟩
              · exact (mem_Vpart n _ w).mpr ((fin3_eq_add_two_iff (partOf n u) (partOf n w)).mp h1)
              · exact absurd h2 hu_low
          have hk_pos : 0 < k := by
            by_cases hu_low : (idxOf n u).1 < k
            · omega
            · have hv_low : (idxOf n v).1 < k := by
                by_contra hv_nlow
                exact hsame ⟨fun h => absurd h hu_low, fun h => absurd h hv_nlow⟩
              omega
          let w0 : Fin (3 * n) := eEquiv n (partOf n u + 2, ⟨0, by omega⟩)
          have hw0_in : w0 ∈ Vpart n (partOf n u + 2) := (mem_Vpart n _ w0).mpr (partOf_mk _ _ _)
          have hw0_not : w0 ∉ W2 := by
            intro hw0
            obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw0).2
            have hp0 : partOf n w0 = partOf n u + 2 := partOf_mk _ _ _
            have hi0 : (idxOf n w0).1 < k := by rw [idxOf_mk]; exact hk_pos
            by_cases hu_low : (idxOf n u).1 < k
            · rcases hwu with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2 ⟨hi0, hu_low⟩
              · rw [hp0] at h1
                have : ∀ c : Fin 3, c + 2 ≠ c + 1 := by decide
                exact this (partOf n u) h1
            · have hv_low : (idxOf n v).1 < k := by
                by_contra hv_nlow
                exact hsame ⟨fun h => absurd h hu_low, fun h => absurd h hv_nlow⟩
              rcases hwv with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2 ⟨hi0, hv_low⟩
              · rw [hp0, ← hpart] at h1
                have : ∀ c : Fin 3, c + 2 ≠ c + 1 := by decide
                exact this (partOf n u) h1
          have hssub : W2 ⊂ Vpart n (partOf n u + 2) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hw0_not (heq ▸ hw0_in)⟩
          calc
            W2.card < (Vpart n (partOf n u + 2)).card := Finset.card_lt_card hssub
            _ = n := card_Vpart n _
        constructor
        · intro heq; omega
        · rintro ⟨_, h⟩; exact absurd h hsame
    · -- Different parts: WLOG Gamma u v (otherwise Gamma v u)
      have hadj : Gamma n k u v ∨ Gamma n k v u := by
        rw [Gamma_tripartite]
        simp only [mem_Vpart]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hpart (h1.trans h2.symm)
      have hcard_lt : ∀ a b : Fin (3 * n), a ≠ b → Gamma n k a b →
          ((Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
            w ≠ a ∧ w ≠ b ∧
            ({a, b, w} : Finset (Fin (3 * n))) ∈
              ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k))).card < 2 * n - 2 := by
        intro a b hab hgab
        have hpa_ne : partOf n a ≠ partOf n b := by
          intro hpeq
          rcases hgab with ⟨h, _⟩ | ⟨h, _⟩ <;> exact fin3_ne_add_one (partOf n a) (hpeq ▸ h)
        have hnba : ¬ Gamma n k b a := Gamma_asym n k a b hgab
        let A1 := ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k a w)).erase b
        let A2 := (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Gamma n k w a ∧ Gamma n k w b)
        have hsub : (Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
            w ≠ a ∧ w ≠ b ∧
            ({a, b, w} : Finset (Fin (3 * n))) ∈
              ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k)) ⊆ A1 ∪ A2 := by
          intro w hw
          obtain ⟨hwa, hwb, hcomp⟩ := (Finset.mem_filter.mp hw).2
          rw [comp_triple_iff n k a b w hab hwa.symm hwb.symm] at hcomp
          rcases hcomp with ⟨h1, _⟩ | ⟨_, haw⟩ | ⟨hba, _⟩ | ⟨hwa_arc, hwb_arc⟩
          · exact absurd h1 hpa_ne
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
              ⟨hwb, Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw⟩⟩)
          · exact absurd hba hnba
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa_arc, hwb_arc⟩)
        have hA1_card : A1.card = n - 1 := by
          dsimp [A1]
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgab⟩),
            Gamma_outdeg n k a]
        have hA2_card : A2.card ≤ n - 2 := common_in_card_lt_of_arc n k hn hk a b hgab
        have hle : ((Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
            w ≠ a ∧ w ≠ b ∧
            ({a, b, w} : Finset (Fin (3 * n))) ∈
              ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k))).card ≤
            A1.card + A2.card := by
          calc
            _ ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
            _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
        omega
      have hW_lt : W.card < 2 * n - 2 := by
        rcases hadj with hgab | hgba
        · exact hcard_lt u v huv hgab
        · have hW_sym : W = (Finset.univ : Finset (Fin (3 * n))).filter (fun w =>
              w ≠ v ∧ w ≠ u ∧
              ({v, u, w} : Finset (Fin (3 * n))) ∈
                ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3 \ FDFk n k)) := by
            ext w
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
            have hset_eq : ({u, v, w} : Finset (Fin (3 * n))) = {v, u, w} := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hset_eq]
            tauto
          rw [hW_sym]
          exact hcard_lt v u huv.symm hgba
      constructor
      · intro heq; omega
      · rintro ⟨h, _⟩; exact absurd h hpart
  ext p
  simp only [highCompPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union]
  constructor
  · rintro ⟨hp2, hcodeg⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
    obtain ⟨hpart, hsame⟩ := (hpair_iff u v huv).mp hcodeg
    refine ⟨partOf n u, ?_⟩
    by_cases hu_low : (idxOf n u).1 < k
    · left
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_Aside n k _ _).mpr ⟨rfl, hu_low⟩
      · exact (mem_Aside n k _ _).mpr ⟨hpart.symm, hsame.mp hu_low⟩
    · right
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_Bside n k _ _).mpr ⟨rfl, Nat.le_of_not_lt hu_low⟩
      · exact (mem_Bside n k _ _).mpr ⟨hpart.symm, Nat.le_of_not_lt (fun h => hu_low (hsame.mpr h))⟩
  · rintro ⟨c, (⟨hsub, hp2⟩ | ⟨hsub, hp2⟩)⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
      have hu := (mem_Aside n k c u).mp (hsub (by simp))
      have hv := (mem_Aside n k c v).mp (hsub (by simp))
      refine ⟨Finset.card_pair huv, (hpair_iff u v huv).mpr ⟨hu.1.trans hv.1.symm, ?_⟩⟩
      exact ⟨fun _ => hv.2, fun _ => hu.2⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
      have hu := (mem_Bside n k c u).mp (hsub (by simp))
      have hv := (mem_Bside n k c v).mp (hsub (by simp))
      refine ⟨Finset.card_pair huv, (hpair_iff u v huv).mpr ⟨hu.1.trans hv.1.symm, ?_⟩⟩
      exact ⟨fun h => by omega, fun h => by omega⟩

private lemma card_highCompPairs (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n / 2) :
    (highCompPairs n (FDFk n k)).card = 3 * (k.choose 2 + (n - k).choose 2) := by
  rw [highCompPairs_eq_union n k hn hk]
  have hdisj_p2 : ∀ X Y : Finset (Fin (3 * n)),
      Disjoint X Y → Disjoint (X.powersetCard 2) (Y.powersetCard 2) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro p hpX hpY
    obtain ⟨hsubX, hcard⟩ := Finset.mem_powersetCard.mp hpX
    obtain ⟨hsubY, _⟩ := Finset.mem_powersetCard.mp hpY
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
    exact Finset.disjoint_left.mp hXY (hsubX hx) (hsubY hx)
  have hdisj_AB : ∀ c : Fin 3, Disjoint (Aside n k c) (Bside n k c) := by
    intro c
    rw [Finset.disjoint_left]
    intro u hA hB
    rw [mem_Aside] at hA
    rw [mem_Bside] at hB
    omega
  have hdisj_c : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
      Disjoint ((Aside n k c1).powersetCard 2 ∪ (Bside n k c1).powersetCard 2)
               ((Aside n k c2).powersetCard 2 ∪ (Bside n k c2).powersetCard 2) := by
    intro c1 c2 hne
    have hdisj_sets : ∀ X Y : Finset (Fin (3 * n)),
        (∀ u ∈ X, partOf n u = c1) → (∀ u ∈ Y, partOf n u = c2) → Disjoint X Y := by
      intro X Y hX hY
      rw [Finset.disjoint_left]
      intro u huX huY
      exact hne ((hX u huX).symm.trans (hY u huY))
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact hdisj_p2 _ _ (hdisj_sets _ _ (fun u hu => ((mem_Aside n k c1 u).mp hu).1)
        (fun u hu => ((mem_Aside n k c2 u).mp hu).1))
    · exact hdisj_p2 _ _ (hdisj_sets _ _ (fun u hu => ((mem_Aside n k c1 u).mp hu).1)
        (fun u hu => ((mem_Bside n k c2 u).mp hu).1))
    · exact hdisj_p2 _ _ (hdisj_sets _ _ (fun u hu => ((mem_Bside n k c1 u).mp hu).1)
        (fun u hu => ((mem_Aside n k c2 u).mp hu).1))
    · exact hdisj_p2 _ _ (hdisj_sets _ _ (fun u hu => ((mem_Bside n k c1 u).mp hu).1)
        (fun u hu => ((mem_Bside n k c2 u).mp hu).1))
  rw [Finset.card_biUnion (fun c1 _ c2 _ hne => hdisj_c c1 c2 hne)]
  have hper : ∀ c : Fin 3,
      ((Aside n k c).powersetCard 2 ∪ (Bside n k c).powersetCard 2).card =
      k.choose 2 + (n - k).choose 2 := by
    intro c
    rw [Finset.card_union_of_disjoint (hdisj_p2 _ _ (hdisj_AB c)),
      Finset.card_powersetCard, Finset.card_powersetCard,
      card_Aside n k (by omega) c, card_Bside n k (by omega) c]
  rw [Finset.sum_congr rfl (fun c _ => hper c), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

private lemma choose_sum_strict_anti (n k1 k2 : ℕ) (h12 : k1 < k2) (h2 : k2 ≤ n / 2) :
    k2.choose 2 + (n - k2).choose 2 < k1.choose 2 + (n - k1).choose 2 := by
  have hk1_le : k1 ≤ n := by omega
  have hk2_le : k2 ≤ n := by omega
  have hsum_lt : k1 + k2 < n := by omega
  have h1 := choose_two_int k1
  have h2c := choose_two_int k2
  have h3 := choose_two_int (n - k1)
  have h4 := choose_two_int (n - k2)
  have hdiff_Z : (2 : ℤ) * ((k1.choose 2 + (n - k1).choose 2 : ℕ) : ℤ) -
      (2 : ℤ) * ((k2.choose 2 + (n - k2).choose 2 : ℕ) : ℤ) =
      2 * ((k2 : ℤ) - (k1 : ℤ)) * ((n : ℤ) - (k1 : ℤ) - (k2 : ℤ)) := by
    push_cast [Nat.cast_sub hk1_le, Nat.cast_sub hk2_le] at h3 h4 ⊢
    linarith [h1, h2c, h3, h4]
  have hpos1 : (0 : ℤ) < (k2 : ℤ) - (k1 : ℤ) := by
    have : (k1 : ℤ) < (k2 : ℤ) := by exact_mod_cast h12
    linarith
  have hpos2 : (0 : ℤ) < (n : ℤ) - (k1 : ℤ) - (k2 : ℤ) := by
    have : (k1 : ℤ) + (k2 : ℤ) < (n : ℤ) := by exact_mod_cast hsum_lt
    linarith
  have hprod : (0 : ℤ) < 2 * ((k2 : ℤ) - (k1 : ℤ)) * ((n : ℤ) - (k1 : ℤ) - (k2 : ℤ)) := by
    nlinarith
  have hlt_Z : ((k2.choose 2 + (n - k2).choose 2 : ℕ) : ℤ) <
      ((k1.choose 2 + (n - k1).choose 2 : ℕ) : ℤ) := by
    linarith
  exact_mod_cast hlt_Z

end KostochkaNonuniquenessAux

theorem Conjectures.TuranHypergraphs.KostochkaLinearNonuniqueness : by
  classical
  exact ∀ n : ℕ, 3 ≤ n →
    ∃ Fs : Fin (n / 2 + 1) → Finset (Finset (Fin (3 * n))),
      (∀ k : Fin (n / 2 + 1),
        (∀ e ∈ Fs k, e.card = 3) ∧
        (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ Fs k) ∧
        2 * (Fs k).card = n ^ 2 * (5 * n - 3)) ∧
      (∀ k1 k2 : Fin (n / 2 + 1), k1 ≠ k2 →
        ¬ ∃ σ : Equiv.Perm (Fin (3 * n)), Fs k2 = (Fs k1).image (fun e => e.image σ)) := by
  classical
  intro n hn
  refine ⟨fun k => KostochkaNonuniquenessAux.FDFk n k.1, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · intro S hScard
      have h1 := Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination.1
        (3 * n) (KostochkaNonuniquenessAux.Gamma n k.1)
        (KostochkaNonuniquenessAux.Gamma_irr n k.1)
        (KostochkaNonuniquenessAux.Gamma_asym n k.1)
        (KostochkaNonuniquenessAux.Gamma_noC4 n k.1) S hScard
      convert h1 using 2
      ext e
      simp [KostochkaNonuniquenessAux.FDFk]
    · have h2 := Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination.2
        n (KostochkaNonuniquenessAux.Gamma n k.1)
        (KostochkaNonuniquenessAux.Vpart n 0)
        (KostochkaNonuniquenessAux.Vpart n 1)
        (KostochkaNonuniquenessAux.Vpart n 2)
        (KostochkaNonuniquenessAux.Gamma_irr n k.1)
        (KostochkaNonuniquenessAux.Gamma_asym n k.1)
        (KostochkaNonuniquenessAux.card_Vpart n 0)
        (KostochkaNonuniquenessAux.card_Vpart n 1)
        (KostochkaNonuniquenessAux.card_Vpart n 2)
        (KostochkaNonuniquenessAux.disjoint_Vpart n (by decide))
        (KostochkaNonuniquenessAux.disjoint_Vpart n (by decide))
        (KostochkaNonuniquenessAux.disjoint_Vpart n (by decide))
        (KostochkaNonuniquenessAux.cover_Vpart n)
        (KostochkaNonuniquenessAux.Gamma_tripartite n k.1)
      have heq_main : 2 * (KostochkaNonuniquenessAux.FDFk n k.1).card = n ^ 2 * (5 * n - 3) := by
        have hreg := h2.2.2.mpr (fun v => by
          convert KostochkaNonuniquenessAux.Gamma_outdeg n k.1 v using 2)
        convert hreg using 3
        ext e
        simp [KostochkaNonuniquenessAux.FDFk]
      exact heq_main
  · intro k1 k2 hne
    rintro ⟨σ, hσ⟩
    have hperm := KostochkaNonuniquenessAux.highCompPairs_perm n
      (KostochkaNonuniquenessAux.FDFk n k1.1) σ
    rw [← hσ] at hperm
    have hc1 := KostochkaNonuniquenessAux.card_highCompPairs n k1.1 hn (Nat.lt_succ_iff.mp k1.2)
    have hc2 := KostochkaNonuniquenessAux.card_highCompPairs n k2.1 hn (Nat.lt_succ_iff.mp k2.2)
    rw [hc1, hc2] at hperm
    have hne_val : k1.1 ≠ k2.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hstrict := KostochkaNonuniquenessAux.choose_sum_strict_anti n k1.1 k2.1 hlt
        (Nat.lt_succ_iff.mp k2.2)
      omega
    · have hstrict := KostochkaNonuniquenessAux.choose_sum_strict_anti n k2.1 k1.1 hgt
        (Nat.lt_succ_iff.mp k1.2)
      omega

