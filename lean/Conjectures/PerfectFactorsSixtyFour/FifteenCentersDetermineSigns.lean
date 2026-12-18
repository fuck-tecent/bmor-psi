import Mathlib

namespace K64Count

private abbrev C59 := ZMod 59

private instance : Fact (Nat.Prime 59) := ⟨by decide⟩

private def EndAt (f : C59 → C59) (i z : C59) : Prop :=
  z = i + f i ∨ z = i - f i

private def Color (f : C59 → C59) (i j : C59) : Prop :=
  i ≠ j ∧ ∃ z, EndAt f i z ∧ EndAt f j z

private theorem Color.flip {f : C59 → C59} {i j : C59} (h : Color f i j) : Color f j i := by
  obtain ⟨hij, z, hi, hj⟩ := h
  exact ⟨Ne.symm hij, z, hj, hi⟩

private noncomputable def neighbors (f : C59 → C59) (i : C59) : Finset C59 := by
  classical
  exact Finset.univ.filter (Color f i)

private theorem mem_neighbors {f : C59 → C59} {i j : C59} :
    j ∈ neighbors f i ↔ Color f i j := by
  classical
  simp [neighbors]

private def Regular (f : C59 → C59) : Prop :=
  ∀ z : C59, (Finset.univ.filter (fun i : C59 => z = i + f i ∨ z = i - f i)).card = 2

private theorem endpointSum {f : C59 → C59} {i x y : C59}
    (hx : EndAt f i x) (hy : EndAt f i y) (hne : x ≠ y) : x + y = 2 * i := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (hx.trans hy.symm)).elim
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · exact (hne (hx.trans hy.symm)).elim

private theorem sharedUnique {f : C59 → C59} {i j x y : C59}
    (hij : i ≠ j) (hix : EndAt f i x) (hiy : EndAt f i y)
    (hjx : EndAt f j x) (hjy : EndAt f j y) : x = y := by
  by_contra hxy
  exact hij (mul_left_cancel₀ (by decide : (2 : C59) ≠ 0)
    ((endpointSum hix hiy hxy).symm.trans (endpointSum hjx hjy hxy)))

private theorem noThree {s : Finset C59} (hs : s.card = 2) {a b c : C59}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hsub : ({a,b,c} : Finset C59) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hle := Finset.card_le_card hsub
  have hthree : ({a,b,c} : Finset C59).card = 3 :=
    Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  omega

private theorem neighborsCard {f : C59 → C59} (hf : ∀ i, f i ≠ 0)
    (hreg : Regular f) (i : C59) : (neighbors f i).card = 2 := by
  classical
  have getOther (z : C59) (hi : EndAt f i z) :
      ∃ j, i ≠ j ∧ EndAt f j z ∧ ∀ k, i ≠ k → EndAt f k z → k = j := by
    let S : Finset C59 := Finset.univ.filter (fun k : C59 => z = k + f k ∨ z = k - f k)
    have hS : S.card = 2 := hreg z
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hone : (S.erase i).card = 1 := by
      have h := Finset.card_erase_add_one hiS
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
    have hjS : j ∈ S.erase i := hj ▸ Finset.mem_singleton_self j
    have hjFacts := Finset.mem_erase.mp hjS
    refine ⟨j, Ne.symm hjFacts.1, (Finset.mem_filter.mp hjFacts.2).2, ?_⟩
    intro k hik hk
    have hkS : k ∈ S.erase i := Finset.mem_erase.mpr
      ⟨Ne.symm hik, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    rwa [hj, Finset.mem_singleton] at hkS
  obtain ⟨j, hij, hplus, hplusU⟩ := getOther (i+f i) (Or.inl rfl)
  obtain ⟨k, hik, hminus, hminusU⟩ := getOther (i-f i) (Or.inr rfl)
  have hjk : j ≠ k := by
    intro he
    subst k
    have hs := sharedUnique hij (Or.inl rfl : EndAt f i (i+f i))
      (Or.inr rfl : EndAt f i (i-f i)) hplus hminus
    have hmul : (2 : C59) * f i = 0 := by linear_combination hs
    exact hf i ((mul_eq_zero.mp hmul).resolve_left (by decide))
  refine Finset.card_eq_two.mpr ⟨j, k, hjk, ?_⟩
  ext z
  simp only [mem_neighbors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hiz, x, hx, hz⟩
    rcases hx with hx | hx
    · exact Or.inl (hplusU z hiz (hx ▸ hz))
    · exact Or.inr (hminusU z hiz (hx ▸ hz))
  · rintro (rfl | rfl)
    · exact ⟨hij, i+f i, Or.inl rfl, hplus⟩
    · exact ⟨hik, i-f i, Or.inr rfl, hminus⟩

private theorem triangleEndpoint {f : C59 → C59} (hreg : Regular f) {a b c : C59}
    (hab : Color f a b) (hbc : Color f b c) (hca : Color f c a) :
    EndAt f a (a+b-c) := by
  obtain ⟨hab, u, hua, hub⟩ := hab
  obtain ⟨hbc, v, hvb, hvc⟩ := hbc
  obtain ⟨hca, w, hwc, hwa⟩ := hca
  have distinct (z : C59) (ha : EndAt f a z) (hb : EndAt f b z) (hc : EndAt f c z) : False := by
    let S : Finset C59 := Finset.univ.filter (fun k : C59 => z = k + f k ∨ z = k - f k)
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    exact noThree (show S.card = 2 from hreg z) haS hbS hcS hab (Ne.symm hca) hbc
  have huv : u ≠ v := fun h => distinct u hua hub (h ▸ hvc)
  have huw : u ≠ w := fun h => distinct u hua hub (h ▸ hwc)
  have hvw : v ≠ w := fun h => distinct v (h ▸ hwa) hvb hvc
  have hh : 2 * u = 2 * (a+b-c) := by
    linear_combination endpointSum hua hwa huw + endpointSum hub hvb huv - endpointSum hvc hwc hvw
  have hu : u = a+b-c := mul_left_cancel₀ (by decide : (2 : C59) ≠ 0) hh
  rwa [← hu]

private theorem disjointColorTriangle {A B : C59 → C59}
    (hab : ∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ A i ≠ B i ∧ A i ≠ -B i)
    (ha : Regular A) (hb : Regular B) {a b c : C59}
    (hA : Color A a b ∧ Color A b c ∧ Color A c a)
    (hB : Color B a b ∧ Color B b c ∧ Color B c a) : False := by
  have eA := triangleEndpoint ha hA.1 hA.2.1 hA.2.2
  have eB := triangleEndpoint hb hB.1 hB.2.1 hB.2.2
  rcases eA with eA | eA <;> rcases eB with eB | eB
  · exact (hab a).2.2.1 (by linear_combination eB - eA)
  · exact (hab a).2.2.2 (by linear_combination eB - eA)
  · exact (hab a).2.2.2 (by linear_combination eA - eB)
  · exact (hab a).2.2.1 (by linear_combination eA - eB)


private theorem easySub {f : C59 → C59} {S : Finset C59} {i : C59}
    (hc : ∀ x ∈ S, ∀ y, Color f x y → y = 0 ∨ y ∈ S)
    (hi : i ∈ S) : neighbors f i ⊆ (insert 0 S).erase i := by
  intro j hj
  have hjC := mem_neighbors.mp hj
  exact Finset.mem_erase.mpr
    ⟨Ne.symm hjC.1, Finset.mem_insert.mpr (hc i hi j hjC)⟩

private theorem easyCard {S : Finset C59} {i : C59} (hz : 0 ∉ S) (hi : i ∈ S) :
    ((insert 0 S).erase i).card = S.card := by
  have h := Finset.card_erase_add_one (Finset.mem_insert_of_mem hi (b := 0))
  rw [Finset.card_insert_of_notMem hz] at h
  omega

private theorem fillsTwo {f : C59 → C59} {S : Finset C59}
    (hS : S.card = 2) (hz : 0 ∉ S) (hn : ∀ i, (neighbors f i).card = 2)
    (hc : ∀ x ∈ S, ∀ y, Color f x y → y = 0 ∨ y ∈ S)
    {a b : C59} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    Color f a b ∧ Color f b 0 ∧ Color f 0 a := by
  have exactN (i : C59) (hi : i ∈ S) : neighbors f i = (insert 0 S).erase i :=
    Finset.eq_of_subset_of_card_le (easySub hc hi) (by rw [easyCard hz hi, hS, hn i])
  have ha0 : a ≠ 0 := fun he => hz (he ▸ ha)
  have hb0 : b ≠ 0 := fun he => hz (he ▸ hb)
  have hAz : Color f a 0 := mem_neighbors.mp (by rw [exactN a ha]; simp [Ne.symm ha0])
  refine ⟨mem_neighbors.mp ?_, mem_neighbors.mp ?_, hAz.flip⟩
  · rw [exactN a ha]
    exact Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_insert_of_mem hb⟩
  · rw [exactN b hb]
    simp [Ne.symm hb0]

private theorem classThree {A B : C59 → C59}
    (hab : ∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ A i ≠ B i ∧ A i ≠ -B i)
    (ha : Regular A) (hb : Regular B) {S : Finset C59} (h0 : 0 ∉ S)
    (hne : S.Nonempty)
    (hc : ∀ i ∈ S, ∀ j, Color A i j ∨ Color B i j → j = 0 ∨ j ∈ S) :
    3 ≤ S.card := by
  have hnA := neighborsCard (fun i => (hab i).1) ha
  have hnB := neighborsCard (fun i => (hab i).2.1) hb
  have hcA i hi j h := hc i hi j (Or.inl h)
  have hcB i hi j h := hc i hi j (Or.inr h)
  obtain ⟨x,hx⟩ := hne
  have hl : 2 ≤ S.card := by
    have H := Finset.card_le_card (easySub hcA hx)
    rwa [hnA x, easyCard h0 hx] at H
  by_contra h
  have he : S.card = 2 := by omega
  obtain ⟨a,b,hab',habS⟩ := Finset.card_eq_two.mp he
  have haS : a ∈ S := by simp [habS]
  have hbS : b ∈ S := by simp [habS]
  exact disjointColorTriangle hab ha hb (fillsTwo he h0 hnA hcA haS hbS hab')
    (fillsTwo he h0 hnB hcB haS hbS hab')

private theorem fillsInside {f : C59 → C59} {S : Finset C59}
    (hS : S.card = 3) (hn : ∀ i, (neighbors f i).card = 2)
    (hc : ∀ x ∈ S, ∀ y, Color f x y → y = 0 ∨ y ∈ S)
    {i : C59} (hi : i ∈ S) (hiz : ¬ Color f i 0) : neighbors f i = S.erase i := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    have hjc := mem_neighbors.mp hj
    refine Finset.mem_erase.mpr ⟨Ne.symm hjc.1, ?_⟩
    rcases hc i hi j hjc with rfl | hjS
    · exact (hiz hjc).elim
    · exact hjS
  · have h := Finset.card_erase_add_one hi
    rw [hn i]
    omega

private theorem smallColor {f : C59 → C59} {S : Finset C59}
    (h0 : 0 ∉ S) (hS : S.card = 3) (hn : ∀ i, (neighbors f i).card = 2)
    (hc : ∀ x ∈ S, ∀ y, Color f x y → y = 0 ∨ y ∈ S) :
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Color f a b) ∨ neighbors f 0 ⊆ S := by
  by_cases hz : ∃ i ∈ S, Color f i 0
  · right
    obtain ⟨i, hi, hiz⟩ := hz
    intro j hj
    by_contra hjS
    have hij : i ≠ j := fun he => hjS (he ▸ hi)
    have hForce (k : C59) (hk : k ∈ S.erase i) : k ∈ neighbors f i := by
      obtain ⟨hki, hkS⟩ := Finset.mem_erase.mp hk
      have hkz : ¬ Color f k 0 := by
        intro hkz
        have hjk : j ≠ k := fun he => hjS (he.symm ▸ hkS)
        exact noThree (hn 0) (mem_neighbors.mpr hiz.flip) hj
          (mem_neighbors.mpr hkz.flip) hij (Ne.symm hki) hjk
      have hikN : i ∈ neighbors f k := by
        rw [fillsInside hS hn hc hkS hkz]
        exact Finset.mem_erase.mpr ⟨Ne.symm hki, hi⟩
      exact mem_neighbors.mpr (mem_neighbors.mp hikN).flip
    have hsub : insert 0 (S.erase i) ⊆ neighbors f i := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact mem_neighbors.mpr hiz
      · exact hForce k hk
    have hzNot : 0 ∉ S.erase i := fun he => h0 (Finset.mem_erase.mp he).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hzNot, hn i] at hle
    have hsize := Finset.card_erase_add_one hi
    omega
  · left
    intro a ha b hb hab
    have hno : ¬ Color f a 0 := fun h => hz ⟨a,ha,h⟩
    apply mem_neighbors.mp
    rw [fillsInside hS hn hc ha hno]
    exact Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩

private theorem smallTouchesZero {A B : C59 → C59} {S : Finset C59}
    (hab : ∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ A i ≠ B i ∧ A i ≠ -B i)
    (ha : Regular A) (hb : Regular B) (h0 : 0 ∉ S) (hS : S.card = 3)
    (hc : ∀ i ∈ S, ∀ j, Color A i j ∨ Color B i j → j = 0 ∨ j ∈ S) :
    neighbors A 0 ⊆ S ∨ neighbors B 0 ⊆ S := by
  obtain hA | hA := smallColor h0 hS (neighborsCard (fun i => (hab i).1) ha)
    (fun i hi j h => hc i hi j (Or.inl h))
  · obtain hB | hB := smallColor h0 hS (neighborsCard (fun i => (hab i).2.1) hb)
      (fun i hi j h => hc i hi j (Or.inr h))
    · obtain ⟨a,b,c,hab',hac,hbc,hS'⟩ := Finset.card_eq_three.mp hS
      have haS : a ∈ S := by simp [hS']
      have hbS : b ∈ S := by simp [hS']
      have hcS : c ∈ S := by simp [hS']
      exact (disjointColorTriangle hab ha hb
        ⟨hA a haS b hbS hab', hA b hbS c hcS hbc, hA c hcS a haS (Ne.symm hac)⟩
        ⟨hB a haS b hbS hab', hB b hbS c hcS hbc, hB c hcS a haS (Ne.symm hac)⟩).elim
    · exact Or.inr hB
  · exact Or.inl hA


private theorem constOnEqv {G : C59 → C59 → Prop} {p : C59 → Prop}
    (hStep : ∀ a b, G a b → (p a ↔ p b))
    {a b : C59} (h : Relation.EqvGen G a b) : p a ↔ p b := by
  induction h with
  | rel a b h => exact hStep a b h
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open scoped BigOperators in
lemma centerCover (A B : ZMod 59 → ZMod 59)
    (hab : ∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ A i ≠ B i ∧ A i ≠ -B i)
    (ha : ∀ z : ZMod 59, (Finset.univ.filter (fun i : ZMod 59 => z = i+A i ∨ z = i-A i)).card = 2)
    (hb : ∀ z : ZMod 59, (Finset.univ.filter (fun i : ZMod 59 => z = i+B i ∨ z = i-B i)).card = 2) :
    ∃ T : Finset (ZMod 59), 0 ∉ T ∧ T.card ≤ 15 ∧
      ∀ p : ZMod 59 → Prop, (∀ i ∈ T, p i) →
        (∀ i j : ZMod 59, i ≠ 0 → j ≠ 0 → i ≠ j →
          ((∃ z, (z = i+A i ∨ z = i-A i) ∧ (z = j+A j ∨ z = j-A j)) ∨
           (∃ z, (z = i+B i ∨ z = i-B i) ∧ (z = j+B j ∨ z = j-B j))) →
          p i → p j) → ∀ i, i ≠ 0 → p i := by
  classical
  have hA : Regular A := ha
  have hB : Regular B := hb
  let G : C59 → C59 → Prop := fun i j => i ≠ 0 ∧ j ≠ 0 ∧ (Color A i j ∨ Color B i j)
  let st := Relation.EqvGen.setoid G
  let key (i : C59) : Quotient st := Quotient.mk st i
  let U : Finset C59 := Finset.univ.erase 0
  let Q := U.image key
  let C (q : Quotient st) : Finset C59 := U.filter (fun i => key i = q)
  let Sm := Q.filter (fun q => (C q).card = 3)
  let rep (q : Quotient st) : C59 := Quotient.out q
  have hRep (q : Quotient st) : key (rep q) = q := Quotient.out_eq q
  have hAt (q : Quotient st) (hq : q ∈ Q) : (C q).Nonempty := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have hRepS (q : Quotient st) (hq : q ∈ Q) : rep q ≠ 0 := by
    obtain ⟨i,hi⟩ := hAt q hq
    have hik : key i = q := (Finset.mem_filter.mp hi).2
    have hi0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hr : Relation.EqvGen G i (rep q) := Quotient.exact (hik.trans (hRep q).symm)
    exact (constOnEqv (p := fun i => i ≠ 0)
      (fun _ _ h => ⟨fun _ => h.2.1, fun _ => h.1⟩) hr).mp hi0
  have hZ (q : Quotient st) : 0 ∉ C q := by simp [C, U]
  have hCl (q : Quotient st) :
      ∀ i ∈ C q, ∀ j, Color A i j ∨ Color B i j → j = 0 ∨ j ∈ C q := by
    intro i hi j h
    by_cases hj : j = 0
    · exact Or.inl hj
    right
    obtain ⟨hi, hq⟩ := Finset.mem_filter.mp hi
    have hi0 := (Finset.mem_erase.mp hi).1
    have hg : G j i := ⟨hj, hi0, h.elim (fun h => Or.inl h.flip) (fun h => Or.inr h.flip)⟩
    have hk : key j = key i := Quotient.sound (Relation.EqvGen.rel j i hg)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hk.trans hq⟩
  have hMin (q : Quotient st) (hq : q ∈ Q) : 3 ≤ (C q).card :=
    classThree hab hA hB (hZ q) (hAt q hq) (hCl q)
  obtain ⟨a,ha0⟩ := Finset.card_pos.mp
    (show 0 < (neighbors A 0).card by rw [neighborsCard (fun i => (hab i).1) hA]; decide)
  obtain ⟨b,hb0⟩ := Finset.card_pos.mp
    (show 0 < (neighbors B 0).card by rw [neighborsCard (fun i => (hab i).2.1) hB]; decide)
  have hSmSub : Sm ⊆ {key a,key b} := by
    intro q hq
    have hSize := (Finset.mem_filter.mp hq).2
    rcases smallTouchesZero hab hA hB (hZ q) hSize (hCl q) with h | h
    · exact Finset.mem_insert.mpr (Or.inl ((Finset.mem_filter.mp (h ha0)).2.symm))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        ((Finset.mem_filter.mp (h hb0)).2.symm)))
  have hSm : Sm.card ≤ 2 := (Finset.card_le_card hSmSub).trans Finset.card_le_two
  have hSum : U.card = ∑ q ∈ Q, (C q).card := Finset.card_eq_sum_card_image key U
  have h58 : U.card = 58 := by
    have he := Finset.card_erase_add_one (Finset.mem_univ (0 : C59))
    have h59 : (Finset.univ : Finset C59).card = 59 := by
      rw [Finset.card_univ, ZMod.card]
    simp only [h59] at he
    exact Nat.add_right_cancel (show U.card + 1 = 58 + 1 from he)
  have hWeight :
      (∑ q ∈ Q, (if (C q).card = 3 then (1 : ℕ) else 0)) = Sm.card := by
    simp only [Sm, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hBd : Q.card * 4 ≤ U.card + Sm.card := by
    calc
      Q.card * 4 = ∑ _q ∈ Q, (4 : ℕ) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ q ∈ Q, ((C q).card + (if (C q).card = 3 then (1 : ℕ) else 0)) := by
        apply Finset.sum_le_sum
        intro q hq
        have := hMin q hq
        by_cases hh : (C q).card = 3 <;> simp [hh] <;> omega
      _ = U.card + Sm.card := by rw [Finset.sum_add_distrib, ← hSum, hWeight]
  have hQ : Q.card ≤ 15 := by omega
  refine ⟨Q.image rep, ?_, Finset.card_image_le.trans hQ, ?_⟩
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    exact hRepS q hq he
  intro p ht hstep i hi
  have hik : key i ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
  have hRepI : p (rep (key i)) := ht _ (Finset.mem_image_of_mem _ hik)
  have hPath : Relation.EqvGen G (rep (key i)) i := Quotient.exact (hRep (key i))
  refine (constOnEqv (p := p) ?_ hPath).mp hRepI
  intro x y hg
  obtain ⟨hx,hy,hg⟩ := hg
  rcases hg with ha' | hb'
  · exact ⟨hstep x y hx hy ha'.1 (Or.inl ha'.2),
           hstep y x hy hx ha'.flip.1 (Or.inl ha'.flip.2)⟩
  · exact ⟨hstep x y hx hy hb'.1 (Or.inr hb'.2),
           hstep y x hy hx hb'.flip.1 (Or.inr hb'.flip.2)⟩

end K64Count

namespace K64Aux

abbrev C := ZMod 59
abbrev F := ZMod 2
abbrev K := Fin 29
abbrev J := Unit ⊕ (K ⊕ K)

lemma add_neg_eq_sub (a b : C) : a + -b = a - b := (sub_eq_add_neg a b).symm

def ray (k : K) : C := (k.val : C) + 1

def enum (i : C) : J → C :=
  Sum.elim (fun _ => i) (Sum.elim (fun k => i + ray k) (fun k => i - ray k))

lemma posneg (z : C) : z = 0 ∨ ∃ k : K, z = ray k ∨ z = -ray k := by
  have aux : ∀ w : C, w.val < 30 → w = 0 ∨ ∃ k : K, w = ray k := by
    intro w hw
    by_cases h : w.val = 0
    · left
      simpa only [h, Nat.cast_zero] using (ZMod.natCast_zmod_val w).symm
    · right
      refine ⟨⟨w.val - 1, by omega⟩, ?_⟩
      unfold ray
      change w = ((w.val - 1 : ℕ) : C) + 1
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ w.val), ZMod.natCast_zmod_val]
  by_cases h : z.val < 30
  · rcases aux z h with hz | ⟨k,hk⟩
    · exact Or.inl hz
    · exact Or.inr ⟨k,Or.inl hk⟩
  · have hneg : (-z).val < 30 := by
      have hz : z ≠ 0 := by intro hz; subst z; simp at h
      let : NeZero z := ⟨hz⟩
      rw [ZMod.val_neg_of_ne_zero z]
      omega
    rcases aux (-z) hneg with hz | ⟨k,hk⟩
    · exact Or.inl (neg_eq_zero.mp hz)
    · exact Or.inr ⟨k, Or.inr (neg_eq_iff_eq_neg.mp hk)⟩

lemma cover (i z : C) : z = i ∨ ∃ k : K, z = i + ray k ∨ z = i - ray k := by
  rcases posneg (z-i) with h | ⟨k,h|h⟩
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr ⟨k, Or.inl (by linear_combination h)⟩
  · exact Or.inr ⟨k, Or.inr (by linear_combination h)⟩

lemma enum_bij (i : C) : Function.Bijective (enum i) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro z
    rcases cover i z with h | ⟨k,h|h⟩
    · exact ⟨.inl (), h.symm⟩
    · exact ⟨.inr (.inl k), h.symm⟩
    · exact ⟨.inr (.inr k), h.symm⟩
  · simp [J,K,C,ZMod.card]

def diff (c : C → F) (i : C) (k : K) : F :=
  c (i + ray k) + c (i - ray k)

lemma total (c : C → F) (i : C) :
    ∑ z, c z = c i + ∑ k, diff c i k := by
  let e := Equiv.ofBijective (enum i) (enum_bij i)
  rw [← Equiv.sum_comp e c]
  change (∑ z : J, c (enum i z)) = _
  simp only [J, Fintype.sum_sum_type, Fintype.sum_unique, enum, Sum.elim_inl, Sum.elim_inr,
    diff, Finset.sum_add_distrib]

def encode (i j : C) (c : C → F) : J → F :=
  Sum.elim (fun _ => c i) (Sum.elim (diff c i) (diff c j))

lemma inv_of_diff (c d : C → F) (i : C) (h : ∀ k, diff c i k = diff d i k)
    (z : C) : c (2*i-z) - d (2*i-z) = c z - d z := by
  have symm (k : K) : c (i - ray k) - d (i - ray k) = c (i + ray k) - d (i + ray k) := by
    have aux : ∀ a b x y : F, a+b = x+y → b-y = a-x := by decide
    exact aux _ _ _ _ (h k)
  rcases cover i z with hz | ⟨k, rfl|rfl⟩
  · subst z
    rw [show 2*i-i = i by ring]
  · rw [show 2*i-(i+ray k) = i-ray k by ring]
    exact symm k
  · rw [show 2*i-(i-ray k) = i+ray k by ring]
    exact (symm k).symm

lemma encode_bij (i j : C) (hij : i ≠ j) : Function.Bijective (encode i j) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro c d h
    have h0 : c i = d i := congrFun h (.inl ())
    have hi := inv_of_diff c d i (fun k => congrFun h (.inr (.inl k)))
    have hj := inv_of_diff c d j (fun k => congrFun h (.inr (.inr k)))
    let : Fact (Nat.Prime 59) := ⟨by decide⟩
    let a := 2 * (j-i)
    have ha : a ≠ 0 := mul_ne_zero (by decide : (2:C) ≠ 0) (sub_ne_zero.mpr hij.symm)
    have step (n : ℕ) : c (i + n * a) - d (i + n * a) = 0 := by
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        rw [show i + ↑(n+1) * a = 2*j - (2*i - (i + n*a)) by
          dsimp [a]
          push_cast
          ring]
        rw [hj, hi, ih]
    funext z
    have hza := step ((z-i)/a).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, show i+(z-i)=z by ring] at hza
    exact sub_eq_zero.mp hza
  · simp [C,J,K,ZMod.card]

def cut (k m : K) : F := if m = k then 1 else 0

def bit (a : F) : Bool := decide (a = 0)

def Mask (c : C → Bool) (i y : C) : Prop :=
  c (i+y) ≠ c (i-y) ∧ ∀ z : C, z ≠ i+y → z ≠ i-y → c z = c (2*i-z)

lemma cutMask (c : C → F) (i : C) (k : K) (y : C)
    (hy : y = ray k ∨ y = -ray k) (hd : ∀ m, diff c i m = cut k m) :
    Mask (fun z => bit (c z)) i y := by
  have hne : bit (c (i+ray k)) ≠ bit (c (i-ray k)) := by
    have aux : ∀ a b : F, a+b = 1 → bit a ≠ bit b := by decide
    apply aux
    change diff c i k = 1
    simp [hd,cut]
  have heq (m : K) (hm : m ≠ k) : bit (c (i+ray m)) = bit (c (i-ray m)) := by
    have aux : ∀ a b : F, a+b = 0 → bit a = bit b := by decide
    apply aux
    change diff c i m = 0
    simp [hd,cut,hm]
  constructor
  · rcases hy with rfl|rfl
    · exact hne
    · simpa only [add_neg_eq_sub, sub_neg_eq_add] using hne.symm
  · intro z hp hm
    rcases cover i z with hz | ⟨m, rfl | rfl⟩
    · subst z
      rw [show 2*i-i = i by ring]
    · have hmk : m ≠ k := by
        intro hk
        subst m
        rcases hy with rfl | rfl
        · exact hp rfl
        · exact hm (sub_neg_eq_add i (ray k)).symm
      rw [show 2*i-(i+ray m) = i-ray m by ring]
      exact heq m hmk
    · have hmk : m ≠ k := by
        intro hk
        subst m
        rcases hy with rfl | rfl
        · exact hm rfl
        · exact hp (add_neg_eq_sub i (ray k)).symm
      rw [show 2*i-(i-ray m) = i+ray m by ring]
      exact (heq m hmk).symm

lemma makeCuts (i j y t : C) (hij : i ≠ j) (hy : y ≠ 0) (ht : t ≠ 0) :
    ∃ c : C → Bool, Mask c i y ∧ Mask c j t ∧ c i = c j := by
  obtain ⟨k,hk⟩ := (posneg y).resolve_left hy
  obtain ⟨m,hm⟩ := (posneg t).resolve_left ht
  let out : J → F := Sum.elim (fun _ => 0) (Sum.elim (cut k) (cut m))
  obtain ⟨c,hc⟩ := (encode_bij i j hij).2 out
  have hi (l : K) : diff c i l = cut k l := congrFun hc (.inr (.inl l))
  have hj (l : K) : diff c j l = cut m l := congrFun hc (.inr (.inr l))
  refine ⟨fun z => bit (c z), cutMask c i k y hk hi, cutMask c j m t hm hj, ?_⟩
  have h := (total c i).symm.trans (total c j)
  simp only [hi,hj,cut,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact congrArg bit (add_right_cancel h)

abbrev V := C ⊕ Fin 5

def Inv (i x y : C) (c : V → Bool) : Prop :=
  c (.inl i) = c (.inr 0) ∧
  c (.inl (i+x)) = c (.inr 1) ∧ c (.inl (i-x)) = c (.inr 2) ∧
  c (.inl (i+y)) = c (.inr 3) ∧ c (.inl (i-y)) = c (.inr 4) ∧
  ∀ z : C, z ≠ i → z ≠ i+x → z ≠ i-x → z ≠ i+y → z ≠ i-y →
    c (.inl z) = c (.inl (2*i-z))

def PC (i j x y r s : C) : Prop :=
  ∀ c, Inv i x y c → Inv j r s c → ∀ a b, c a = c b

def Good (x y : C) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ≠ -y

def Hit (i x z : C) : Prop := z = i+x ∨ z = i-x
def Share (i j x r : C) : Prop := ∃ z, Hit i x z ∧ Hit j r z

variable {i j x y r s t z : C}

lemma Good.flip (g : Good x y) : Good (-x) y := by
  refine ⟨neg_ne_zero.mpr g.1, g.2.1, ?_, ?_⟩
  · exact fun h => g.2.2.2 (neg_eq_iff_eq_neg.mp h)
  · exact fun h => g.2.2.1 (neg_inj.mp h)

lemma Good.swap (g : Good x y) : Good y x := by
  refine ⟨g.2.1,g.1,g.2.2.1.symm,?_⟩
  exact fun h => g.2.2.2 (neg_eq_iff_eq_neg.mp h.symm)

lemma Good.signs (g : Good x y) (hx : r = x ∨ r = -x) (hy : s = y ∨ s = -y) :
    Good r s := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact g
  · exact g.swap.flip.swap
  · exact g.flip
  · exact g.flip.swap.flip.swap

lemma Hit.signs (hz : Hit i x z) (hr : r = x ∨ r = -x) : Hit i r z := by
  rcases hr with rfl | rfl
  · exact hz
  · simpa only [Hit,add_neg_eq_sub,sub_neg_eq_add,or_comm] using hz

lemma Share.signs (h : Share i j x y) (hr : r = x ∨ r = -x) (hs : s = y ∨ s = -y) :
    Share i j r s := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨z,hz.signs hr,hz'.signs hs⟩

lemma PC.flip (h : PC i j x y r s) : PC i j (-x) y (-r) s := by
  intro c hi hj a b
  let τ : V ≃ V := Equiv.sumCongr (Equiv.refl C) (Equiv.swap 1 2)
  have tr (k u v : C) (w : Inv k (-u) v c) : Inv k u v (c ∘ τ) := by
    simp only [Inv,add_neg_eq_sub,sub_neg_eq_add] at w
    obtain ⟨w0,w1,w2,w3,w4,wr⟩ := w
    exact ⟨w0,w2,w1,w3,w4,fun l hl h1 h2 => wr l hl h2 h1⟩
  obtain ⟨a', rfl⟩ := τ.surjective a
  obtain ⟨b', rfl⟩ := τ.surjective b
  exact h _ (tr i x y hi) (tr j r s hj) a' b'

lemma PC.swap (h : PC i j x y r s) : PC i j y x s r := by
  intro c hi hj a b
  let τ : V ≃ V := Equiv.sumCongr (Equiv.refl C) ((Equiv.swap 1 3).trans (Equiv.swap 2 4))
  have tr (k u v : C) (w : Inv k v u c) : Inv k u v (c ∘ τ) := by
    obtain ⟨w0,w1,w2,w3,w4,wr⟩ := w
    exact ⟨w0,w3,w4,w1,w2,fun l hl h1 h2 h3 h4 => wr l hl h3 h4 h1 h2⟩
  obtain ⟨a', rfl⟩ := τ.surjective a
  obtain ⟨b', rfl⟩ := τ.surjective b
  exact h _ (tr i x y hi) (tr j r s hj) a' b'

def point (p : C) : V → Bool :=
  Sum.elim (fun z => decide (z = p)) (fun a => decide (a = 1))

lemma point_inv (i : C) (g : Good x y) : Inv i x y (point (i+x)) := by
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  have h0 : i ≠ i+x := by intro h; exact g.1 (by linear_combination -h)
  have h1 : i-x ≠ i+x := by
    intro h
    exact (mul_ne_zero (by decide : (2:C) ≠ 0) g.1) (by linear_combination -h)
  have h2 : i+y ≠ i+x := fun h => g.2.2.1 (by linear_combination -h)
  have h3 : i-y ≠ i+x := fun h => g.2.2.2 (by linear_combination -h)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [point,h0]
  · simp [point]
  · simp [point,h1]
  · simp [point,h2]
  · simp [point,h3]
  · intro a _ hp hm _ _
    have hh : 2*i-a ≠ i+x := by intro h; exact hm (by linear_combination -h)
    simp [point,hp,hh]

lemma PC.plus (h : PC i j x y r s) (gi : Good x y) (gj : Good r s) : i+x ≠ j+r := by
  intro he
  have hj : Inv j r s (point (i+x)) := he.symm ▸ point_inv j gj
  have hab := h _ (point_inv i gi) hj (.inr 0) (.inr 1)
  simp [point] at hab

lemma PC.minus (h : PC i j x y r s) (gi : Good x y) (gj : Good r s) : i-x ≠ j-r := by
  simpa only [add_neg_eq_sub] using h.flip.plus gi.flip gj.flip

lemma forceX (h : PC i j x y r s) (h' : PC i j x y (-r) t)
    (gi : Good x y) (gj : Good r s) (gj' : Good (-r) t) (e : Share i j x r) : False := by
  have h1 := h.plus gi gj
  have h2 := h.minus gi gj
  have h3 := h'.plus gi gj'
  have h4 := h'.minus gi gj'
  rw [add_neg_eq_sub] at h3
  rw [sub_neg_eq_add] at h4
  obtain ⟨z,hi,hj⟩ := e
  rcases hi with ha | ha <;> rcases hj with hb | hb
  · exact h1 (ha.symm.trans hb)
  · exact h3 (ha.symm.trans hb)
  · exact h4 (ha.symm.trans hb)
  · exact h2 (ha.symm.trans hb)

variable {d : C → Bool}

lemma Mask.equalX (hi : Mask d i y) (gi : Good x y) : d (i+x) = d (i-x) := by
  have hp : i+x ≠ i+y := fun h => gi.2.2.1 (by linear_combination h)
  have hm : i+x ≠ i-y := fun h => gi.2.2.2 (by linear_combination h)
  rw [hi.2 _ hp hm,show 2*i-(i+x) = i-x by ring]

lemma Mask.equalHit (hi : Mask d i y) (gi : Good x y) (hz : Hit i x z) :
    d (i+x) = d z := by
  rcases hz with rfl | rfl
  · rfl
  · exact hi.equalX gi

def painted (d : C → Bool) (i x y : C) : V → Bool :=
  Sum.elim d (fun k =>
    if k = 0 then d i else if k = 1 then d (i+x) else if k = 2 then d (i+x)
    else if k = 3 then d (i+y) else d (i-y))

lemma paintInv (hi : Mask d i y) (gi : Good x y) :
    Inv i x y (painted d i x y) :=
  ⟨rfl,rfl,(hi.equalX gi).symm,rfl,rfl,fun z _ _ _ => hi.2 z⟩

lemma paintOther (hj : Mask d j s) (gj : Good r s) (hc : d i = d j)
    (hx : d (i+x) = d (j+r)) (hp : d (i+y) = d (j+s))
    (hm : d (i-y) = d (j-s)) : Inv j r s (painted d i x y) :=
  ⟨hc.symm,hx.symm,((hj.equalX gj).symm.trans hx.symm),hp.symm,hm.symm,
    fun z _ _ _ => hj.2 z⟩

lemma Mask.neg (hj : Mask d j s) : Mask d j (-s) := by
  simp only [Mask,add_neg_eq_sub,sub_neg_eq_add]
  exact ⟨hj.1.symm,fun z h1 h2 => hj.2 z h2 h1⟩

lemma forceY (hij : i ≠ j) (h : PC i j x y r s) (h' : PC i j x y r (-s))
    (gi : Good x y) (gj : Good r s) (e : Share i j x r) : False := by
  obtain ⟨d,hi,hj,hc⟩ := makeCuts i j y s hij gi.2.1 gj.2.1
  obtain ⟨z,hz,hz'⟩ := e
  have hx := (hi.equalHit gi hz).trans (hj.equalHit gj hz').symm
  have dichotomy : ∀ a b f g : Bool, a ≠ b → f ≠ g →
      (a = f ∧ b = g) ∨ (a = g ∧ b = f) := by decide
  apply hi.1
  rcases dichotomy _ _ _ _ hi.1 hj.1 with ⟨hp,hm⟩ | ⟨hp,hm⟩
  · exact h _ (paintInv hi gi) (paintOther hj gj hc hx hp hm) (.inl (i+y)) (.inl (i-y))
  · have h1 : d (i+y) = d (j+ -s) := by simpa only [add_neg_eq_sub] using hp
    have h2 : d (i-y) = d (j- -s) := by simpa only [sub_neg_eq_add] using hm
    exact h' _ (paintInv hi gi) (paintOther hj.neg gj.swap.flip.swap hc hx h1 h2)
      (.inl (i+y)) (.inl (i-y))

lemma propagateX {a b : C} (hij : i ≠ j)
    (h : PC i j x y r s) (h' : PC i j x y a b)
    (gi : Good x y) (gj : Good r s) (gj' : Good a b) (e : Share i j x r)
    (ha : a = r ∨ a = -r) (hb : b = s ∨ b = -s) : r = a ∧ s = b := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact ⟨rfl,rfl⟩
    · exact False.elim (forceY hij h h' gi gj e)
  · exact False.elim (forceX h h' gi gj gj' e)

lemma signs {a b : C} (ha : a = x ∨ a = -x) (hb : b = x ∨ b = -x) :
    b = a ∨ b = -a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

lemma propagate {a b : C} (hij : i ≠ j)
    (h : PC i j x y r s) (h' : PC i j x y a b)
    (gi : Good x y) (gj : Good r s) (gj' : Good a b)
    (e : Share i j x r ∨ Share i j y s)
    (ha : a = r ∨ a = -r) (hb : b = s ∨ b = -s) : r = a ∧ s = b := by
  rcases e with he | he
  · exact propagateX hij h h' gi gj gj' he ha hb
  · exact (propagateX hij h.swap h'.swap gi.swap gj.swap gj'.swap he hb ha).symm

end K64Aux

open K64Aux

theorem Conjectures.PerfectFactorsSixtyFour.FifteenCentersDetermineSigns : (by
    classical
    exact
      let inv : ZMod 59 → ZMod 59 → ZMod 59 → ((ZMod 59 ⊕ Fin 5) → Bool) → Prop :=
        fun i x y c =>
          c (.inl i) = c (.inr 0) ∧
          c (.inl (i+x)) = c (.inr 1) ∧ c (.inl (i-x)) = c (.inr 2) ∧
          c (.inl (i+y)) = c (.inr 3) ∧ c (.inl (i-y)) = c (.inr 4) ∧
          ∀ v : ZMod 59, v ≠ i → v ≠ i+x → v ≠ i-x → v ≠ i+y → v ≠ i-y →
            c (.inl v) = c (.inl (2*i-v))
      let connected : (ZMod 59 → ZMod 59) → (ZMod 59 → ZMod 59) → Prop :=
        fun u v => ∀ i j : ZMod 59, i ≠ 0 → j ≠ 0 → i ≠ j →
          ∀ c, inv i (u i) (v i) c → inv j (u j) (v j) c → ∀ a b, c a = c b
      let regular : (ZMod 59 → ZMod 59) → Prop :=
        fun f => ∀ v : ZMod 59,
          (Finset.univ.filter (fun i : ZMod 59 => v = i+f i ∨ v = i-f i)).card = 2
      ∀ A B : ZMod 59 → ZMod 59,
        (∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ A i ≠ B i ∧ A i ≠ -B i) →
        regular A → regular B →
        ∃ T : Finset (ZMod 59), 0 ∉ T ∧ T.card ≤ 15 ∧
          ∀ u v r s : ZMod 59 → ZMod 59,
            (∀ i, i ≠ 0 →
              (u i = A i ∨ u i = -A i) ∧ (v i = B i ∨ v i = -B i) ∧
              (r i = A i ∨ r i = -A i) ∧ (s i = B i ∨ s i = -B i)) →
            connected u v → connected r s →
            (∀ i ∈ T, u i = r i ∧ v i = s i) →
            ∀ i, i ≠ 0 → u i = r i ∧ v i = s i) := by
  classical
  dsimp only
  intro A B hab ha hb
  obtain ⟨T, h0, hsize, hcover⟩ := K64Count.centerCover A B hab ha hb
  refine ⟨T, h0, hsize, ?_⟩
  intro u v r s hall hc hc' hagree
  apply hcover (fun i => u i = r i ∧ v i = s i) hagree
  intro i j hi hj hij he heq
  obtain ⟨ui,vi,_,_⟩ := hall i hi
  obtain ⟨uj,vj,rj,sj⟩ := hall j hj
  have gi : Good (A i) (B i) := hab i
  have gj : Good (A j) (B j) := hab j
  have pc : PC i j (u i) (v i) (u j) (v j) := hc i j hi hj hij
  have pc' : PC i j (u i) (v i) (r j) (s j) := by
    rw [heq.1,heq.2]
    exact hc' i j hi hj hij
  refine propagate hij pc pc' (gi.signs ui vi) (gj.signs uj vj) (gj.signs rj sj) ?_
    (signs uj rj) (signs vj sj)
  rcases he with he | he
  · exact Or.inl (Share.signs (show Share i j (A i) (A j) from he) ui uj)
  · exact Or.inr (Share.signs (show Share i j (B i) (B j) from he) vi vj)
