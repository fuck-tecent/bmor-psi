import Mathlib

namespace ThreeShift

abbrev Tri := ℕ × ℕ × ℕ
def box (L : ℕ) : Finset Tri := (Finset.Icc 1 L) ×ˢ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L))
def val (t : Tri) : ℕ := 2^(t.1+1)+2^t.2.1+2^t.2.2
def rep (L s : ℕ) : ℕ := ((box L).filter fun t => val t = s).card
def dist3 (x y z : ℕ) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z
def regular (L : ℕ) (t : Tri) : Prop :=
  t.1+1 ≤ L ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ dist3 (t.1+1) t.2.1 t.2.2

theorem binaryInj (s t : Finset ℕ)
    (h : (∑ i ∈ s, (2:ℕ)^i) = ∑ i ∈ t, (2:ℕ)^i) : s = t :=
  Finset.geomSum_injective (show (2:ℕ) ≤ 2 from le_rfl) h

private def pairSupport (x y : ℕ) : Finset ℕ := if x = y then {x+1} else {x,y}

private theorem pairSupportSum (x y : ℕ) :
    (∑ i ∈ pairSupport x y, (2 : ℕ)^i) = 2^x + 2^y := by
  by_cases hxy : x = y
  · subst y
    simp [pairSupport, pow_succ, Nat.mul_two]
  · simp [pairSupport, hxy]

theorem pairUnique (bi : ∀ s t : Finset ℕ, (∑ i ∈ s, (2:ℕ)^i) = (∑ i ∈ t, (2:ℕ)^i) → s = t)
    (x y u v : ℕ) (h : 2^x+2^y=2^u+2^v) : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have he := bi (pairSupport x y) (pairSupport u v) (by rw [pairSupportSum, pairSupportSum, h])
  by_cases hxy : x = y
  · by_cases huv : u = v
    · simp [pairSupport, hxy, huv] at he
      exact Or.inl ⟨by omega, by omega⟩
    · have hc := congrArg Finset.card he
      simp [pairSupport, hxy, huv] at hc
  · by_cases huv : u = v
    · have hc := congrArg Finset.card he
      simp [pairSupport, hxy, huv] at hc
    · have hx : x ∈ pairSupport u v := by rw [← he]; simp [pairSupport, hxy]
      have hy : y ∈ pairSupport u v := by rw [← he]; simp [pairSupport, hxy]
      simp [pairSupport, huv] at hx hy
      omega

theorem noPair (bi : ∀ s t : Finset ℕ, (∑ i ∈ s, (2:ℕ)^i) = (∑ i ∈ t, (2:ℕ)^i) → s = t)
    (x y z u v : ℕ) (hd : dist3 x y z) (h : 2^x+2^y+2^z=2^u+2^v) : False := by
  obtain ⟨hxy, hxz, hyz⟩ := hd
  have he := bi {x,y,z} (pairSupport u v) (by
    simp [hxy, hxz, hyz, pairSupportSum, ← add_assoc, h])
  have hc := congrArg Finset.card he
  by_cases huv : u = v <;> simp [pairSupport, hxy, hxz, hyz, huv] at hc

private def decode (x y z : ℕ) : Tri := (x-1,y,z)

private def carry (u v : ℕ) : Finset Tri :=
  {decode (u-1) (u-1) v, decode (u-1) v (u-1), decode v (u-1) (u-1)}

private theorem cardThree (α : Type) [DecidableEq α] (x y z : α) :
    ({x,y,z} : Finset α).card ≤ 3 := by
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

private theorem collapse (x y z : ℕ) (hd : ¬ dist3 x y z) :
    ∃ u v : ℕ, 2^x+2^y+2^z = 2^u+2^v ∧ decode x y z ∈ carry u v := by
  by_cases eq : x = y
  · subst y
    exact ⟨x+1, z, by rw [pow_succ]; omega, by simp [carry]⟩
  by_cases eq' : x = z
  · subst z
    exact ⟨x+1, y, by rw [pow_succ]; omega, by simp [carry]⟩
  have hyz : y = z := by by_contra h; exact hd ⟨eq, eq', h⟩
  subst z
  exact ⟨y+1, x, by rw [pow_succ]; omega, by simp [carry]⟩

private def orbitSix (x y z : ℕ) : Finset Tri :=
  {decode x y z, decode y z x, decode z x y} ∪
  {decode x z y, decode y x z, decode z y x}

private theorem orbitMem (x y z a b c : ℕ) (hd : dist3 x y z) (hd' : dist3 a b c)
    (he : 2^x+2^y+2^z = 2^a+2^b+2^c) :
    decode a b c ∈ orbitSix x y z := by
  obtain ⟨hxy,hxz,hyz⟩ := hd
  obtain ⟨hab,hac,hbc⟩ := hd'
  have hh := binaryInj {x,y,z} {a,b,c}
    (by simp [hxy,hxz,hyz,hab,hac,hbc,← add_assoc,he])
  have ha : a ∈ ({x,y,z} : Finset ℕ) := by rw [hh]; simp
  have hb : b ∈ ({x,y,z} : Finset ℕ) := by rw [hh]; simp
  have hc : c ∈ ({x,y,z} : Finset ℕ) := by rw [hh]; simp
  simp only [orbitSix, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢
  grind

private theorem upper (L s : ℕ) : rep L s ≤ 6 := by
  classical
  by_cases h : ∃ u v : ℕ, s = 2^u + 2^v
  · obtain ⟨u,v,rfl⟩ := h
    apply le_trans (b := (carry u v ∪ carry v u).card)
    · apply Finset.card_le_card
      rintro ⟨a,b,c⟩ h
      have he : 2^(a+1)+2^b+2^c = 2^u+2^v := (Finset.mem_filter.mp h).2
      obtain ⟨i,j,hij,hm⟩ :=
        collapse (a+1) b c (fun hd => noPair binaryInj _ _ _ _ _ hd he)
      rcases pairUnique binaryInj i j u v (hij.symm.trans he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Finset.mem_union.mpr (Or.inl hm)
      · exact Finset.mem_union.mpr (Or.inr hm)
    · exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add (cardThree Tri _ _ _) (cardThree Tri _ _ _))
  · have hd (a b c : ℕ) (he : 2^(a+1)+2^b+2^c = s) : dist3 (a+1) b c := by
      by_contra hn
      obtain ⟨u,v,hc,_⟩ := collapse (a+1) b c hn
      exact h ⟨u,v,he.symm.trans hc⟩
    unfold rep
    by_cases hn : ((box L).filter (fun t => val t = s)).Nonempty
    · obtain ⟨⟨a,b,c⟩,ht⟩ := hn
      have he : 2^(a+1)+2^b+2^c = s := (Finset.mem_filter.mp ht).2
      apply le_trans (b := (orbitSix (a+1) b c).card)
      · apply Finset.card_le_card
        rintro ⟨x,y,z⟩ hx
        have he' : 2^(x+1)+2^y+2^z = s := (Finset.mem_filter.mp hx).2
        exact orbitMem _ _ _ _ _ _ (hd _ _ _ he) (hd _ _ _ he') (he.trans he'.symm)
      · unfold orbitSix
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (cardThree Tri _ _ _) (cardThree Tri _ _ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      omega

theorem sixRep (L : ℕ) (t : Tri) (ht : t ∈ box L) (hr : regular L t) :
    6 ≤ rep L (val t) := by
  rcases t with ⟨a,b,c⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc] at ht
  simp only [regular, dist3] at hr
  let S : Finset Tri := {(a,b,c), (a,c,b), (b-1,a+1,c), (b-1,c,a+1),
      (c-1,a+1,b), (c-1,b,a+1)}
  have hS : S.card = 6 := by
    unfold S
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  rw [← hS, rep]
  apply Finset.card_le_card
  intro t ht'
  apply Finset.mem_filter.mpr
  have hb : b - 1 + 1 = b := by omega
  have hc : c - 1 + 1 = c := by omega
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [box, Finset.mem_product, Finset.mem_Icc, val, hb, hc, and_true] <;>
    omega

theorem badBound (L : ℕ) [DecidablePred (regular L)] :
    ((box L).filter (fun t => ¬ regular L t)).card ≤ 6 * L^2 := by
  let I := Finset.Icc 1 L
  let U := (Finset.univ : Finset (Fin 6)) ×ˢ (I ×ˢ I)
  let f : Fin 6 × ℕ × ℕ → Tri := fun ⟨i,x,y⟩ =>
    match i.val with
    | 0 => (L,x,y)
    | 1 => (x,1,y)
    | 2 => (x,y,1)
    | 3 => (x,x+1,y)
    | 4 => (x,y,x+1)
    | _ => (x,y,y)
  have hu (i : Fin 6) {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) : (i,x,y) ∈ U :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hx,hy⟩⟩
  have hsub : ((box L).filter (fun t => ¬ regular L t)) ⊆ U.image f := by
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,h⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp ht
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    have he : a = L ∨ b = 1 ∨ c = 1 ∨ b = a+1 ∨ c = a+1 ∨ c = b := by
      simp only [Finset.mem_Icc] at ha hb hc
      simp only [regular,dist3] at h
      omega
    apply Finset.mem_image.mpr
    rcases he with h | h | h | h | h | h
    · subst a; exact ⟨_, hu 0 hb hc, rfl⟩
    · subst b; exact ⟨_, hu 1 ha hc, rfl⟩
    · subst c; exact ⟨_, hu 2 ha hb, rfl⟩
    · subst b; exact ⟨_, hu 3 ha hc, rfl⟩
    · subst c; exact ⟨_, hu 4 ha hb, rfl⟩
    · subst c; exact ⟨_, hu 5 ha hb, rfl⟩
  calc
    _ ≤ (U.image f).card := Finset.card_le_card hsub
    _ ≤ U.card := Finset.card_image_le
    _ = 6 * L^2 := by simp [U, I, Nat.card_Icc, sq]

theorem val_range (L : ℕ) (t : Tri) (ht : t ∈ box L) :
    val t ∈ Finset.Icc 1 (2^(L+2)) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc] at ht
  rw [Finset.mem_Icc]
  unfold val
  constructor
  · exact Nat.succ_le_of_lt (by positivity)
  · calc
      _ ≤ 2^(L+1) + 2^L + 2^L :=
        Nat.add_le_add (Nat.add_le_add
          (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht.1.2))
          (Nat.pow_le_pow_right (by decide) ht.2.1.2))
          (Nat.pow_le_pow_right (by decide) ht.2.2.2)
      _ = 2^(L+2) := by ring

theorem energyEq (L : ℕ) : (∑ s ∈ Finset.Icc 1 (2^(L+2)), (rep L s)^2) =
    ∑ t ∈ box L, rep L (val t) := by
  simpa only [Finset.sum_const, smul_eq_mul, rep, sq] using
    (Finset.sum_fiberwise_of_maps_to' (val_range L) (rep L))

end ThreeShift

open ThreeShift in
theorem Conjectures.Goldbach.ThreePowerShiftsSharpEnergy : (by
  classical
  exact
    let triples := fun L : ℕ => (Finset.Icc 1 L) ×ˢ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L))
    let r := fun L s : ℕ => ((triples L).filter fun a =>
      2^(a.1+1)+2^a.2.1+2^a.2.2 = s).card
    (∀ L s : ℕ, r L s ≤ 6) ∧
    ∃ C : ℕ, ∀ L : ℕ, 6*L^3 ≤
      (∑ s ∈ Finset.Icc 1 (2^(L+2)), (r L s)^2) + C*L^2) := by
  classical
  change (∀ L s : ℕ, rep L s ≤ 6) ∧ ∃ C : ℕ, ∀ L : ℕ,
    6*L^3 ≤ (∑ s ∈ Finset.Icc 1 (2^(L+2)), (rep L s)^2) + C*L^2
  refine ⟨upper, 36, ?_⟩
  intro L
  rw [energyEq]
  have cardBox : (box L).card = L^3 := by
    simp [box, Nat.card_Icc]
    <;> ring
  calc
    6*L^3 = ∑ _t ∈ box L, (6:ℕ) := by rw [Finset.sum_const, smul_eq_mul, cardBox, mul_comm]
    _ ≤ ∑ t ∈ box L, (rep L (val t) + if ¬ regular L t then 6 else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hr : regular L t
      · simpa [hr] using sixRep L t ht hr
      · simp [hr]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have h := badBound L
      omega
