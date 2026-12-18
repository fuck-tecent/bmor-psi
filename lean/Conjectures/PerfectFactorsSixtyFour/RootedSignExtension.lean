import Mathlib

open scoped Classical

namespace RootedSignProof

abbrev V := ZMod 2 × ZMod 2

theorem twice (x : V) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem cancel_middle (x y z : V) : (x + y) + (x + z) = y + z := by
  calc
    (x + y) + (x + z) = (x + x) + (y + z) := by abel
    _ = y + z := by rw [twice, zero_add]

variable {I : Type} [Fintype I]

def Near (D : I → I → V → Prop) (i j : I) : Prop := ∃! d, D i j d

theorem triangle_all (D : I → I → V → Prop)
    (hc : Fintype.card I = 58)
    (hs : ∀ i j d, D i j d ↔ D j i d)
    (hd : ∀ i d, D i i d ↔ d = 0)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∃ x y, D i j x ∧ D i k y ∧ D j k (x + y)) :
    ∀ i j k, ∃ x y, D i j x ∧ D i k y ∧ D j k (x + y) := by
  classical
  have he : ∀ i j, ∃ x, D i j x := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact ⟨0, (hd i 0).mpr rfl⟩
    have hb : ({i,j} : Finset I).card ≤ 2 := by
      simpa using (Finset.card_insert_le i ({j} : Finset I))
    have hn : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
      rw [Finset.card_univ, hc]
      omega
    have he' : ∃ k : I, k ∉ ({i,j} : Finset I) := by
      by_contra h
      have hsub : (Finset.univ : Finset I) ⊆ {i,j} := by
        intro k _
        by_contra hk
        exact h ⟨k,hk⟩
      have hh := Finset.card_le_card hsub
      omega
    obtain ⟨k, hk⟩ := he'
    have hki : k ≠ i ∧ k ≠ j := by simpa using hk
    obtain ⟨x, y, hx, _, _⟩ := ht i j k hij hki.1.symm hki.2.symm
    exact ⟨x,hx⟩
  intro i j k
  by_cases hij : i = j
  · subst j
    obtain ⟨y, hy⟩ := he i k
    exact ⟨0,y,(hd i 0).mpr rfl,hy,by simpa using hy⟩
  by_cases hik : i = k
  · subst k
    obtain ⟨x, hx⟩ := he i j
    exact ⟨x,0,hx,(hd i 0).mpr rfl,by simpa using (hs i j x).mp hx⟩
  by_cases hjk : j = k
  · subst k
    obtain ⟨x, hx⟩ := he i j
    exact ⟨x,x,hx,hx,(hd j (x+x)).mpr (twice x)⟩
  exact ht i j k hij hik hjk

theorem dense_overlap (D : I → I → V → Prop) (r : I)
    (hc : Fintype.card I = 58)
    (hs : ∀ i j d, D i j d ↔ D j i d)
    (hdense : ∀ i, 44 ≤ (Finset.univ.filter (Near D i)).card) :
    (∀ i j, ∃ a, (Near D r a ∧ Near D i a) ∧ Near D j a) ∧
    (∀ i a b, (Near D r a ∧ Near D i a) → (Near D r b ∧ Near D i b) →
      Relation.ReflTransGen
        (fun x y => (Near D r x ∧ Near D i x) ∧
          (Near D r y ∧ Near D i y) ∧ Near D x y) a b) := by
  classical
  have ns : ∀ i j, Near D i j → Near D j i := by
    intro i j h
    rcases h with ⟨d,hd,hu⟩
    exact ⟨d,(hs i j d).mp hd,fun e he => hu e ((hs i j e).mpr he)⟩
  let N : I → Finset I := fun i => Finset.univ.filter (Near D i)
  have hl (s t : Finset I) : s.card + t.card ≤ (s ∩ t).card + 58 := by
    have h := Finset.card_union_add_card_inter s t
    have hb : (s ∪ t).card ≤ 58 := by
      simpa [hc] using (Finset.card_le_card (Finset.subset_univ (s ∪ t)))
    omega
  have four (a b c d : I) : ∃ v, Near D a v ∧ Near D b v ∧ Near D c v ∧ Near D d v := by
    have ha := hdense a
    have hb := hdense b
    have hc' := hdense c
    have hd' := hdense d
    change 44 ≤ (N a).card at ha
    change 44 ≤ (N b).card at hb
    change 44 ≤ (N c).card at hc'
    change 44 ≤ (N d).card at hd'
    have h1 := hl (N a) (N b)
    have h2 := hl (N a ∩ N b) (N c)
    have h3 := hl ((N a ∩ N b) ∩ N c) (N d)
    have hp : 0 < (((N a ∩ N b) ∩ N c) ∩ N d).card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
    simpa [N, and_assoc] using (show ∃ v, v ∈ (((N a ∩ N b) ∩ N c) ∩ N d) from ⟨v,hv⟩)
  constructor
  · intro i j
    obtain ⟨a,hr,hi,hj,_⟩ := four r i j r
    exact ⟨a,⟨hr,hi⟩,hj⟩
  · intro i a b ha hb
    obtain ⟨v,hr,hi,hav,hbv⟩ := four r i a b
    exact (Relation.ReflTransGen.single ⟨ha,⟨hr,hi⟩,hav⟩).trans
      (Relation.ReflTransGen.single ⟨⟨hr,hi⟩,hb,ns b v hbv⟩)

theorem extend (D : I → I → V → Prop) (r : I)
    (hs : ∀ i j d, D i j d ↔ D j i d)
    (hd : ∀ i d, D i i d ↔ d = 0)
    (ht : ∀ i j k, ∃ x y, D i j x ∧ D i k y ∧ D j k (x+y))
    (ho : (∀ i j, ∃ a, (Near D r a ∧ Near D i a) ∧ Near D j a) ∧
      (∀ i a b, (Near D r a ∧ Near D i a) → (Near D r b ∧ Near D i b) →
        Relation.ReflTransGen
          (fun x y => (Near D r x ∧ Near D i x) ∧
            (Near D r y ∧ Near D i y) ∧ Near D x y) a b)) :
    ∃! q : I → V, q r = 0 ∧ ∀ i j, D i j (q i + q j) := by
  classical
  have he (i j : I) (h : Near D i j) : ∃ d, D i j d := h.exists
  let w (i j : I) : V := if h : Near D i j then Classical.choose (he i j h) else 0
  have hw (i j : I) (h : Near D i j) : D i j (w i j) := by
    simpa only [w, dif_pos h] using Classical.choose_spec (he i j h)
  have uniq (i j : I) (h : Near D i j) (d : V) (h' : D i j d) : d = w i j := by
    exact h.unique h' (hw i j h)
  have edge (i a b : I) (ha : Near D r a ∧ Near D i a)
      (hb : Near D r b ∧ Near D i b) (hab : Near D a b) :
      w r a + w i a = w r b + w i b := by
    obtain ⟨x,y,hx,hy,hxy⟩ := ht r a b
    have ex := uniq r a ha.1 x hx
    have ey := uniq r b hb.1 y hy
    have ez := uniq a b hab (x+y) hxy
    obtain ⟨u,v,hu,hv,huv⟩ := ht i a b
    have eu := uniq i a ha.2 u hu
    have ev := uniq i b hb.2 v hv
    have ew := uniq a b hab (u+v) huv
    have hh : (w r a + w r b) = (w i a + w i b) := by
      rw [← ex, ← ey, ← eu, ← ev]
      exact ez.trans ew.symm
    have hh' := congrArg (fun z : V => z + w r b + w i a) hh
    have aa : (w r a + w r b) + w r b + w i a = w r a + w i a := by
      simp only [add_assoc, twice, add_zero]
    have bb : (w i a + w i b) + w r b + w i a = w r b + w i b := by
      calc
        _ = (w i a + w i a) + (w r b + w i b) := by abel
        _ = _ := by rw [twice, zero_add]
    exact aa.symm.trans (hh'.trans bb)
  have path (i a b : I) (ha : Near D r a ∧ Near D i a)
      (hb : Near D r b ∧ Near D i b) : w r a + w i a = w r b + w i b := by
    have hp := ho.2 i a b ha hb
    induction hp with
    | refl => rfl
    | @tail b c hbc hstep ih =>
      exact (ih hstep.1).trans (edge i b c hstep.1 hstep.2.1 hstep.2.2)
  let a : I → I := fun i => Classical.choose (ho.1 i i)
  have ha (i : I) : Near D r (a i) ∧ Near D i (a i) :=
    (Classical.choose_spec (ho.1 i i)).1
  let q : I → V := fun i => w r (a i) + w i (a i)
  have qvia (i b : I) (hb : Near D r b ∧ Near D i b) :
      q i = w r b + w i b := path i (a i) b (ha i) hb
  have qr : q r = 0 := twice _
  have good : ∀ i j, D i j (q i + q j) := by
    intro i j
    obtain ⟨b,hr,hj⟩ := ho.1 i j
    obtain ⟨x,y,hx,hy,hxy⟩ := ht b i j
    have ei : y = w j b := uniq j b hj y ((hs b j y).mp hy)
    have ej : x = w i b := uniq i b hr.2 x ((hs b i x).mp hx)
    rw [qvia i b hr, qvia j b ⟨hr.1,hj⟩, cancel_middle]
    simpa [ei,ej,add_comm] using hxy
  refine ⟨q,⟨qr,good⟩,?_⟩
  intro q' hq'
  apply funext
  intro i
  have h1 := hq'.2 r (a i)
  rw [hq'.1,zero_add] at h1
  have e1 := uniq r (a i) (ha i).1 (q' (a i)) h1
  have e2 := uniq i (a i) (ha i).2 (q' i + q' (a i)) (hq'.2 i (a i))
  change q' i = w r (a i) + w i (a i)
  rw [← e1, ← e2]
  calc
    q' i = (q' (a i) + q' (a i)) + q' i := by rw [twice,zero_add]
    _ = q' (a i) + (q' i + q' (a i)) := by abel

end RootedSignProof


theorem Conjectures.PerfectFactorsSixtyFour.RootedSignExtension : (by
    classical
    exact ∀ (I : Type) [Fintype I] (r : I)
        (D : I → I → (ZMod 2 × ZMod 2) → Prop),
      let near := fun i j : I => ∃! d : ZMod 2 × ZMod 2, D i j d
      let both := fun i a : I => near r a ∧ near i a
      let overlap : Prop :=
        (∀ i j : I, ∃ a : I, both i a ∧ near j a) ∧
        (∀ i a b : I, both i a → both i b →
          Relation.ReflTransGen (fun x y : I => both i x ∧ both i y ∧ near x y) a b)
      let dense : Prop :=
        ∀ i : I, 44 ≤ (Finset.univ.filter (fun j : I => near i j)).card
      let triples : Prop :=
        ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
          ∃ x y : ZMod 2 × ZMod 2, D i j x ∧ D i k y ∧ D j k (x + y)
      let good := fun q : I → (ZMod 2 × ZMod 2) =>
        ∀ i j : I, D i j (q i + q j)
      Fintype.card I = 58 →
      (∀ i j d, D i j d ↔ D j i d) →
      (∀ i d, D i i d ↔ d = 0) →
      ((triples ∧ (overlap ∨ dense)) →
        ∃! q : I → (ZMod 2 × ZMod 2), q r = 0 ∧ good q) ∧
      ((∃ q : I → (ZMod 2 × ZMod 2), good q) → triples)) := by
  intro I inst r D
  dsimp only
  intro hc hs hd
  constructor
  · rintro ⟨ht,ho⟩
    have ht' := RootedSignProof.triangle_all D hc hs hd ht
    rcases ho with ho | hn
    · exact RootedSignProof.extend D r hs hd ht' ho
    · exact RootedSignProof.extend D r hs hd ht'
        (RootedSignProof.dense_overlap D r hc hs hn)
  · rintro ⟨q,hq⟩ i j k _ _ _
    refine ⟨q i + q j, q i + q k, hq i j, hq i k, ?_⟩
    rw [RootedSignProof.cancel_middle]
    exact hq j k
