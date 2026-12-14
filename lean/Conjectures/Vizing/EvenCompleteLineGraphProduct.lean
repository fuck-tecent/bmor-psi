import Mathlib
import Conjectures.Vizing.FractionalCliqueCoverCapacity

/- The verified fractional clique theorem is used for the product estimate.
Source: https://www.goldbach.tech/api/v1/tasks/L-vizing-fractional-clique-cover-capacity
We prove the matching, star count and triangle obstruction here. -/

open Finset
namespace EvenLine
abbrev E (m : ℕ) := {s : Finset (Fin (2*m)) // s.card = 2}
variable {m : ℕ}

def edge (i j : Fin (2*m)) (h : i ≠ j) : E m :=
  ⟨{i,j}, card_eq_two.mpr ⟨i,j,h,rfl⟩⟩

def meets (x y : E m) := ¬ Disjoint x.val y.val

lemma leftOut (B : Finset (Fin (2*m))) (hb : B.card+2 ≤ 2*m) :
    ∃ e : E m, ∀ i ∈ e.val, i ∉ B := by
  have h : 1 < (univ \ B).card := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  refine ⟨edge i j hij, ?_⟩
  intro k hk
  change k ∈ ({i,j} : Finset _) at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact (mem_sdiff.mp hi).2
  · exact (mem_sdiff.mp hj).2

lemma minimum (_hm : 1 ≤ m) (G : SimpleGraph (E m))
    (adj : ∀ x y, G.Adj x y ↔ (x ≠ y ∧ meets x y)) :
    IsLeast {k : ℕ | ∃ S : Finset (E m), S.card = k ∧
      ∀ x, ∃ u ∈ S, u = x ∨ G.Adj u x} m := by
  classical
  have low (S : Finset (E m)) (hS : ∀ x, ∃ u ∈ S, u = x ∨ G.Adj u x) :
      m ≤ S.card := by
    by_contra! hs
    have hc : (S.biUnion Subtype.val).card ≤ S.card*2 := by
      refine card_biUnion_le.trans ?_
      have h (i : E m) : i.val.card = 2 := i.property
      simp only [h, sum_const, smul_eq_mul, le_refl]
    obtain ⟨x,hx⟩ := leftOut (S.biUnion Subtype.val) (by omega)
    obtain ⟨u,hu,he⟩ := hS x
    have hd : Disjoint u.val x.val := by
      exact disjoint_left.mpr fun i hi hi' => hx i hi' (mem_biUnion.mpr ⟨u,hu,hi⟩)
    rcases he with rfl | h
    · have := disjoint_self.mp hd
      have hu' := u.property
      change u.val = ∅ at this
      rw [this, card_empty] at hu'
      omega
    · exact ((adj u x).mp h).2 hd
  have ha (i : Fin m) : 2*i.val < 2*m := by omega
  have hb (i : Fin m) : 2*i.val+1 < 2*m := by omega
  let d : Fin m → E m := fun i =>
    edge ⟨2*i.val,ha i⟩ ⟨2*i.val+1,hb i⟩ (by intro h; have := congrArg Fin.val h; simp at this)
  let S := univ.image d
  have hS : ∀ x, ∃ u ∈ S, u = x ∨ G.Adj u x := by
    intro x
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < x.val.card by rw [x.property]; decide)
    let j : Fin m := ⟨i.val/2,by omega⟩
    refine ⟨d j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    by_cases he : d j = x
    · exact Or.inl he
    refine Or.inr ((adj _ _).mpr ⟨he, not_disjoint_iff.mpr ⟨i,?_,hi⟩⟩)
    simp only [d,edge,mem_insert,mem_singleton,Fin.ext_iff,j]
    omega
  refine ⟨⟨S,le_antisymm ?_ (low S hS),hS⟩,?_⟩
  · exact card_image_le.trans (by simp)
  · rintro k ⟨D,rfl,hD⟩
    exact low D hD



lemma pairOf (x : E m) {i j : Fin (2*m)} (hi : i ∈ x.val)
    (hj : j ∈ x.val) (hne : i ≠ j) : x.val = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (singleton_subset_iff.mpr hj)
  · rw [x.property, show ({i,j} : Finset _).card = 2 from card_eq_two.mpr ⟨i,j,hne,rfl⟩]

lemma other (x : E m) {i : Fin (2*m)} (hi : i ∈ x.val) :
    ∃ j, j ≠ i ∧ x.val = {i,j} := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp x.property
  rw [h, mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨b,hab.symm,h⟩
  · exact ⟨a,hab,h.trans (pair_comm _ _)⟩

lemma triangle (S : Finset (E m)) (h : ∀ x ∈ S, ∀ y ∈ S, meets x y)
    (hn : ¬∃ i, ∀ x ∈ S, i ∈ x.val) : S.card ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨a,b,hab,e⟩ := card_eq_two.mp x.property
  push Not at hn
  obtain ⟨y,hy,hy'⟩ := hn a
  obtain ⟨z,hz,hz'⟩ := hn b
  have hit (u : E m) (hu : u ∈ S) : a ∈ u.val ∨ b ∈ u.val := by
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp (h x hx u hu)
    rw [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> tauto
  have unique {i j : Fin (2*m)} {v w : E m} (hv : v ∈ S) (hw : w ∈ S)
      (hvi : i ∈ v.val) (hvj : j ∉ v.val) (hwi : i ∉ w.val) (hwj : j ∈ w.val)
      (u : E m) (hu : u ∈ S) (hui : i ∉ u.val) (huj : j ∈ u.val) : u = w := by
    obtain ⟨k,_,ek⟩ := other v hvi
    have aux (t : E m) (ht : t ∈ S) (hti : i ∉ t.val) (htj : j ∈ t.val) :
        t.val = {j,k} := by
      obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp (h v hv t ht)
      rw [ek,mem_insert,mem_singleton] at hr
      have hrk : r = k := hr.resolve_left (by rintro rfl; exact hti hr')
      have hne : j ≠ k := by rintro rfl; exact hvj (by simp [ek])
      exact pairOf t htj (hrk ▸ hr') hne
    exact Subtype.ext ((aux _ hu hui huj).trans (aux _ hw hwi hwj).symm)
  have hya := (hit y hy).resolve_left hy'
  have hzb := (hit z hz).resolve_right hz'
  have sub : S ⊆ {x,y,z} := by
    intro u hu
    simp only [mem_insert,mem_singleton]
    by_cases ha : a ∈ u.val
    · by_cases hb : b ∈ u.val
      · exact Or.inl (Subtype.ext ((pairOf u ha hb hab).trans e.symm))
      · exact Or.inr (Or.inr (unique hy hz hya hy' hz' hzb u hu hb ha))
    · exact Or.inr (Or.inl (unique hz hy hzb hz' hy' hya u hu ha ((hit u hu).resolve_left ha)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by
    have h₂ := card_insert_le y ({z} : Finset (E m))
    simp only [card_singleton] at h₂
    omega))



lemma starSize (S : Finset (E m)) {i : Fin (2*m)} (hi : ∀ x ∈ S, i ∈ x.val) :
    S.card ≤ 2*m-1 := by
  let f := fun x : E m => x.val.erase i
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    have h := congrArg (insert i) he
    simp only [f,insert_erase (hi x hx),insert_erase (hi y hy)] at h
    exact Subtype.ext h
  have sub : S.image f ⊆ (univ.erase i).powersetCard 1 := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    refine mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩
    rw [show f x = x.val.erase i from rfl,card_erase_of_mem (hi x hx),x.property]
  have h := card_le_card sub
  simpa only [card_image_of_injOn inj,card_powersetCard,Nat.choose_one_right,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] using h

lemma noCover (hm : 3 ≤ m) (A : Fin m → Finset (E m))
    (hA : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, meets x y) :
    ∃ x, ∀ i, x ∉ A i := by
  classical
  by_cases hc : ∀ i, ∃ a, ∀ x ∈ A i, a ∈ x.val
  · choose c h using hc
    obtain ⟨x,hx⟩ := leftOut (univ.image c) (by
      have hu : (univ.image c).card ≤ m := card_image_le.trans (by simp)
      omega)
    exact ⟨x,fun i hi => hx _ (h i x hi) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩
  rw [not_forall] at hc
  obtain ⟨i,hi⟩ := hc
  have small := triangle (A i) (hA i) hi
  have hk (j : Fin m) : (A j).card ≤ 2*m-1 := by
    by_cases hs : ∃ a, ∀ x ∈ A j, a ∈ x.val
    · obtain ⟨a,ha⟩ := hs
      exact starSize _ ha
    have := triangle (A j) (hA j) hs
    omega
  have lt : (univ.biUnion A).card < ∑ _ : Fin m, (2*m-1) :=
    lt_of_le_of_lt card_biUnion_le (sum_lt_sum (fun j _ => hk j) ⟨i,mem_univ _,by omega⟩)
  have he : (∑ _ : Fin m, (2*m-1)) = (univ : Finset (E m)).card := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,card_univ]
    unfold E
    rw [Fintype.card_finset_len,Fintype.card_fin,Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [he] at lt
  by_contra! hn
  have sub : (univ : Finset (E m)) ⊆ univ.biUnion A := by
    intro x _
    obtain ⟨i,hi⟩ := hn x
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  exact lt.not_ge (card_le_card sub)
end EvenLine

theorem Conjectures.Vizing.EvenCompleteLineGraphProduct : (by
  classical
  exact ∀ (m : ℕ), 1 ≤ m →
    let V := {S : Finset (Fin (2*m)) // S.card = 2}
    let covers : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} F S => ∀ v : A, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minimum : {A : Type} → SimpleGraph A → ℕ → Prop :=
      fun {A} F a => IsLeast {k : ℕ | ∃ S : Finset A, S.card = k ∧ covers F S} a
    ∀ G : SimpleGraph V,
    (∀ x y, (G.Adj x y ↔ (x ≠ y ∧ ¬ Disjoint x.val y.val))) →
    let clique : Finset V → Prop :=
      fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y
    minimum G m ∧
    (∃ C : Fin (2*m) → Finset V, (∀ i, (C i).Nonempty ∧ clique (C i)) ∧
      (∀ x, (Finset.univ.filter (fun i => x ∈ C i)).card = 2)) ∧
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minimum H h → covers (G.boxProd H) D → m*h ≤ D.card) ∧
    (3 ≤ m → ∀ A : Fin m → Finset V, (∀ i, clique (A i)) → ∃ x, ∀ i, x ∉ A i)) := by
  classical
  intro m hm V covers minimum G adj clique
  have hmin := EvenLine.minimum hm G adj
  let C : Fin (2*m) → Finset V := fun i => univ.filter (fun x : V => i ∈ x.val)
  have member (i : Fin (2*m)) (x : V) : x ∈ C i ↔ i ∈ x.val := by simp [C]
  have hc : ∀ i, (C i).Nonempty ∧ clique (C i) := by
    intro i
    have h : 0 < ((univ : Finset (Fin (2*m))).erase i).card := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    obtain ⟨j,hj⟩ := card_pos.mp h
    refine ⟨⟨EvenLine.edge i j (mem_erase.mp hj).1.symm, (member i _).mpr ?_⟩,?_⟩
    · simp [EvenLine.edge]
    intro x hx y hy hxy
    exact (adj x y).mpr ⟨hxy,not_disjoint_iff.mpr ⟨i,(member _ _).mp hx,(member _ _).mp hy⟩⟩
  have ha (x : V) : (univ.filter fun i => x ∈ C i).card = 2 := by
    have eq : (univ.filter fun i => x ∈ C i) = x.val := by
      ext i
      simp [member]
    rw [eq,x.property]
  refine ⟨hmin, ⟨C,hc,ha⟩,?_,?_⟩
  · let i : Fin (2*m) := ⟨0,by omega⟩
    let _ : Nonempty V := ⟨(hc i).1.choose⟩
    have hp := (Conjectures.Vizing.FractionalCliqueCoverCapacity V G m 2 (2*m)
      C hmin (by decide) hc (by
        intro x
        refine Eq.trans ?_ (ha x)
        exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))).2.2.2.2
    intro W inst H h D hh hd
    have hz := hp W H h D hh hd
    rw [Nat.sub_self,zero_add,mul_assoc] at hz
    omega
  · intro h3 A hA
    apply EvenLine.noCover h3 A
    intro i x hx y hy
    by_cases he : x = y
    · subst y
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < x.val.card by rw [x.property]; decide)
      exact not_disjoint_iff.mpr ⟨u,hu,hu⟩
    exact ((adj _ _).mp (hA i x hx y hy he)).2
