import Conjectures.Vizing.RedundantCenterRowReplacement
import Mathlib.Tactic

open Finset

section
private theorem cap_packs {V : Type} [Fintype V] (G : SimpleGraph V) (N : V → Finset V)
    (hn : ∀ g x, x ∈ N g ↔ x = g ∨ G.Adj x g) (P A M R : Finset V)
    (hr : ∀ g ∈ R, ∀ x ∈ R, g ≠ x → Disjoint (N g) (N x))
    (ha : A ⊆ M) (hd : ∀ g ∈ R, g ∉ A) (he : ∀ g ∈ R, ∀ x ∈ M, ¬ G.Adj g x) :
    (by
      classical
      exact ((P ∩ A).card + (P ∩ R).card + ((P.biUnion N \ P) ∩ R).card ≤ P.card) ∧
        ((P ∩ M).card + ((P.biUnion N \ P) ∩ R).card ≤ P.card)) := by
  classical
  let B := (P.biUnion N \ P) ∩ R
  have sel (g : V) : ∃ x, g ∈ B → x ∈ P ∧ G.Adj g x := by
    by_cases hg : g ∈ B
    · obtain ⟨h,hout⟩ := mem_sdiff.mp (mem_inter.mp hg).1
      obtain ⟨x,hx,hadj⟩ := mem_biUnion.mp h
      exact ⟨x,fun _ => ⟨hx,(hn x g |>.mp hadj).resolve_left (fun e => hout (e ▸ hx))⟩⟩
    · exact ⟨g,fun h => (hg h).elim⟩
  choose f hf using sel
  have hR {g : V} (hg : g ∈ B) : g ∈ R := (mem_inter.mp hg).2
  have hN {g : V} (hg : g ∈ B) : f g ∈ N g := (hn _ _).mpr (Or.inr (hf g hg).2.symm)
  have bound (S : Finset V) (hs : S ⊆ P) (ho : ∀ g ∈ B, f g ∉ S) :
      S.card + B.card ≤ P.card := by
    have hc : B.card ≤ (P \ S).card := by
      refine card_le_card_of_injOn f (fun g hg => mem_sdiff.mpr ⟨(hf g hg).1,ho g hg⟩) ?_
      intro g hg x hx hfx
      by_contra hne
      exact disjoint_left.mp (hr g (hR hg) x (hR hx) hne) (hN hg) (hfx.symm ▸ hN hx)
    exact (Nat.add_le_add_left hc S.card).trans_eq
      ((Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card hs))
  have hm (g : V) (hg : g ∈ B) : f g ∉ M := fun h => he g (hR hg) _ h (hf g hg).2
  have dis : Disjoint (P ∩ A) (P ∩ R) :=
    disjoint_left.mpr fun g h h' => hd g (mem_inter.mp h').2 (mem_inter.mp h).2
  rw [← card_union_of_disjoint dis]
  refine ⟨bound _ (union_subset (inter_subset_left) (inter_subset_left)) ?_,
    bound _ inter_subset_left (fun g hg h => hm g hg (mem_inter.mp h).2)⟩
  intro g hg h
  rcases mem_union.mp h with h|h
  · exact hm g hg (ha (mem_inter.mp h).2)
  · exact disjoint_left.mp (hr g (hR hg) _ (mem_inter.mp h).2 (hf g hg).2.ne)
      (hN hg) ((hn _ _).mpr (Or.inl rfl))
end

section
open scoped Classical

private theorem cap_costs {W : Type} [Fintype W] (Q : Finset W) (N : W → Finset W)
    (hn : ∀ h, h ∈ N h)
    (hQ : ∀ h ∈ Q, ∀ j ∈ Q, h ≠ j → Disjoint (N h) (N j))
    (T C : Finset W) (hC : C ⊆ Q \ T)
    (hh : ∀ h ∈ C, ∃ j ∈ N h, j ∈ T)
    (m c i : ℝ) (hi : m+c ≤ i) : (by
      classical
      exact
        let B := Q.biUnion N \ Q
        let Z := univ \ Q.biUnion N
        let b := ((T ∩ B).card : ℝ)
        let a := ((T ∩ Q).card : ℝ)
        let z := ((T ∩ Z).card : ℝ)
        (C.card : ℝ) ≤ b ∧ b + 2*z - ((T.card:ℝ)-a-m + (z-c)) ≤ i) := by
  classical
  intro B Z b a z
  constructor
  · -- A witness in T for a selected center belongs to its own shell.
    have hc {h} (hmem : h ∈ C) := mem_sdiff.mp (hC hmem)
    have hit (h : C) : ∃ j : ↥(T ∩ B), (j : W) ∈ N h := by
      obtain ⟨j, hj, ht⟩ := hh h h.property
      have hjQ : j ∉ Q := by
        intro hq
        have hne : (h : W) ≠ j := fun e => (hc h.property).2 (e.symm ▸ ht)
        exact disjoint_left.mp (hQ h (hc h.property).1 j hq hne) hj (hn j)
      exact ⟨⟨j, mem_inter.mpr ⟨ht, mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨h, (hc h.property).1, hj⟩, hjQ⟩⟩⟩, hj⟩
    choose f hf using hit
    have inj : Function.Injective f := by
      intro h j e
      apply Subtype.ext
      by_contra hne
      have hj := hf j
      rw [← e] at hj
      exact disjoint_left.mp (hQ h (hc h.property).1 j (hc j.property).1 hne) (hf h) hj
    exact Nat.cast_le.mpr (card_le_card_of_injective inj)
  · -- First split off Z, then separate Q from the shell B.
    let U := Q.biUnion N
    have hZ : T \ U = T ∩ Z := by ext; simp [Z, U]
    have hB : (T ∩ U) \ Q = T ∩ B := by ext; simp [U, B, and_assoc]
    have hA : (T ∩ U) ∩ Q = T ∩ Q := by
      ext h
      simp only [mem_inter]
      exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e =>
        ⟨⟨e.1, mem_biUnion.mpr ⟨h, e.2, hn h⟩⟩, e.2⟩⟩
    have hcard : a + b + z = (T.card : ℝ) := by
      dsimp only [a, b, z]
      rw [← hA, ← hB, ← hZ, ← Nat.cast_add, card_inter_add_card_sdiff,
        ← Nat.cast_add, card_inter_add_card_sdiff]
    linarith only [hcard, hi]
end

section
open scoped Classical

private theorem cap_flip {V W : Type} (P : Finset V) (Q : Finset W) (A : W → Finset V) :
    (∑ g ∈ P, ((Q.filter fun h => g ∈ A h).card:ℝ)) =
    ∑ h ∈ Q, ((P ∩ A h).card:ℝ) := by
  have h (g : V) : ((Q.filter fun h => g ∈ A h).card:ℝ) =
      ∑ j ∈ Q, if g ∈ A j then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : P.filter (fun g => g ∈ A j) = P ∩ A j := by ext; simp
  rw [he]

private theorem cap_double {V W : Type} (P : Finset V) (Q : Finset W)
    (A : W → Finset V) (T : V → Finset W)
    (ht : ∀ g h, h ∈ T g ↔ g ∈ A h) :
    (∑ g ∈ P, ((T g ∩ Q).card:ℝ)) = ∑ h ∈ Q, ((P ∩ A h).card:ℝ) := by
  rw [← cap_flip]
  refine sum_congr rfl fun g _ => ?_
  have he : T g ∩ Q = Q.filter (fun h => g ∈ A h) := by
    ext h
    simp only [mem_inter,mem_filter,ht,and_comm]
  rw [he]

private theorem cap_project {V W : Type} (P : Finset V) (Y : Finset W) (A : W → Finset V) :
    (∑ j ∈ Y, ((P ∩ A j).card:ℝ)) -
      ((∑ j ∈ Y, ((A j).card:ℝ)) - ((Y.biUnion A).card:ℝ)) ≤
    ((P ∩ Y.biUnion A).card:ℝ) := by
  have hd (S : Finset V) :
      (S.card:ℝ) - ((P ∩ S).card:ℝ) = ((S \ P).card:ℝ) := by
    rw [inter_comm,sub_eq_iff_eq_add]
    exact_mod_cast (card_sdiff_add_card_inter S P).symm
  have he : (Y.biUnion A) \ P = Y.biUnion (fun j => A j \ P) := by
    ext g
    simp only [mem_biUnion,mem_sdiff]
    grind
  have h : ((Y.biUnion A).card:ℝ) - ((P ∩ Y.biUnion A).card:ℝ) ≤
      (∑ j ∈ Y, ((A j).card:ℝ)) - ∑ j ∈ Y, ((P ∩ A j).card:ℝ) := by
    rw [← sum_sub_distrib]
    simp_rw [hd]
    rw [he]
    exact_mod_cast card_biUnion_le
  linarith

private theorem cap_shell {V W : Type} (P : Finset V) (Q : Finset W)
    (A : W → Finset V) (T : V → Finset W) (N : W → Finset W)
    (ht : ∀ g h, h ∈ T g ↔ g ∈ A h)
    (hn : ∀ h, h ∈ N h) (hd : ∀ h ∈ Q, ∀ j ∈ Q, h ≠ j → Disjoint (N h) (N j)) :
    (∑ g ∈ P, ((T g ∩ Q).card:ℝ)) +
    (∑ g ∈ P, ((T g ∩ (Q.biUnion N \ Q)).card:ℝ)) =
      ∑ h ∈ Q, ∑ j ∈ N h, ((P ∩ A j).card:ℝ) := by
  have hq : Q ⊆ Q.biUnion N := fun j hj => mem_biUnion.mpr ⟨j,hj,hn j⟩
  rw [cap_double P Q A T ht,cap_double P _ A T ht,
    ← sum_biUnion (s:=Q) (t:=N) (f:=fun j => ((P ∩ A j).card:ℝ)) hd, add_comm, sum_sdiff hq]
end

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem Conjectures.Vizing.ExclusiveCellsAndCenterCapacity : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ Q : Finset W,
    let B := Q.biUnion NH \ Q
    let Z := Finset.univ \ Q.biUnion NH
    ∀ (I : Finset W) (π : W → Finset W),
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Z} I.card →
    I.biUnion π = Z → (∀ i ∈ I, π i ⊆ NH i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) →
    let Δ := (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)
    let X := fun i : W => (π i).biUnion A
    let F := fun i : W => Finset.univ \ (X i).biUnion NG
    let m := fun g : V => ((I.filter (fun i => g ∈ F i)).card : ℝ)
    let c := fun g : V => ((I.filter (fun i => g ∈ X i)).card : ℝ)
    let a := fun g : V => ((T g ∩ Q).card : ℝ)
    let b := fun g : V => ((T g ∩ B).card : ℝ)
    let z := fun g : V => ((T g ∩ Z).card : ℝ)
    let K := fun g : V => y g - a g - m g
    let L := fun g : V => z g - c g
    packH Q → Q.card = v →
    ∀ P : Finset V, packG P → P.card = u →
    let B' := P.biUnion NG \ P
    let Z' := Finset.univ \ P.biUnion NG
    let b₀ := fun h : W => ∑ j ∈ (NH h).erase h, x j
    let ξ := fun h : W => (∑ j ∈ NH h, x j) - (((NH h).biUnion A).card : ℝ)
    ∀ R : W → Finset V,
    (∀ h ∈ Q, R h ⊆ U h ∧ packG (R h) ∧
      (∀ g ∈ R h, (∀ g' : V, G.Adj g g' → Disjoint (T g') (NH h)) ∧ covH (T g) (NH h))) →
    let f := fun g : V => ((Q.filter (fun h => g ∈ R h)).card : ℝ)
    let pp := ∑ g ∈ P, a g
    let pb := ∑ g ∈ P, b g
    let cap := (u : ℝ) * (v : ℝ)
    (∀ g, max 0 (f g - Δ) ≤ min (f g) (K g) ∧ f g ≤ b g) ∧
    pp + (∑ g ∈ P, f g) + (∑ g ∈ B', f g) ≤ cap ∧
    pp + pb - (∑ h ∈ Q, ξ h) + (∑ g ∈ B', f g) ≤ cap ∧
    pb + 2 * (∑ g ∈ P, z g) - (∑ g ∈ P, (K g + L g)) ≤
      (u : ℝ) * (I.card : ℝ)) := by
  classical
  intro V W _ _ _ _ G H D dom NG NH covG covH packG packH k l u v hk hl hu hv
    n M d p q t A T x y U E J Est Sst Q B Z I π opt hz hs hd Δ X F m c a b z K L
    hQ hvq P _ hup Pout Zout b0 ξ R hR f pp pb cap
  have hN : ∀ g x, x ∈ NG g ↔ x = g ∨ G.Adj x g := by
    intro g x
    simp only [NG,mem_filter,mem_univ,true_and]
  have hH (h : W) : h ∈ NH h := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have hT (g : V) (h : W) : h ∈ T g ↔ g ∈ A h := by simp [T,A]
  have hmiss (h : W) (hh : h ∈ Q) (g : V) (hg : g ∈ R h) : g ∉ A h := by
    intro hga
    have hm := (hR h hh).1 hg
    exact (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨g,hga,(hN g g).mpr (.inl rfl)⟩)
  have hmain (g : V) :
      (max 0 (f g - Δ) ≤ min (f g) (K g) ∧ f g ≤ b g) ∧
        b g + 2*z g - (K g + L g) ≤ (I.card:ℝ) := by
    have hrow := Conjectures.Vizing.RedundantCenterRowReplacement V W G H D dom
      k l u v hk hl hu hv Q I π opt hz hs hd g
    let C := Q.filter fun h => g ∈ R h
    have hc : C ⊆ Q \ T g := by
      intro h hh
      obtain ⟨h1,h2⟩ := mem_filter.mp hh
      exact mem_sdiff.mpr ⟨h1,fun hm => hmiss h h1 g h2 ((hT g h).mp hm)⟩
    have hcov (h : W) (hh : h ∈ C) : covH (T g) (NH h) :=
      (hR h (mem_filter.mp hh).1).2.2 g (mem_filter.mp hh).2 |>.2
    have hex (h : W) (hh : h ∈ C) : ∃ j ∈ NH h, j ∈ T g := by
      obtain ⟨j,hj,hj'⟩ := hcov h hh h (hH h)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩,hj⟩
    have hu' := hrow.2.2.2 C hc hcov
    have hmax : max 0 (f g - Δ) ≤ f g := by
      have hn : 0 ≤ Δ := by
        have hZ : covH I Z := by
          intro w hw
          obtain ⟨i,hi,hw'⟩ := mem_biUnion.mp (show w ∈ I.biUnion π by rwa [hz])
          exact ⟨i,hi,((mem_filter.mp (hs i hi hw')).2).imp Eq.symm SimpleGraph.Adj.symm⟩
        have hall : covH (Q ∪ I) univ := by
          intro w _
          by_cases hw : w ∈ Q.biUnion NH
          · obtain ⟨i,hi,hw'⟩ := mem_biUnion.mp hw
            exact ⟨i,mem_union_left _ hi,((mem_filter.mp hw').2).imp Eq.symm SimpleGraph.Adj.symm⟩
          · obtain ⟨i,hi,hw'⟩ := hZ w (mem_sdiff.mpr ⟨mem_univ _,hw⟩)
            exact ⟨i,mem_union_right _ hi,hw'⟩
        have hh : l ≤ Q.card + I.card :=
          (hl.2 ⟨Q ∪ I,rfl,hall⟩).trans (card_union_le Q I)
        exact sub_nonneg.mpr (by exact_mod_cast hh)
      exact max_le (Nat.cast_nonneg _) (sub_le_self _ hn)
    have hc' := cap_costs Q NH hH hQ (T g) C hc hex (m g) (c g) I.card hrow.1
    exact ⟨⟨le_min hmax hu',hc'.1⟩,hc'.2⟩
  let Y := fun h => (NH h).biUnion A
  have hpoint (h : W) (hh : h ∈ Q) :
      (((P ∩ A h).card:ℝ) + ((P ∩ R h).card:ℝ) + ((Pout ∩ R h).card:ℝ) ≤ (P.card:ℝ)) ∧
      ((∑ j ∈ NH h, ((P ∩ A j).card:ℝ)) - ξ h + ((Pout ∩ R h).card:ℝ) ≤ (P.card:ℝ)) := by
    have hsub : A h ⊆ Y h := fun g hg => mem_biUnion.mpr ⟨h,hH h,hg⟩
    have hsep : ∀ g ∈ R h, ∀ j ∈ Y h, ¬ G.Adj g j := by
      intro g hg j hj hed
      obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
      exact disjoint_left.mp (((hR h hh).2.2 g hg).1 j hed) ((hT j i).mpr hij) hi
    have ht := cap_packs G NG hN P (A h) (Y h) (R h) (hR h hh).2.1 hsub
      (hmiss h hh) hsep
    have ht' : ((P ∩ Y h).card:ℝ) + ((Pout ∩ R h).card:ℝ) ≤ (P.card:ℝ) := by
      exact_mod_cast ht.2
    have hp : (∑ j ∈ NH h, ((P ∩ A j).card:ℝ)) - ξ h ≤ ((P ∩ Y h).card:ℝ) :=
      cap_project P (NH h) A
    exact ⟨by exact_mod_cast ht.1,(add_le_add_left hp _).trans ht'⟩
  have hu' : (∑ _h ∈ Q, (P.card:ℝ)) = cap := by
    rw [sum_const,nsmul_eq_mul,hvq,hup,mul_comm]
  refine ⟨fun g => (hmain g).1,?_,?_,?_⟩
  · have ht := sum_le_sum (s:=Q) (fun h hh => (hpoint h hh).1)
    rw [sum_add_distrib,sum_add_distrib,hu',← cap_flip P Q R,← cap_flip Pout Q R,
      ← cap_double P Q A T hT] at ht
    exact ht
  · have ht := sum_le_sum (s:=Q) (fun h hh => (hpoint h hh).2)
    rw [sum_add_distrib,sum_sub_distrib,hu',← cap_flip Pout Q R,
      ← cap_shell P Q A T NH hT hH hQ] at ht
    exact ht
  · have ht := sum_le_sum (s:=P) (fun g _ => (hmain g).2)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hup] at ht
    exact ht
