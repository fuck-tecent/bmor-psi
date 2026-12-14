import Mathlib
import Conjectures.Vizing.RelativeTargetLowerBoundByCopying

open Finset

theorem Conjectures.Vizing.LightColumnFibreProjectionTransfer : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) :=
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
        minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card
    let projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) :=
      Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
        (∀ x, f x = v → dom K X x) → dom F (X.image f) v
    ∀ (V U : Type) [Fintype V] [Fintype U] (G : SimpleGraph V) (F : SimpleGraph U)
        (k : ℕ) (f : V → U), 0 < k → minD F Finset.univ k → prodBound F k →
      projects G F f k →
      (∀ X : Finset V, (∀ x, dom G X x) → k ≤ X.card) ∧ prodBound G k) := by
  classical
  intro dom minD prodBound projects V U _ _ G F k f _hk hF hprodF hproj
  constructor
  · intro X hX
    by_contra hlt
    push Not at hlt
    have hdomF : ∀ v ∈ (univ : Finset U), dom F (X.image f) v := fun v _ =>
      hproj.2 X hlt v (fun x _ => hX x)
    have hle : k ≤ (X.image f).card := hF.2 ⟨X.image f, rfl, hdomF⟩
    exact absurd (hle.trans card_image_le) (not_le_of_gt hlt)
  · intro W _ H h D hH hD
    let col : W → Finset V := fun w => univ.filter (fun x => (x, w) ∈ D)
    let B : Finset W := univ.filter (fun w => k ≤ (col w).card)
    let W' := {w : W // w ∉ B}
    let J : SimpleGraph W' := H.induce {w : W | w ∉ B}
    let A : Finset W' := univ.filter (fun w => ¬ dom H B w.1)
    have ex : ∃ l : ℕ, ∃ X : Finset W', X.card = l ∧ ∀ z ∈ A, dom J X z :=
      ⟨_, univ, rfl, fun z _ => ⟨z, mem_univ z, Or.inl rfl⟩⟩
    let a := Nat.find ex
    have ha : minD J A a := ⟨Nat.find_spec ex, fun _ ht => Nat.find_min' ex ht⟩
    have hh_le : h ≤ B.card + a := by
      obtain ⟨X, hX_card, hX_dom⟩ := ha.1
      let S : Finset W := B ∪ X.image Subtype.val
      have hS_dom : ∀ w ∈ (univ : Finset W), dom H S w := by
        intro w _
        by_cases hB : dom H B w
        · obtain ⟨u, hu, hux⟩ := hB
          exact ⟨u, mem_union_left _ hu, hux⟩
        · have hw_notB : w ∉ B := fun hwB => hB ⟨w, hwB, Or.inl rfl⟩
          have hwA : (⟨w, hw_notB⟩ : W') ∈ A := mem_filter.mpr ⟨mem_univ _, hB⟩
          obtain ⟨u, huX, huw⟩ := hX_dom ⟨w, hw_notB⟩ hwA
          refine ⟨u.1, mem_union_right _ (mem_image.mpr ⟨u, huX, rfl⟩), ?_⟩
          rcases huw with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
      have hleS : h ≤ S.card := hH.2 ⟨S, rfl, hS_dom⟩
      calc
        h ≤ S.card := hleS
        _ ≤ B.card + (X.image Subtype.val).card := card_union_le _ _
        _ ≤ B.card + X.card := Nat.add_le_add_left card_image_le _
        _ = B.card + a := by rw [hX_card]
    let D_heavy : Finset (V × W) := D.filter (fun z => z.2 ∈ B)
    let D_light : Finset (V × W) := D.filter (fun z => z.2 ∉ B)
    have hD_split : D.card = D_heavy.card + D_light.card := by
      simpa [D_heavy, D_light] using (card_filter_add_card_filter_not (s := D) (p := fun z => z.2 ∈ B)).symm
    have hheavy : k * B.card ≤ D_heavy.card := by
      have hfib : D_heavy.card = ∑ w ∈ B, (D_heavy.filter (fun z => z.2 = w)).card := by
        rw [sum_card_fiberwise_eq_card_filter D_heavy B Prod.snd,
          filter_true_of_mem (fun z hz => (mem_filter.mp (show z ∈ D.filter (fun p => p.2 ∈ B) from hz)).2)]
      rw [hfib, mul_comm]
      calc
        B.card * k = ∑ _w ∈ B, k := by simp
        _ ≤ ∑ w ∈ B, (col w).card := sum_le_sum fun w hw => (mem_filter.mp hw).2
        _ = ∑ w ∈ B, (D_heavy.filter (fun z => z.2 = w)).card := by
          refine sum_congr rfl fun w hw => ?_
          refine card_bij (fun x _ => (x, w)) ?_ (fun _ _ _ _ he => (Prod.mk.inj he).1) ?_
          · intro x hx
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).2, hw⟩, rfl⟩
          · rintro ⟨x, w'⟩ hz
            have hz1 := mem_filter.mp hz
            have hz2 := mem_filter.mp (show (x, w') ∈ D.filter (fun p => p.2 ∈ B) from hz1.1)
            have hw' : w' = w := hz1.2
            subst hw'
            exact ⟨x, mem_filter.mpr ⟨mem_univ _, hz2.1⟩, rfl⟩
    let P : Finset (U × W') :=
      D_light.attach.image (fun z =>
        (f z.1.1, ⟨z.1.2, (mem_filter.mp (show z.1 ∈ D.filter (fun p => p.2 ∉ B) from z.2)).2⟩))
    have hP_card : P.card ≤ D_light.card := by
      calc
        P.card ≤ D_light.attach.card := card_image_le
        _ = D_light.card := card_attach
    have hP_mem : ∀ (x : V) (w : W'), (x, w.1) ∈ D → (f x, w) ∈ P := by
      intro x w hxw
      have hdl : (x, w.1) ∈ D_light := mem_filter.mpr ⟨hxw, w.2⟩
      exact mem_image.mpr ⟨⟨(x, w.1), hdl⟩, mem_attach _ _, rfl⟩
    have hP_dom : ∀ v : U, ∀ w ∈ A, dom (F.boxProd J) P (v, w) := by
      intro v w hwA
      have hw_not_domB : ¬ dom H B w.1 := (mem_filter.mp hwA).2
      have hcol_lt : (col w.1).card < k := by
        have hnotB : w.1 ∉ B := w.2
        simp only [B, mem_filter, mem_univ, true_and, not_le] at hnotB
        exact hnotB
      by_cases hcov : ∀ x : V, f x = v → dom G (col w.1) x
      · obtain ⟨u, hu_img, huv⟩ := hproj.2 (col w.1) hcol_lt v hcov
        obtain ⟨x, hx_col, rfl⟩ := mem_image.mp hu_img
        have hxw : (x, w.1) ∈ D := (mem_filter.mp hx_col).2
        refine ⟨(f x, w), hP_mem x w hxw, ?_⟩
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hadj, rfl⟩)
      · push Not at hcov
        obtain ⟨x, hfx, hnotdom⟩ := hcov
        obtain ⟨⟨x', w'⟩, hD', hrel⟩ := hD (x, w.1)
        rcases hrel with heq | ⟨hGadj, hw'eq⟩ | ⟨hHadj, hx'eq⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact absurd ⟨x', mem_filter.mpr ⟨mem_univ _, hD'⟩, Or.inl rfl⟩ hnotdom
        · dsimp only at hw'eq
          subst hw'eq
          exact absurd ⟨x', mem_filter.mpr ⟨mem_univ _, hD'⟩, Or.inr hGadj⟩ hnotdom
        · dsimp only at hx'eq
          subst hx'eq
          have hw'_notB : w' ∉ B := fun hw'B => hw_not_domB ⟨w', hw'B, Or.inr hHadj⟩
          let w'' : W' := ⟨w', hw'_notB⟩
          refine ⟨(f x', w''), hP_mem x' w'' hD', ?_⟩
          rw [hfx]
          exact Or.inr (Or.inr ⟨hHadj, rfl⟩)
    have hlight : k * a ≤ D_light.card := by
      have hrel := Conjectures.Vizing.RelativeTargetLowerBoundByCopying U F k hprodF W' J A a P ha hP_dom
      exact hrel.trans hP_card
    calc
      k * h ≤ k * (B.card + a) := Nat.mul_le_mul_left k hh_le
      _ = k * B.card + k * a := Nat.mul_add k B.card a
      _ ≤ D_heavy.card + D_light.card := Nat.add_le_add hheavy hlight
      _ = D.card := hD_split.symm
