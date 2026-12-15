import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Push

theorem Conjectures.PerfectFactorsSixtyFour.ResidualDisplacementBound : (by
    classical
    exact ∀ (G V : Type) [AddCommGroup G] (e : G → V) (r : ℕ)
      (H : V → V) (R : Fin r → V → V) (M : G → V → V),
      Function.Injective e →
      (∃ z : V, ∀ u : G, e u ≠ z) →
      0 < r →
      Function.Involutive H →
      (∀ a, Function.Involutive (R a)) →
      (∀ s, Function.Involutive (M s)) →
      (∀ u v : G, u ≠ v →
        H (e u) = e v ∨ (∃ a, R a (e u) = e v) ∨ M (u + v) (e u) = e v) →
      (let conn := fun (A B : V → V) =>
         ∀ c : V → Bool, (∀ x, c (A x) = c x) → (∀ x, c (B x) = c x) →
           ∀ x y, c x = c y
       (∀ s, conn H (M s)) →
       (∃ a, conn H (R a)) →
       ∀ (d : G) (T : Finset G), d + d ≠ 0 →
         (∀ u ∈ T, H (e u) = e (u + d)) → T.card ≤ 2 * r)) := by
  classical
  intro G V _ e r H R M inj hmiss _ hH hR hM cover conn cm cr d T hd edges
  obtain ⟨z,hz⟩ := hmiss
  obtain ⟨a,ca⟩ := cr
  by_cases ht : T.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  have flip {F : V → V} (hf : Function.Involutive F) {x y} (he : F x = y) : F y = x :=
    he ▸ hf x
  have escape (P : V → Prop) (f : V → V) (hi : Function.Involutive f) (hc : conn H f)
      (hx : ∃ x, P x) (ho : ¬ P z) (hcl : ∀ x, P x → P (H x)) :
      ∃ x, P x ∧ ¬ P (f x) := by
    by_contra! hn
    have eq (F : V → V) (hf : Function.Involutive F) (he : ∀ x, P x → P (F x)) :
        ∀ x, decide (P (F x)) = decide (P x) := by
      intro x
      have heq : P (F x) ↔ P x := ⟨fun h => (hf x) ▸ he _ h, he x⟩
      simp only [heq]
    obtain ⟨u,hu⟩ := hx
    have he := hc (fun x => decide (P x)) (eq H hH hcl) (eq f hi hn) u z
    simp [hu,ho] at he
  have back (v) (hv : v ∈ T) : H (e (v+d)) = e v := flip hH (edges v hv)
  have apart (x y) (hx : x ∈ T) (hy : y ∈ T) : x ≠ y+d := by
    rintro rfl
    have hg := inj ((edges (y+d) hx).symm.trans (back y hy))
    apply hd
    apply add_left_cancel (a := y)
    rw [← add_assoc,hg,add_zero]
  let P := fun x : V => ∃ v ∈ T, x = e v ∨ x = e (v+d)
  obtain ⟨t,ht⟩ := ht
  obtain ⟨w,⟨u,hu,hw⟩,hout⟩ := escape P (R a) (hR a) ca
    ⟨e t,t,ht,Or.inl rfl⟩ (by rintro ⟨v,_,h|h⟩ <;> exact hz _ h.symm)
    (by
      rintro _ ⟨v,hv,rfl|rfl⟩
      · exact ⟨v,hv,Or.inr (edges v hv)⟩
      · exact ⟨v,hv,Or.inl (back v hv)⟩)
  have cross (v : G) (hv : v ∈ T) (hne : v ≠ u) :
      (∃ i, R i (e u) = e (v+d)) ∨ (∃ i, R i (e (u+d)) = e v) := by
    rcases cover u (v+d) (apart u v hu hv) with hh | hh | m1
    · exact False.elim (hne (add_right_cancel (inj ((edges u hu).symm.trans hh))).symm)
    · exact Or.inl hh
    rcases cover (u+d) v (apart v u hv hu).symm with hh | hh | m2
    · exact False.elim (hne (inj ((back u hu).symm.trans hh)).symm)
    · exact Or.inr hh
    rw [add_right_comm u d v, add_assoc] at m2
    let Q := fun x => x = e u ∨ x = e (u+d) ∨ x = e v ∨ x = e (v+d)
    obtain ⟨x,hx,hout'⟩ := escape Q _ (hM _) (cm (u+(v+d))) ⟨_,Or.inl rfl⟩
      (by rintro (h|h|h|h) <;> exact hz _ h.symm)
      (by
        rintro _ (rfl|rfl|rfl|rfl)
        · exact Or.inr (Or.inl (edges u hu))
        · exact Or.inl (back u hu)
        · exact Or.inr (Or.inr (Or.inr (edges v hv)))
        · exact Or.inr (Or.inr (Or.inl (back v hv))))
    apply False.elim
    apply hout'
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inr m1))
    · exact Or.inr (Or.inr (Or.inl m2))
    · exact Or.inr (Or.inl (flip (hM _) m2))
    · exact Or.inl (flip (hM _) m1)
  let f := fun p : Bool × Fin r => R p.2 (if p.1 then e (u+d) else e u)
  let g := fun (p : Bool × Fin r) (v : G) => if p.1 then e v else e (v+d)
  have mem (p) (v : ↥T) : P (g p v) := by
    refine ⟨v,v.property,?_⟩
    unfold g
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have choices (v : ↥T) : ∃ p, (v.val = u ∧ ¬ P (f p)) ∨ f p = g p v := by
    by_cases he : v.val = u
    · rcases hw with rfl|rfl
      · exact ⟨(false,a), Or.inl ⟨he,hout⟩⟩
      · exact ⟨(true,a), Or.inl ⟨he,hout⟩⟩
    rcases cross v v.property he with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨(false,i),Or.inr hi⟩
    · exact ⟨(true,i),Or.inr hi⟩
  let b := fun v => (choices v).choose
  have bi : Function.Injective b := by
    intro v w eq
    have hh : (v.val = u ∧ ¬ P (f (b w))) ∨ f (b w) = g (b w) v :=
      eq ▸ (choices v).choose_spec
    have hw' : (w.val = u ∧ ¬ P (f (b w))) ∨ f (b w) = g (b w) w := (choices w).choose_spec
    apply Subtype.ext
    rcases hh with ⟨h,h'⟩|h <;> rcases hw' with ⟨k,k'⟩|k
    · exact h.trans k.symm
    · exact False.elim (h' (k.symm ▸ mem _ w))
    · exact False.elim (k' (h.symm ▸ mem _ v))
    · have he := h.symm.trans k
      unfold g at he
      split at he
      · exact inj he
      · exact add_right_cancel (inj he)
  simpa using Fintype.card_le_of_injective b bi
