import Mathlib

theorem Conjectures.Goldbach.Gs03MissingRotationsTransfer : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let R := fun a : ℕ => fun i : ℕ => (i+a) % d
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      ∀ X : Finset ℕ, X ⊆ I → 3 ≤ (F X).card →
        ∀ D : Finset ℕ, D ⊆ I → (I \ D).card ≤ 2 →
          ∀ j ∈ I, ∃ a ∈ D, j ∈ F (X.image (R a))) := by
  classical
  intro d hd I J R F X hX hF D _ hD j hj
  have pos : 0 < d := by omega
  have bound (a i : ℕ) : R a i ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have inj (a : ℕ) {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I)
      (e : R a x = R a y) : x = y :=
    (Nat.ModEq.add_right_cancel' a (show x + a ≡ y + a [MOD d] from e)).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have rot (a : ℕ) (B : Finset ℕ) (h : Relation.ReflTransGen J X B) :
      B ⊆ I ∧ Relation.ReflTransGen J (X.image (R a)) (B.image (R a)) := by
    have comm (x s : ℕ) : (R a x + s) % d = R a ((x+s) % d) := by
      simp only [R, Nat.mod_add_mod, Nat.add_right_comm x a s]
    have er (A : Finset ℕ) (ha : A ⊆ I) (x : ℕ) (hx : x ∈ I) :
        (A.erase x).image (R a) = (A.image (R a)).erase (R a x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
        exact ⟨fun e => hu (inj a (ha hm) hx e), u, hm, rfl⟩
      · rintro ⟨hne, u, hu, rfl⟩
        exact ⟨u, ⟨fun e => hne (congrArg (R a) e), hu⟩, rfl⟩
    induction h with
    | refl => exact ⟨hX, .refl⟩
    | @tail A B _ step ih =>
      obtain ⟨ha, path⟩ := ih
      obtain ⟨i, hi, s, hs, h1, h2, h3, rfl⟩ := step
      let k := (i+s) % d
      let z := (k+s) % d
      have hk : k ∈ I := ha h2
      have hz : z ∈ I := bound s k
      refine ⟨Finset.insert_subset hz ((Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans ha)), path.tail ?_⟩
      refine ⟨R a i, bound _ _, s, hs, ?_⟩
      dsimp only
      rw [comm i s, comm k s]
      refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_, ?_⟩
      · intro hm
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
        exact h3 ((inj a (ha hu) hz he) ▸ hu : z ∈ A)
      · rw [Finset.image_insert, er _ ((Finset.erase_subset _ _).trans ha) k hk,
          er A ha i hi]
  let f := fun i => (d+j-i) % d
  have hit (i : ℕ) (hi : i ∈ I) : R (f i) i = j := by
    have hi' := Finset.mem_range.mp hi
    dsimp [R, f]
    rw [Nat.add_mod_mod, show i + (d+j-i) = j+d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  by_contra! hn
  have sub : (F X).image f ⊆ I \ D := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, path⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos), fun hm =>
      hn _ hm (Finset.mem_filter.mpr ⟨hj, ?_⟩)⟩
    simpa only [Finset.image_singleton, hit i hi] using (rot (f i) _ path).2
  have hf : Set.InjOn f ↑(F X) := by
    intro x hx y hy e
    have hx' := (Finset.mem_filter.mp hx).1
    have hy' := (Finset.mem_filter.mp hy).1
    apply inj (f y) hx' hy'
    rw [← e, hit x hx', e, hit y hy']
  have hc := (Finset.card_le_card sub).trans hD
  rw [Finset.card_image_iff.mpr hf] at hc
  omega
