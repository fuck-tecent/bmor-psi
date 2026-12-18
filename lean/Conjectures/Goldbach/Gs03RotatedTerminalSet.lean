import Mathlib

theorem Conjectures.Goldbach.Gs03RotatedTerminalSet : (by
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
      ∀ X : Finset ℕ, X ⊆ I → ∀ a ∈ I, F (X.image (R a)) = (F X).image (R a)) := by
  classical
  intro d hd I J R F X hX a ha
  have pos : 0 < d := by omega
  have inside (b x : ℕ) : R b x ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have inv (b c x : ℕ) (bc : b + c = d) (hx : x ∈ I) : R c (R b x) = x := by
    unfold R
    rw [Nat.mod_add_mod, Nat.add_assoc, bc, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
  have move (b c : ℕ) (bc : b + c = d) (A : Finset ℕ) (hA : A ⊆ I)
      (x : ℕ) (hx : x ∈ F A) : R b x ∈ F (A.image (R b)) := by
    have inj (u v : ℕ) (hu : u ∈ I) (hv : v ∈ I) (e : R b u = R b v) : u = v := by
      simpa only [inv b c u bc hu, inv b c v bc hv] using congrArg (R c) e
    have erase (S : Finset ℕ) (hS : S ⊆ I) (u : ℕ) (hu : u ∈ I) :
        (S.erase u).image (R b) = (S.image (R b)).erase (R b u) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨v, ⟨ne, hv⟩, rfl⟩
        exact ⟨fun e => ne (inj v u (hS hv) hu e), v, hv, rfl⟩
      · rintro ⟨ne, v, hv, rfl⟩
        exact ⟨v, ⟨fun e => ne (congrArg (R b) e), hv⟩, rfl⟩
    have commute (i s : ℕ) : (R b i + s) % d = R b ((i+s) % d) := by
      simp only [R, Nat.mod_add_mod, Nat.add_right_comm i b s]
    have lift (B : Finset ℕ) (p : Relation.ReflTransGen J A B) :
        B ⊆ I ∧ Relation.ReflTransGen J (A.image (R b)) (B.image (R b)) := by
      induction p with
      | refl => exact ⟨hA, .refl⟩
      | @tail S T _ step ih =>
        obtain ⟨i, hi, s, hs, h1, h2, h3, rfl⟩ := step
        have hj := inside s i
        have hz := inside s (R s i)
        have sub : S.erase i ⊆ I := (Finset.erase_subset _ _).trans ih.1
        refine ⟨Finset.insert_subset hz ((Finset.erase_subset _ _).trans sub), ih.2.tail ?_⟩
        refine ⟨R b i, inside b i, s, hs, ?_⟩
        dsimp only
        rw [commute, commute]
        refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_, ?_⟩
        · intro h
          obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h
          apply h3
          change R s (R s i) ∈ S
          rw [← inj _ _ (ih.1 hv) hz e]
          exact hv
        · rw [Finset.image_insert, erase _ sub _ hj, erase _ ih.1 _ hi]
    refine Finset.mem_filter.mpr ⟨inside b x, ?_⟩
    simpa only [Finset.image_singleton] using (lift {x} (Finset.mem_filter.mp hx).2).2
  have ha' := Finset.mem_range.mp ha
  have eq : a + (d-a) = d := by omega
  apply Finset.Subset.antisymm
  · intro y hy
    have sub : X.image (R a) ⊆ I := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact inside a u
    have back : (X.image (R a)).image (R (d-a)) = X := by
      rw [Finset.image_image]
      exact Finset.image_congr (g := id) (fun u hu => inv _ _ u eq (hX hu)) |>.trans
        Finset.image_id
    have rev : d-a + a = d := by omega
    have h := move _ _ rev _ sub y hy
    rw [back] at h
    exact Finset.mem_image.mpr ⟨_, h, inv _ _ y rev (Finset.mem_filter.mp hy).1⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact move _ _ eq _ hX x hx
