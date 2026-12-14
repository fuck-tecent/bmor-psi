import Mathlib

theorem Conjectures.Erdos.MerelTorsionExactImage : (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (a b : ℕ),
  let T := {x : G | IsOfFinAddOrder x}
  (T ∩ (f.ker : Set G)).encard ≤ (a : ENat) →
  (f '' T).encard ≤ (b : ENat) →
  T.encard ≤ ((a*b : ℕ) : ENat)) := by
  intro G H _ _ f a b T hK hI
  have hrep : ∀ y : H, ∃ x : G, y ∈ f '' T → (x ∈ T ∧ f x = y) := by
    intro y
    by_cases hy : y ∈ f '' T
    · obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose r hr using hrep
  obtain ⟨φ, hφ⟩ : ∃ φ : G → G × H, ∀ x, φ x = (x - r (f x), f x) := ⟨_, fun _ => rfl⟩
  have hmaps : Set.MapsTo φ T ((T ∩ (f.ker : Set G)) ×ˢ (f '' T)) := by
    intro x hx
    have hfx : f x ∈ f '' T := Set.mem_image_of_mem f hx
    rw [hφ]
    refine Set.mk_mem_prod (Set.mem_inter ?_ ?_) hfx
    · have hx' : IsOfFinAddOrder x := hx
      have hy' : IsOfFinAddOrder (r (f x)) := (hr _ hfx).1
      show IsOfFinAddOrder (x - r (f x))
      first
        | exact hx'.sub hy'
        | (rw [sub_eq_add_neg]; exact hx'.add hy'.neg)
        | exact (AddCommGroup.mem_torsion G _).mp
            (sub_mem ((AddCommGroup.mem_torsion G _).mpr hx') ((AddCommGroup.mem_torsion G _).mpr hy'))
    · show x - r (f x) ∈ f.ker
      rw [AddMonoidHom.mem_ker, map_sub, (hr _ hfx).2, sub_self]
  have hinj : Set.InjOn φ T := by
    intro x _ x' _ h
    rw [hφ, hφ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    first
      | exact sub_right_cancel h1
      | exact sub_left_injective h1
      | (have h3 := congrArg (· + r (f x')) h1; simpa using h3)
  calc T.encard ≤ ((T ∩ (f.ker : Set G)) ×ˢ (f '' T)).encard :=
        Set.encard_le_encard_of_injOn hmaps hinj
    _ = (T ∩ (f.ker : Set G)).encard * (f '' T).encard := by
        first
          | exact Set.encard_prod
          | exact Set.encard_prod _ _
          | rw [Set.encard_prod]
    _ ≤ (a : ENat) * (b : ENat) := by
        first
          | exact mul_le_mul' hK hI
          | gcongr
    _ = ((a*b : ℕ) : ENat) := by rw [Nat.cast_mul]
