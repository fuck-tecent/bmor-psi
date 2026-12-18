import Mathlib

theorem Conjectures.Goldbach.Gs10InteriorFiniteNormal : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x ∈ T, x ∉ F T →
        ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ y ∈ T, H a b y ≤ H a b x) ∧
          (T.card=1 ∨ ∃ y ∈ T, y ≠ x ∧ H a b y=H a b x)) := by
  classical
  intro u H F T x hx hn
  unfold F at hn
  rw [Finset.mem_filter, and_iff_right hx] at hn
  have h := hn
  push Not at h
  obtain ⟨a,b,hab,hs⟩ := h
  by_cases ht : ∃ y ∈ T, y ≠ x ∧ H a b y = H a b x
  · exact ⟨a,b,hab,hs,Or.inr ht⟩
  by_cases he : ∀ y ∈ T, y = x
  · exact ⟨a,b,hab,hs,Or.inl (Finset.card_eq_one.mpr ⟨x,by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨he y,fun e => e.symm ▸ hx⟩⟩)⟩
  push Not at he
  obtain ⟨w,hw,hne⟩ := he
  suffices ∀ a b : ℤ, b ≠ 0 → (∀ y ∈ T, H a b y ≤ H a b x) →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ y ∈ T, H a b y ≤ H a b x) ∧
        (T.card=1 ∨ ∃ y ∈ T, y ≠ x ∧ H a b y=H a b x) by
    by_cases eb : b = 0
    · subst b
      have side (y : ℕ) (hy : y ∈ T) (ne : y ≠ x) : a * y < a * x := by
        simpa [H] using lt_of_le_of_ne (hs y hy) (fun e => ht ⟨y,hy,ne,e⟩)
      let B : ℤ := (T.sum u : ℕ) + (1 : ℤ)
      have bound (y) (hy : y ∈ T) : (u y : ℤ) < B := by
        unfold B; exact_mod_cast Nat.lt_succ_of_le (Finset.single_le_sum (f := u) (fun i _ => Nat.zero_le _) hy)
      apply this (B*a) 1 one_ne_zero
      intro y hy
      by_cases e : y = x
      · subst y; exact le_rfl
      have k := mul_le_mul_of_nonneg_left (show a * (y:ℤ) + 1 ≤ a * x by have := side y hy e; omega) (show (0:ℤ) ≤ B by unfold B; positivity)
      unfold H; linarith [bound y hy]
    exact this a b eb hs
  intro a b eb hs
  by_cases ht : ∃ y ∈ T, y ≠ x ∧ H a b y = H a b x
  · exact ⟨a,b,Or.inr eb,hs,Or.inr ht⟩
  let D := fun y => H a b x - H a b y
  have pos (y) (hy : y ∈ T) (ne : y ≠ x) : 0 < D y :=
    sub_pos.mpr (lt_of_le_of_ne (hs y hy) (fun e => ht ⟨y,hy,ne,e⟩))
  let c : ℤ := if x < w then 1 else -1
  let L := fun y : ℕ => c * ((y : ℤ) - x)
  have lw : 0 < L w := by unfold L c; split <;> simp <;> omega
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image (T.erase x)
    (fun y => (L y : ℚ) / D y) ⟨w,Finset.mem_erase.mpr ⟨hne,hw⟩⟩
  obtain ⟨nz,tz⟩ := Finset.mem_erase.mp hz
  have cross (y) (hy : y ∈ T) : L y * D z ≤ L z * D y := by
    by_cases e : y = x
    · subst y; simp [L,D]
    have q := (div_le_div_iff₀ (show (0:ℚ) < D y by exact_mod_cast pos y hy e)
      (show (0:ℚ) < D z by exact_mod_cast pos z tz nz)).mp
        (hm y (Finset.mem_erase.mpr ⟨e,hy⟩))
    exact_mod_cast q
  have lz := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos lw (pos z tz nz)) (cross w hw))
    (pos w hw hne).le
  refine ⟨L z*a+D z*c,L z*b,Or.inr (mul_ne_zero lz.ne' eb),?_,Or.inr ⟨z,tz,nz,?_⟩⟩
  · intro y hy
    have k := cross y hy
    unfold L D H at k ⊢
    linarith only [k]
  · unfold L D H; ring
