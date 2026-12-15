import Mathlib

theorem Conjectures.PrimeCertificates.OrbitCollision : (by
  classical
  exact
    ∀ (F : Type) [Field F] (S : Finset F) (u v A B r : ℕ)
        (f : Fin r → F → F),
      1 ≤ u → 1 ≤ v → (∀ x ∈ S, x ≠ 0) →
      Function.Injective (fun t : Fin (A + 1) × Fin (B + 1) => u ^ t.1.val * v ^ t.2.val) →
      r < (A + 1) * (B + 1) →
      (∀ i ≤ A, ∀ j ≤ B, ∃ c : Fin r, ∀ x ∈ S,
        x ^ (u ^ i * v ^ j) = f c x ∨ x ^ (u ^ i * v ^ j) * f c x = 1) →
      S.card ≤ 2 * u ^ A * v ^ B) := by
  classical
  intro F _ S u v A B r f hu hv hS0 hgrid hrc hcol
  let T := Fin (A + 1) × Fin (B + 1)
  have hcol' : ∀ t : T, ∃ c : Fin r, ∀ x ∈ S,
      x ^ (u ^ t.1.val * v ^ t.2.val) = f c x ∨
        x ^ (u ^ t.1.val * v ^ t.2.val) * f c x = 1 := by
    intro t
    exact hcol t.1.val (by omega) t.2.val (by omega)
  let c : T → Fin r := fun t => Classical.choose (hcol' t)
  have hc : ∀ t : T, ∀ x ∈ S,
      x ^ (u ^ t.1.val * v ^ t.2.val) = f (c t) x ∨
        x ^ (u ^ t.1.val * v ^ t.2.val) * f (c t) x = 1 := by
    intro t x hx
    exact Classical.choose_spec (hcol' t) x hx
  have hnotinj : ¬ Function.Injective c := by
    intro hinj
    have hcard := Fintype.card_le_of_injective c hinj
    simp [T] at hcard
    omega
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨t1, t2, hcc, hne⟩ := hnotinj
  let a := u ^ t1.1.val * v ^ t1.2.val
  let b := u ^ t2.1.val * v ^ t2.2.val
  have hab : a ≠ b := by
    intro h
    exact hne (hgrid h)
  have hmain : ∀ x ∈ S, x ^ (max a b - min a b) = 1 ∨ x ^ (a + b) = 1 := by
    intro x hx
    have hxa := hc t1 x hx
    have hxb := hc t2 x hx
    rw [← hcc] at hxb
    have hx0 : x ≠ 0 := hS0 x hx
    have hpow_eq : ∀ {p q : ℕ}, x ^ p = x ^ q → x ^ (max p q - min p q) = 1 := by
      intro p q hpq
      rcases le_total p q with hle | hle
      · have hsub : q - p + p = q := Nat.sub_add_cancel hle
        have h1 : x ^ (q - p) * x ^ p = x ^ q := by
          rw [← pow_add, hsub]
        rw [max_eq_right hle, min_eq_left hle]
        have h2 : x ^ (q - p) * x ^ p = 1 * x ^ p := by
          rw [h1, ← hpq, one_mul]
        exact mul_right_cancel₀ (pow_ne_zero p hx0) h2
      · have hsub : p - q + q = p := Nat.sub_add_cancel hle
        have h1 : x ^ (p - q) * x ^ q = x ^ p := by
          rw [← pow_add, hsub]
        rw [max_eq_left hle, min_eq_right hle]
        have h2 : x ^ (p - q) * x ^ q = 1 * x ^ q := by
          rw [h1, ← hpq, one_mul]
        exact mul_right_cancel₀ (pow_ne_zero q hx0) h2
    rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb
    · left
      exact hpow_eq (hxa.trans hxb.symm)
    · right
      have h1 : x ^ a * x ^ b = 1 := by
        rw [hxa]
        have h2 : f (c t1) x * x ^ b = 1 := by
          rw [mul_comm]
          exact hxb
        exact h2
      rw [← pow_add] at h1
      exact h1
    · right
      have h1 : x ^ a * x ^ b = 1 := by
        rw [hxb]
        have h2 : x ^ a * f (c t1) x = 1 := hxa
        exact h2
      rw [← pow_add] at h1
      exact h1
    · left
      have hF : f (c t1) x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hxa
        exact one_ne_zero hxa.symm
      have h1 : x ^ a = x ^ b := by
        have h2 : x ^ a * f (c t1) x = x ^ b * f (c t1) x := by
          rw [hxa, hxb]
        exact mul_right_cancel₀ hF h2
      exact hpow_eq h1
  let S1 := S.filter (fun x => x ^ (max a b - min a b) = 1)
  let S2 := S.filter (fun x => x ^ (a + b) = 1)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro x hx
    have h := hmain x hx
    rw [Finset.mem_union]
    rcases h with h | h
    · left; exact Finset.mem_filter.mpr ⟨hx, h⟩
    · right; exact Finset.mem_filter.mpr ⟨hx, h⟩
  have hcard_le : S.card ≤ S1.card + S2.card := by
    calc
      S.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
  have hroot_bound : ∀ (n : ℕ) (R : Finset F), 0 < n →
      (∀ x ∈ R, x ^ n = 1) → R.card ≤ n := by
    intro n R hn hR
    let p : Polynomial F := Polynomial.X ^ n - Polynomial.C 1
    have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
    have hsubroots : R ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      simp [Polynomial.IsRoot, p, hR x hx]
    calc
      R.card ≤ p.roots.toFinset.card := Finset.card_le_card hsubroots
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ n := by
        dsimp [p]
        calc
          (Polynomial.X ^ n - Polynomial.C (1 : F)).natDegree
              ≤ max (Polynomial.X ^ n).natDegree (Polynomial.C (1 : F)).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ = n := by simp
  have hn1 : 0 < max a b - min a b := by omega
  have hn2 : 0 < a + b := by
    have ha1 : 1 ≤ a := by
      dsimp [a]
      have h1 : 1 ≤ u ^ t1.1.val := Nat.one_le_pow _ _ hu
      have h2 : 1 ≤ v ^ t1.2.val := Nat.one_le_pow _ _ hv
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hS1 : S1.card ≤ max a b - min a b := by
    apply hroot_bound (max a b - min a b) S1 hn1
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hS2 : S2.card ≤ a + b := by
    apply hroot_bound (a + b) S2 hn2
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hsum : S.card ≤ 2 * max a b := by
    have hsum_eq : (max a b - min a b) + (a + b) = 2 * max a b := by
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; omega
      · rw [max_eq_left hle, min_eq_right hle]; omega
    omega
  have hmax_bound : max a b ≤ u ^ A * v ^ B := by
    have ha_bound : a ≤ u ^ A * v ^ B := by
      dsimp [a]
      have h1 : u ^ t1.1.val ≤ u ^ A := Nat.pow_le_pow_right hu (by omega)
      have h2 : v ^ t1.2.val ≤ v ^ B := Nat.pow_le_pow_right hv (by omega)
      exact Nat.mul_le_mul h1 h2
    have hb_bound : b ≤ u ^ A * v ^ B := by
      dsimp [b]
      have h1 : u ^ t2.1.val ≤ u ^ A := Nat.pow_le_pow_right hu (by omega)
      have h2 : v ^ t2.2.val ≤ v ^ B := Nat.pow_le_pow_right hv (by omega)
      exact Nat.mul_le_mul h1 h2
    exact max_le ha_bound hb_bound
  calc
    S.card ≤ 2 * max a b := hsum
    _ ≤ 2 * (u ^ A * v ^ B) := Nat.mul_le_mul_left 2 hmax_bound
    _ = 2 * u ^ A * v ^ B := by ring
