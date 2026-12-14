import Mathlib

theorem Conjectures.PlanarJacobian.AuditOrevkovDegreeTen : (by
  classical
  exact
    ∀ N P Q : ℕ, N ≤ 10 →
    ((∃ h l j m i b t R k D B s : ℕ,
      0 < h ∧ 0 < l ∧ 0 < j ∧ 0 < m ∧ 0 < i ∧ 0 < b ∧ 0 < t ∧
      2 ≤ R ∧ 0 < k ∧ 0 < D ∧ 2 ≤ i*D ∧ 2 ≤ B ∧ 0 < s ∧
      let n := l*(j+1)
      let x := h+n
      let r := x*m*i*b
      r*R = i*(1+k*D) ∧ r+k < r*R ∧ t*(r+k) = l*(1+j*B) ∧
      x*s+t = l*D*B ∧ N = t*m*b*r*R ∧
      P = m*i*D*b*B*(n+2*h) ∧ Q = m*R*b*B*(n+2*h)) ↔
      (N,P,Q) = (9,64,48) ∨ (N,P,Q) = (10,108,24) ∨ (N,P,Q) = (10,168,112))) := by
  classical
  intro N P Q hNle
  constructor
  · intro ⟨h, l, j, m, i, b, t, R, k, D, B, s,
      hh, hl, hj, hm, hi, hb, ht, hR, hk, hD, hiD, hB, hs,
      h1, h2, h3, h4, hN, hP, hQ⟩
    have hn : 2 ≤ l * (j + 1) := Nat.mul_le_mul hl (show 2 ≤ j + 1 by omega)
    have hx : 3 ≤ h + l * (j + 1) := by omega
    have hr_ge : h + l * (j + 1) ≤ (h + l * (j + 1)) * m * i * b := by
      have hmi : h + l * (j + 1) ≤ (h + l * (j + 1)) * m := Nat.le_mul_of_pos_right _ hm
      have hmii : (h + l * (j + 1)) * m ≤ (h + l * (j + 1)) * m * i := Nat.le_mul_of_pos_right _ hi
      have hmiib : (h + l * (j + 1)) * m * i ≤ (h + l * (j + 1)) * m * i * b := Nat.le_mul_of_pos_right _ hb
      omega
    have hr3 : 3 ≤ (h + l * (j + 1)) * m * i * b := Nat.le_trans hx hr_ge
    have hrR : 6 ≤ ((h + l * (j + 1)) * m * i * b) * R := Nat.mul_le_mul hr3 hR
    have htmb_le : t * m * b * 6 ≤ 10 := by
      have hle : t * m * b * 6 ≤ t * m * b * (((h + l * (j + 1)) * m * i * b) * R) :=
        Nat.mul_le_mul_left _ hrR
      have hassoc : t * m * b * (((h + l * (j + 1)) * m * i * b) * R) =
          t * m * b * ((h + l * (j + 1)) * m * i * b) * R := by ac_rfl
      omega
    have ht1 : t = 1 := by
      have h1_le : t * 1 * 1 * 6 ≤ t * m * b * 6 := by
        refine Nat.mul_le_mul_right 6 ?_
        refine Nat.mul_le_mul ?_ hb
        exact Nat.mul_le_mul_left t hm
      simp only [Nat.mul_one] at h1_le
      omega
    have hm1 : m = 1 := by
      have h1_le : 1 * m * 1 * 6 ≤ t * m * b * 6 := by
        refine Nat.mul_le_mul_right 6 ?_
        refine Nat.mul_le_mul ?_ hb
        exact Nat.mul_le_mul_right m ht
      simp only [Nat.mul_one, Nat.one_mul] at h1_le
      omega
    have hb1 : b = 1 := by
      have h1_le : 1 * 1 * b * 6 ≤ t * m * b * 6 := by
        refine Nat.mul_le_mul_right 6 ?_
        refine Nat.mul_le_mul ?_ (Nat.le_refl b)
        exact Nat.mul_le_mul ht hm
      simp only [Nat.one_mul] at h1_le
      omega
    subst ht1 hm1 hb1
    simp only [Nat.mul_one, Nat.one_mul] at h1 h2 h3 h4 hN hP hQ
    have hi_le : (h + l * (j + 1)) * i * R ≤ 10 := by omega
    have hi1 : i = 1 := by
      have h6i : 6 * i ≤ (h + l * (j + 1)) * i * R := by
        have h1_le : 3 * i ≤ (h + l * (j + 1)) * i := Nat.mul_le_mul_right i hx
        have h2_le : 3 * i * 2 ≤ (h + l * (j + 1)) * i * R := Nat.mul_le_mul h1_le hR
        omega
      omega
    subst hi1
    simp only [Nat.mul_one, Nat.one_mul] at h1 h2 h3 h4 hN hP hQ hiD
    have hx_le : h + l * (j + 1) ≤ 5 := by
      have : (h + l * (j + 1)) * 2 ≤ (h + l * (j + 1)) * R := Nat.mul_le_mul_left _ hR
      omega
    have hR_le : R ≤ 3 := by
      have : 3 * R ≤ (h + l * (j + 1)) * R := Nat.mul_le_mul_right R hx
      omega
    have hx_cases : h + l * (j + 1) = 3 ∨ h + l * (j + 1) = 4 ∨ h + l * (j + 1) = 5 := by omega
    have hR_cases : R = 2 ∨ R = 3 := by omega
    have hl_le : l ≤ 2 := by
      have : l * 2 ≤ l * (j + 1) := Nat.mul_le_mul_left l (show 2 ≤ j + 1 by omega)
      omega
    have hl_cases : l = 1 ∨ l = 2 := by omega
    have check_D_3_3 : ∀ k D : ℕ, 0 < k → 2 ≤ D → k * D = 8 → (D = 2 ∧ k = 4) ∨ (D = 4 ∧ k = 2) ∨ (D = 8 ∧ k = 1) := by
      intro k D hk hD heq
      have : k ≤ 4 := by
        have : k * 2 ≤ k * D := Nat.mul_le_mul_left k hD
        omega
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> omega
    have check_D_5_2 : ∀ k D : ℕ, 0 < k → 2 ≤ D → k * D = 9 → (D = 3 ∧ k = 3) ∨ (D = 9 ∧ k = 1) := by
      intro k D hk hD heq
      have : k ≤ 4 := by
        have : k * 2 ≤ k * D := Nat.mul_le_mul_left k hD
        omega
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> omega
    rcases hx_cases with hx3 | hx4 | hx5 <;> rcases hR_cases with hR2 | hR3
    · -- x = 3, R = 2
      have hkD : k * D = 5 := by rw [hx3, hR2] at h1; omega
      have hD_ge : D ≤ 5 := by
        have : D ≤ k * D := by simpa using Nat.mul_le_mul_right D hk
        omega
      have hD5 : D = 5 ∧ k = 1 := by
        rcases (by omega : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 5) with rfl | rfl | rfl | rfl
        · have : 2 * k = 5 := by omega
          omega
        · have : 3 * k = 5 := by omega
          omega
        · have : 4 * k = 5 := by omega
          omega
        · exact ⟨rfl, by omega⟩
      obtain ⟨rfl, rfl⟩ := hD5
      have hl1 : l = 1 := by
        have : l * 2 ≤ l * (j + 1) := Nat.mul_le_mul_left l (show 2 ≤ j + 1 by omega)
        omega
      subst hl1
      have hj1 : j = 1 := by omega
      subst hj1
      have hB3 : B = 3 := by rw [hx3] at h3; omega
      subst hB3
      rw [hx3] at h4
      omega
    · -- x = 3, R = 3
      have hl1 : l = 1 := by
        have : l * 2 ≤ l * (j + 1) := Nat.mul_le_mul_left l (show 2 ≤ j + 1 by omega)
        omega
      subst hl1
      have hj1 : j = 1 := by omega
      subst hj1
      have hh1 : h = 1 := by omega
      subst hh1
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := check_D_3_3 k D hk hiD (by rw [hx3, hR3] at h1; omega)
      · have hB6 : B = 6 := by rw [hx3] at h3; omega
        subst hB6
        rw [hx3] at h4; omega
      · have hB4 : B = 4 := by rw [hx3] at h3; omega
        subst hB4
        have hs5 : s = 5 := by rw [hx3] at h4; omega
        subst hs5
        left
        rw [hR3] at hN hQ
        simp [hN, hP, hQ]
      · have hB3 : B = 3 := by rw [hx3] at h3; omega
        subst hB3
        rw [hx3] at h4; omega
    · -- x = 4, R = 2
      have hD7 : D = 7 ∧ k = 1 := by
        have hkD : k * D = 7 := by rw [hx4, hR2] at h1; omega
        have : k ≤ 3 := by
          have : k * 2 ≤ k * D := Nat.mul_le_mul_left k hiD
          omega
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega
      obtain ⟨rfl, rfl⟩ := hD7
      have hl1 : l = 1 := by
        have : l * 2 ≤ l * (j + 1) := Nat.mul_le_mul_left l (show 2 ≤ j + 1 by omega)
        omega
      subst hl1
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · have hB4 : B = 4 := by rw [hx4] at h3; omega
        subst hB4
        rw [hx4] at h4; omega
      · have hB2 : B = 2 := by rw [hx4] at h3; omega
        subst hB2
        rw [hx4] at h4; omega
    · -- x = 4, R = 3 (4 * 3 = 12 > 10)
      rw [hx4, hR3] at hN; omega
    · -- x = 5, R = 2
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := check_D_5_2 k D hk hiD (by rw [hx5, hR2] at h1; omega)
      · -- D = 3, k = 3
        rcases hl_cases with rfl | rfl
        · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
          · have hB7 : B = 7 := by rw [hx5] at h3; omega
            subst hB7
            have hs4 : s = 4 := by rw [hx5] at h4; omega
            subst hs4
            have hh3 : h = 3 := by omega
            subst hh3
            right; right
            rw [hR2] at hN hQ
            simp [hN, hP, hQ]
          · have : 2 * B = 7 := by rw [hx5] at h3; omega
            omega
          · have : 3 * B = 7 := by rw [hx5] at h3; omega
            omega
        · have hj1 : j = 1 := by omega
          subst hj1
          have hB3 : B = 3 := by rw [hx5] at h3; omega
          subst hB3
          rw [hx5] at h4; omega
      · -- D = 9, k = 1
        rcases hl_cases with rfl | rfl
        · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
          · have hB5 : B = 5 := by rw [hx5] at h3; omega
            subst hB5
            rw [hx5] at h4; omega
          · have : 2 * B = 5 := by rw [hx5] at h3; omega
            omega
          · have : 3 * B = 5 := by rw [hx5] at h3; omega
            omega
        · have hj1 : j = 1 := by omega
          subst hj1
          have hB2 : B = 2 := by rw [hx5] at h3; omega
          subst hB2
          have hs7 : s = 7 := by rw [hx5] at h4; omega
          subst hs7
          have hh1 : h = 1 := by omega
          subst hh1
          right; left
          rw [hR2] at hN hQ
          simp [hN, hP, hQ]
    · -- x = 5, R = 3 (5 * 3 = 15 > 10)
      rw [hx5, hR3] at hN; omega
  · intro h
    rcases h with h | h | h
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨1, 1, 1, 1, 1, 1, 1, 3, 2, 4, 4, 5, by decide⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨1, 2, 1, 1, 1, 1, 1, 2, 1, 9, 2, 7, by decide⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨3, 1, 1, 1, 1, 1, 1, 2, 3, 3, 7, 4, by decide⟩
