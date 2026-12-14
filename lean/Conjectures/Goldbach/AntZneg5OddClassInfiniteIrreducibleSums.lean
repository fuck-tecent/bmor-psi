import Mathlib

lemma zn5_norm_eq (a : Zsqrtd (-5)) : a.norm = a.re ^ 2 + 5 * a.im ^ 2 := by
  simp only [Zsqrtd.norm_def]
  ring

lemma zn5_norm_nonneg (a : Zsqrtd (-5)) : 0 ≤ a.norm := by
  rw [zn5_norm_eq]
  nlinarith

lemma zn5_norm_ne_two (a : Zsqrtd (-5)) : a.norm ≠ 2 := by
  rw [zn5_norm_eq]
  intro h
  have hy : a.im = 0 := by nlinarith
  rw [hy] at h
  rcases (by omega : a.re ≤ 1 ∨ 2 ≤ a.re) with h1 | h1
  · rcases (by omega : -1 ≤ a.re ∨ a.re ≤ -2) with h2 | h2 <;> nlinarith
  · nlinarith

lemma zn5_isUnit_of_norm_eq_one {a : Zsqrtd (-5)} (h : a.norm = 1) : IsUnit a := by
  refine ⟨⟨a, star a, ?_, ?_⟩, rfl⟩
  · ext
    · have h' := zn5_norm_eq a
      simp
      linarith
    · simp
      ring
  · ext
    · have h' := zn5_norm_eq a
      simp
      linarith
    · simp
      ring

lemma zn5_norm_one_of_isUnit {a : Zsqrtd (-5)} (h : IsUnit a) : a.norm = 1 := by
  obtain ⟨u, rfl⟩ := h
  have hmul : (u : Zsqrtd (-5)).norm * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 1 := by
    rw [← Zsqrtd.norm_mul]; simp
  have h1 := zn5_norm_nonneg (u : Zsqrtd (-5))
  have h2 := zn5_norm_nonneg ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5))
  have hp2 : 1 ≤ ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm := by
    by_contra hlt
    have hz : ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 0 := by omega
    rw [hz, mul_zero] at hmul; omega
  nlinarith

lemma zn5_norm_pos_of_ne_zero {a : Zsqrtd (-5)} (ha : a ≠ 0) : 0 < a.norm := by
  have hnn := zn5_norm_nonneg a
  by_contra hle
  have h0 : a.norm = 0 := by omega
  rw [zn5_norm_eq] at h0
  have hre : a.re = 0 := by nlinarith
  have him : a.im = 0 := by nlinarith
  apply ha
  ext <;> simp [hre, him]

lemma zn5_mul_right_cancel {a b c : Zsqrtd (-5)} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have hdiff : (a - b) * c = 0 := by rw [sub_mul, h, sub_self]
  have hnorm : (a - b).norm * c.norm = 0 := by
    rw [← Zsqrtd.norm_mul, hdiff]
    simp [zn5_norm_eq]
  have hcpos : 0 < c.norm := zn5_norm_pos_of_ne_zero hc
  have hab0 : (a - b).norm = 0 := by nlinarith
  rw [zn5_norm_eq] at hab0
  have hre : (a - b).re = 0 := by nlinarith
  have him : (a - b).im = 0 := by nlinarith
  have hsub : a - b = 0 := by ext <;> simp [hre, him]
  exact sub_eq_zero.mp hsub

lemma zn5_prime_re_add_im_odd (π : Zsqrtd (-5)) (hπ : Prime π) :
    (π.re + π.im) % 2 ≠ 0 := by
  intro heven
  let w : Zsqrtd (-5) := ⟨(π.re - 5 * π.im) / 2, (π.re + π.im) / 2⟩
  have hmul : (⟨1, 1⟩ : Zsqrtd (-5)) * π = ⟨2, 0⟩ * w := by
    ext
    · simp [w]
      omega
    · simp [w]
      omega
  have hdvd_prod : π ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * w := ⟨⟨1, 1⟩, by rw [← hmul, mul_comm]⟩
  rcases hπ.dvd_or_dvd hdvd_prod with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hnorm : (⟨2, 0⟩ : Zsqrtd (-5)).norm = π.norm * u.norm := by
      rw [hu, Zsqrtd.norm_mul]
    have h4 : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by simp [zn5_norm_eq]
    rw [h4] at hnorm
    have hπpos : 0 < π.norm := zn5_norm_pos_of_ne_zero hπ.ne_zero
    have hπne1 : π.norm ≠ 1 := fun h1 => hπ.not_isUnit (zn5_isUnit_of_norm_eq_one h1)
    have hπne2 : π.norm ≠ 2 := zn5_norm_ne_two π
    have hπ3 : 3 ≤ π.norm := by omega
    have hunn : 0 ≤ u.norm := zn5_norm_nonneg u
    have hu1 : u.norm = 1 := by
      rcases (by omega : u.norm = 0 ∨ u.norm = 1 ∨ 2 ≤ u.norm) with h0 | h1 | h2
      · nlinarith
      · exact h1
      · nlinarith
    obtain ⟨v, hv⟩ := zn5_isUnit_of_norm_eq_one hu1
    have h2dvdπ : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ π := by
      refine ⟨(v⁻¹ : (Zsqrtd (-5))ˣ), ?_⟩
      rw [hu, ← hv, mul_assoc, Units.mul_inv, mul_one]
    have h6 : (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨3, 0⟩ := by
      ext <;> simp
    have hπdvd6 : π ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ := by
      rw [h6]
      exact dvd_mul_of_dvd_left ⟨u, hu⟩ _
    rcases hπ.dvd_or_dvd hπdvd6 with h11 | h1m1
    · rcases dvd_trans h2dvdπ h11 with ⟨t, ht⟩
      have hre := congrArg Zsqrtd.re ht
      simp at hre
      omega
    · rcases dvd_trans h2dvdπ h1m1 with ⟨t, ht⟩
      have hre := congrArg Zsqrtd.re ht
      simp at hre
      omega
  · have heq : (⟨1, 1⟩ : Zsqrtd (-5)) * π = (⟨2, 0⟩ * u) * π := by
      rw [hmul, hu]
      ring
    have h11 : (⟨1, 1⟩ : Zsqrtd (-5)) = ⟨2, 0⟩ * u := zn5_mul_right_cancel hπ.ne_zero heq
    have hre := congrArg Zsqrtd.re h11
    simp at hre
    omega

lemma zn5_sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x ^ 2 = x * x := by ring
  rw [h]
  have h1 : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Int.mul_emod x x 4
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hr | hr | hr | hr <;>
    (rw [hr] at h1; omega)

lemma zn5_norm_ne_three_mod4 (a : Zsqrtd (-5)) (m : ℤ) (hm : m % 4 = 3) : a.norm ≠ m := by
  rw [zn5_norm_eq]
  intro h
  have h1 := zn5_sq_mod4 a.re
  have h2 := zn5_sq_mod4 a.im
  omega

lemma zn5_irreducible_of_norm (z : Zsqrtd (-5)) (m : ℕ) (hm : m.Prime)
    (hz : z.norm = (m : ℤ) ^ 2) (hno : ∀ a : Zsqrtd (-5), a.norm ≠ (m : ℤ)) : Irreducible z := by
  have hm1 : 2 ≤ m := hm.two_le
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := zn5_norm_one_of_isUnit hu
    rw [hz] at h1
    have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
    nlinarith
  · intro a b hab
    have hmul : a.norm * b.norm = (m : ℤ) ^ 2 := by
      rw [← Zsqrtd.norm_mul, ← hab, hz]
    have ha := zn5_norm_nonneg a
    have hb := zn5_norm_nonneg b
    have hnat : a.norm.natAbs * b.norm.natAbs = m ^ 2 := by
      have := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact this
    have hdvd : a.norm.natAbs ∣ m ^ 2 := ⟨b.norm.natAbs, hnat.symm⟩
    obtain ⟨k, hk, hka⟩ := (Nat.dvd_prime_pow hm).1 hdvd
    have hacast : a.norm = ((m ^ k : ℕ) : ℤ) := by
      rw [← hka]; exact (Int.natAbs_of_nonneg ha).symm
    interval_cases k
    · left
      apply zn5_isUnit_of_norm_eq_one
      rw [hacast]; simp
    · exact absurd (by rw [hacast]; simp) (hno a)
    · right
      apply zn5_isUnit_of_norm_eq_one
      have hm0 : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
      rw [hacast] at hmul
      push_cast at hmul
      have : (m : ℤ) ^ 2 * b.norm = (m : ℤ) ^ 2 * 1 := by linarith
      exact mul_left_cancel₀ hm0.ne' this

theorem Conjectures.Goldbach.AntZneg5OddClassInfiniteIrreducibleSums : (by
  classical
  exact ∀ N : ℕ, ∃ z : Zsqrtd (-5),
    N ≤ z.norm.natAbs ∧ (z.re + z.im) % 2 ≠ 0 ∧
    (¬ ∃ p q : Zsqrtd (-5), Prime p ∧ Prime q ∧ p + q = z) ∧
    (∃ u v : Zsqrtd (-5), Irreducible u ∧ Irreducible v ∧ u + v = z)) := by
  intro N
  have hunit3 : IsUnit (3 : ZMod 4) := by decide
  obtain ⟨q, hqN, hq, hq3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit3 N
  have hq4 : q % 4 = 3 := by
    have := congrArg ZMod.val hq3
    rw [ZMod.val_natCast] at this
    exact this
  have hq4' : (q : ℤ) % 4 = 3 := by omega
  refine ⟨⟨(q : ℤ) + 2, 0⟩, ?_, ?_, ?_, ?_⟩
  · have hn : (⟨(q : ℤ) + 2, 0⟩ : Zsqrtd (-5)).norm = ((q : ℤ) + 2) ^ 2 := by
      rw [zn5_norm_eq]; ring
    rw [hn]
    have h2 : ((q : ℤ) + 2) ^ 2 = (((q + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, Int.natAbs_natCast]
    nlinarith
  · show ((q : ℤ) + 2 + 0) % 2 ≠ 0
    omega
  · rintro ⟨p, r, hp, hr, hpr⟩
    have h1 := zn5_prime_re_add_im_odd p hp
    have h2 := zn5_prime_re_add_im_odd r hr
    have hre : p.re + r.re = (q : ℤ) + 2 := by rw [← Zsqrtd.re_add, hpr]
    have him : p.im + r.im = 0 := by rw [← Zsqrtd.im_add, hpr]
    omega
  · refine ⟨⟨2, 0⟩, ⟨(q : ℤ), 0⟩, ?_, ?_, ?_⟩
    · apply zn5_irreducible_of_norm _ 2 Nat.prime_two
      · rw [zn5_norm_eq]; norm_num
      · intro a; exact_mod_cast zn5_norm_ne_two a
    · apply zn5_irreducible_of_norm _ q hq
      · rw [zn5_norm_eq]; ring
      · intro a; exact zn5_norm_ne_three_mod4 a _ hq4'
    · ext <;> simp; ring
