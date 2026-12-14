import Mathlib

theorem Conjectures.Goldbach.AntZneg5InfiniteEvenNonprimeIrreducibles : (by
  classical
  exact ∀ N : ℕ, ∃ u : Zsqrtd (-5),
    N ≤ u.norm.natAbs ∧ u.norm % 2 = 0 ∧ Irreducible u ∧ ¬ Prime u) := by
  classical
  have no_two : ∀ a b : ℤ, a * a - (-5) * b * b ≠ 2 := by
    intro a b h
    have hb : b * b ≤ 0 := by nlinarith [mul_self_nonneg a]
    have hb0 : b = 0 := by nlinarith [mul_self_nonneg b]
    subst hb0
    have h1 : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
    obtain ⟨h1, h2⟩ := h1
    interval_cases a <;> omega
  have hprod : ∀ N : ℕ, Odd (∏ i ∈ Finset.range N, (2 * (i : ℤ) + 1)) ∧
      ∀ i < N, (2 * (i : ℤ) + 1) ∣ ∏ i ∈ Finset.range N, (2 * (i : ℤ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      refine ⟨Odd.mul ih.1 ⟨(n : ℤ), by ring⟩, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Dvd.dvd.mul_right (ih.2 i h) _
      · subst h; exact dvd_mul_left _ _
  intro N
  set L : ℤ := ∏ i ∈ Finset.range N, (2 * (i : ℤ) + 1) with hLdef
  obtain ⟨hLodd, hLdvd⟩ := hprod N
  obtain ⟨t, ht⟩ := hLodd
  have ht' : L = 2 * t + 1 := ht
  have hLdvd' : ∀ i < N, (2 * (i : ℤ) + 1) ∣ L := hLdvd
  set u : Zsqrtd (-5) := ⟨1, L⟩ with hudef
  have hun : u.norm = 2 * (2 * (5 * t * t + 5 * t + 1) + 1) := by
    simp [Zsqrtd.norm_def, hudef, ht']; ring
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    simp [hudef] at this
  -- facts about divisors of u with even norm
  have key : ∀ w : Zsqrtd (-5), w ∣ u → w.norm % 2 = 0 →
      ∃ m : ℤ, w.norm = 2 * m ∧ m % 2 = 1 ∧ 0 < m := by
    intro w hw he
    obtain ⟨r, hr⟩ := hw
    have hn := congrArg Zsqrtd.norm hr
    rw [Zsqrtd.norm_mul, hun] at hn
    obtain ⟨m, hm⟩ : ∃ m, w.norm = 2 * m := ⟨w.norm / 2, by omega⟩
    rw [hm] at hn
    have hn' : m * r.norm = 2 * (5 * t * t + 5 * t + 1) + 1 := by linarith
    have hmodd : m % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one m with h | h
      · exfalso
        have : (m * r.norm) % 2 = 0 := by
          rw [Int.mul_emod, h]; simp
        omega
      · exact h
    have hw0 : 0 ≤ w.norm := Zsqrtd.norm_nonneg (by norm_num) w
    refine ⟨m, hm, hmodd, ?_⟩
    omega
  let P : ℕ → Prop := fun k => ∃ w : Zsqrtd (-5), w ∣ u ∧ w.norm % 2 = 0 ∧
    ¬ IsUnit w ∧ w.norm.natAbs = k
  have hP : ∃ k, P k := by
    refine ⟨u.norm.natAbs, u, dvd_rfl, by omega, ?_, rfl⟩
    rw [← Zsqrtd.norm_eq_one_iff]
    omega
  obtain ⟨w, hw, hwe, hwu, hwk⟩ := Nat.find_spec hP
  obtain ⟨m, hm, hmodd, hmpos⟩ := key w hw hwe
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hu0 (zero_dvd_iff.mp hw)
  refine ⟨w, ?_, hwe, ?_, ?_⟩
  · -- norm bound
    by_contra hlt
    have hlt := not_le.mp hlt
    rw [hm] at hlt
    have hmN : m < N := by omega
    have hi : (2 * (((m - 1) / 2).toNat : ℤ) + 1) = m := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    have hmL : m ∣ L := by
      rw [← hi]
      exact hLdvd' _ (by omega)
    obtain ⟨s, hs⟩ := hmL
    obtain ⟨r, hr⟩ := hw
    have h1 := congrArg Zsqrtd.re hr
    have h2 := congrArg Zsqrtd.im hr
    simp [hudef] at h1 h2
    rw [Zsqrtd.norm_def] at hm
    have ha : w.re = m * (2 * r.re - 5 * w.im * s) := by
      linear_combination w.re * h1 + 5 * w.im * h2 - 5 * w.im * hs + r.re * hm
    have hb : w.im = m * (w.re * s - 2 * r.im) := by
      linear_combination w.re * hs - r.im * hm - w.re * h2 + w.im * h1
    set a' := 2 * r.re - 5 * w.im * s
    set b' := w.re * s - 2 * r.im
    rw [ha, hb] at hm
    have h3 : m * (a' * a' - (-5) * b' * b') = 2 := by
      have : m * (m * (a' * a' - (-5) * b' * b')) = m * 2 := by linear_combination hm
      exact mul_left_cancel₀ (by omega) this
    have hm1 : m = 1 := by
      have : m ∣ 2 := ⟨_, h3.symm⟩
      have := Int.le_of_dvd (by norm_num) this
      omega
    rw [hm1, one_mul] at h3
    exact no_two _ _ h3
  · refine irreducible_iff.mpr ⟨hwu, fun a b hab => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb⟩ := hcon
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hw0 (by simpa using hab)
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hw0 (by simpa using hab)
    have hn : w.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
    have hna : a.norm.natAbs ≠ 1 := fun h => ha (Zsqrtd.norm_eq_one_iff.mp h)
    have hnb : b.norm.natAbs ≠ 1 := fun h => hb (Zsqrtd.norm_eq_one_iff.mp h)
    have hna0 : a.norm ≠ 0 := fun h => ha0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h)
    have hnb0 : b.norm ≠ 0 := fun h => hb0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h)
    have hnat : w.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by rw [hn, Int.natAbs_mul]
    have hpa : 0 < a.norm.natAbs := Int.natAbs_pos.mpr hna0
    have hpb : 0 < b.norm.natAbs := Int.natAbs_pos.mpr hnb0
    have hpar : a.norm % 2 = 0 ∨ b.norm % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one a.norm with h | h
      · left; exact h
      · rcases Int.emod_two_eq_zero_or_one b.norm with h' | h'
        · right; exact h'
        · exfalso
          have h4 : (a.norm * b.norm) % 2 = 1 := by rw [Int.mul_emod, h, h']; norm_num
          rw [← hn] at h4; omega
    rcases hpar with h | h
    · have h5 := Nat.find_min' hP ⟨a, dvd_trans ⟨b, hab⟩ hw, h, ha, rfl⟩
      rw [← hwk, hnat] at h5
      have : 2 ≤ b.norm.natAbs := by omega
      nlinarith
    · have h5 := Nat.find_min' hP ⟨b, dvd_trans ⟨a, by rw [hab, mul_comm]⟩ hw, h, hb, rfl⟩
      rw [← hwk, hnat] at h5
      have : 2 ≤ a.norm.natAbs := by omega
      nlinarith
  · intro hp
    have hdvd : w ∣ ((2:ℤ) : Zsqrtd (-5)) * ((m:ℤ) : Zsqrtd (-5)) := by
      rw [← Int.cast_mul, ← hm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hp.dvd_or_dvd hdvd with h | h
    · obtain ⟨s, hs⟩ := h
      have h6 := congrArg Zsqrtd.norm hs
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hm] at h6
      have h3 : m * s.norm = 2 := by linarith
      have hm1 : m = 1 := by
        have : m ∣ 2 := ⟨_, h3.symm⟩
        have := Int.le_of_dvd (by norm_num) this
        omega
      rw [hm1, Zsqrtd.norm_def] at hm
      exact no_two _ _ hm
    · obtain ⟨s, hs⟩ := h
      have h6 := congrArg Zsqrtd.norm hs
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hm] at h6
      have h3 : m * m = m * (2 * s.norm) := by linarith
      have h7 := mul_left_cancel₀ (by omega : m ≠ 0) h3
      omega
