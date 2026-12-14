import Mathlib

theorem Conjectures.Goldbach.AlgfRealZsqrtSixNarrowParityLock : (by
  classical
  exact (¬ ∃ z : Zsqrtd 6, z.norm = 2) ∧
    (∀ p : Zsqrtd 6, Prime p → 0 < p.re → 0 < p.norm → Odd p.re) ∧
    (∀ z p q : Zsqrtd 6, Prime p → Prime q →
      0 < p.re → 0 < p.norm → 0 < q.re → 0 < q.norm → p + q = z → Even z.re)) := by
  have htwo : ¬ ∃ z : Zsqrtd 6, z.norm = 2 := by
    rintro ⟨z, hz⟩
    rw [Zsqrtd.norm_def] at hz
    let f := Int.castRingHom (ZMod 3)
    have hm := congrArg f hz
    have h6 : f 6 = 0 := by
      change Int.castRingHom (ZMod 3) 6 = 0
      decide
    have h2 : f 2 = 2 := by
      change Int.castRingHom (ZMod 3) 2 = 2
      decide
    rw [map_sub, map_mul, map_mul, map_mul, h6, zero_mul, zero_mul, sub_zero, h2] at hm
    have hsq : ∀ a : ZMod 3, a * a ≠ 2 := by decide
    exact hsq _ hm
  have hodd (p : Zsqrtd 6) (hp : Prime p) (hn : 0 < p.norm) : Odd p.re := by
    by_contra h
    obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp h
    let a : Zsqrtd 6 := ⟨2, 1⟩
    let b : Zsqrtd 6 := ⟨3 * p.im - 2 * k, k - p.im⟩
    have ha : a.norm = -2 := by
      change (⟨2, 1⟩ : Zsqrtd 6).norm = -2
      decide
    have hab : p = a * b := by
      apply Zsqrtd.ext
      · change p.re = 2 * (3 * p.im - 2 * k) + 6 * 1 * (k - p.im)
        omega
      · change p.im = 2 * (k - p.im) + 1 * (3 * p.im - 2 * k)
        omega
    have hnab := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, ha] at hnab
    have hbound (x : Zsqrtd 6) (hd : p ∣ x) (hx : x.norm < 0) : p.norm ≤ -x.norm := by
      obtain ⟨y, hy⟩ := hd
      apply Int.le_of_dvd (by omega)
      exact ⟨-y.norm, by rw [hy, Zsqrtd.norm_mul, mul_neg]⟩
    rcases hp.dvd_or_dvd (show p ∣ a * b by rw [← hab]) with hpa | hpb
    · have hle := hbound a hpa (by omega)
      have hne : p.norm ≠ 1 := by
        intro he
        exact hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp (by rw [he]; decide))
      exact htwo ⟨p, by omega⟩
    · have hle := hbound b hpb (by omega)
      omega
  refine ⟨htwo, fun p hp _ hn => hodd p hp hn, ?_⟩
  rintro z p q hp hq _ hpn _ hqn rfl
  rw [Zsqrtd.re_add]
  exact (hodd p hp hpn).add_odd (hodd q hq hqn)
