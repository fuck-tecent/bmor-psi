import Mathlib

theorem Conjectures.Goldbach.AgocRealZsqrtNineteenAsymmetricNormTwoLock : (by
  classical
  exact
    ((⟨170, 39⟩ : Zsqrtd 19).norm = 1 ∧ (⟨13, 3⟩ : Zsqrtd 19).norm = -2) ∧
    (∀ u : Zsqrtd 19, u.norm ≠ -1 ∧ u.norm ≠ 2) ∧
    (∀ π : Zsqrtd 19, 0 < π.re → 0 < π.norm → Prime π → Odd (π.re + π.im)) ∧
    (∀ z : Zsqrtd 19,
      (∃ p q : Zsqrtd 19,
        0 < p.re ∧ 0 < p.norm ∧ Prime p ∧
        0 < q.re ∧ 0 < q.norm ∧ Prime q ∧ p + q = z) →
      Even (z.re + z.im))) := by
  have forbid (u : Zsqrtd 19) : u.norm ≠ -1 ∧ u.norm ≠ 2 := by
    have h : ∀ x : ZMod 19, x * x ≠ -1 ∧ x * x ≠ 2 := by decide
    have h19 : (19 : ZMod 19) = 0 := by decide
    rw [Zsqrtd.norm_def]
    constructor <;> intro e <;>
      have he := congrArg (fun v : ℤ => (v : ZMod 19)) e <;>
      push_cast at he <;> simp only [h19, zero_mul, sub_zero] at he
    · exact (h _).1 he
    · exact (h _).2 he
  have lock (p : Zsqrtd 19) (hn : 0 < p.norm) (hp : Prime p) : Odd (p.re + p.im) := by
    by_contra ho
    rw [Int.odd_iff] at ho
    let q : Zsqrtd 19 := ⟨(57 * p.im - 13 * p.re) / 2, (3 * p.re - 13 * p.im) / 2⟩
    let t : Zsqrtd 19 := ⟨13, 3⟩
    have e : p = t * q := by
      apply Zsqrtd.ext
      · change p.re = 13 * ((57 * p.im - 13 * p.re) / 2) +
          19 * 3 * ((3 * p.re - 13 * p.im) / 2)
        omega
      · change p.im = 13 * ((3 * p.re - 13 * p.im) / 2) +
          3 * ((57 * p.im - 13 * p.re) / 2)
        omega
    have ht : t.norm = -2 := by decide
    rcases hp.dvd_or_dvd (show p ∣ t * q from ⟨1, by rw [mul_one, ← e]⟩) with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [hw, Zsqrtd.norm_mul] at ht
      have h1 : p.norm ≠ 1 := fun h => hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp (by rw [h]; decide))
      have h2 := (forbid p).2
      have hwneg : w.norm < 0 := by
        by_contra! hh
        have := mul_nonneg hn.le hh
        omega
      have h3 : 3 ≤ p.norm := by omega
      have h4 : w.norm ≤ -1 := by omega
      nlinarith
    · have hh := congrArg Zsqrtd.norm e
      rw [Zsqrtd.norm_mul, ht, hw, Zsqrtd.norm_mul] at hh
      have : 1 = -2 * w.norm := mul_left_cancel₀ hn.ne' (by
        calc
          p.norm * 1 = -2 * (p.norm * w.norm) := by simpa using hh
          _ = p.norm * (-2 * w.norm) := by ring)
      omega
  refine ⟨by decide, forbid, fun p _ hn hp => lock p hn hp, ?_⟩
  rintro _ ⟨p, q, _, hn, hp, _, hm, hq, rfl⟩
  rw [Zsqrtd.re_add, Zsqrtd.im_add, add_add_add_comm]
  exact (lock p hn hp).add_odd (lock q hm hq)
