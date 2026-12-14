import Mathlib

theorem Conjectures.Goldbach.AgocRealZsqrtThirtyThreePrimeGenusLock : (by
  classical
  exact
    ((⟨11, 2⟩ : Zsqrtd 30).norm = 1 ∧ (⟨5, 1⟩ : Zsqrtd 30).norm = -5 ∧ (⟨6, 1⟩ : Zsqrtd 30).norm = 6) ∧
    (∀ u : Zsqrtd 30, u.norm ≠ -1 ∧ u.norm ≠ 2 ∧ u.norm ≠ 3 ∧ u.norm ≠ 5) ∧
    (∀ π : Zsqrtd 30, 0 < π.re → 0 < π.norm → Prime π →
      Odd π.re ∧ ¬ (3 : ℤ) ∣ π.re ∧ ¬ (5 : ℤ) ∣ π.re) ∧
    (∀ z : Zsqrtd 30,
      (∃ p q : Zsqrtd 30,
        0 < p.re ∧ 0 < p.norm ∧ Prime p ∧
        0 < q.re ∧ 0 < q.norm ∧ Prime q ∧ p + q = z) →
      Even z.re)) := by
  have forbid (u : Zsqrtd 30) :
      u.norm ≠ -1 ∧ u.norm ≠ 2 ∧ u.norm ≠ 3 ∧ u.norm ≠ 5 := by
    have h3 : ∀ x : ZMod 3, x*x ≠ -1 ∧ x*x ≠ 2 ∧ x*x ≠ 5 := by decide
    have h5 : ∀ x : ZMod 5, x*x ≠ 3 := by decide
    have e3 : (u.norm : ZMod 3) = (u.re : ZMod 3) * u.re := by
      rw [Zsqrtd.norm_def]
      push_cast
      simp [show (30 : ZMod 3) = 0 by decide]
    have e5 : (u.norm : ZMod 5) = (u.re : ZMod 5) * u.re := by
      rw [Zsqrtd.norm_def]
      push_cast
      simp [show (30 : ZMod 5) = 0 by decide]
    refine ⟨fun e => (h3 u.re).1 ?_, fun e => (h3 u.re).2.1 ?_,
      fun e => h5 u.re ?_, fun e => (h3 u.re).2.2 ?_⟩
    · rw [← e3, e]; push_cast; rfl
    · rw [← e3, e]; push_cast; rfl
    · rw [← e5, e]; push_cast; rfl
    · rw [← e3, e]; push_cast; rfl
  haveI : Zsqrtd.Nonsquare 30 := ⟨by
    intro n
    by_cases h : n ≤ 5
    · nlinarith
    · have : 6 ≤ n := by omega
      nlinarith⟩
  letI : IsDomain (Zsqrtd 30) := inferInstanceAs (IsDomain (Zsqrtd (↑(30 : ℕ))))
  have lock (p : Zsqrtd 30) (hn : 0 < p.norm) (hp : Prime p) :
      Odd p.re ∧ ¬ (3 : ℤ) ∣ p.re ∧ ¬ (5 : ℤ) ∣ p.re := by
    have aux (r : ℤ) (hr : 1 < r) (hd : r ∣ 30) (hbez : ∃ a b : ℤ, r = r*r*a + (-30)*b)
        (h : r ∣ p.re) : p.norm = r := by
      have hnrm : r ∣ p.norm := by
        rw [Zsqrtd.norm_def]
        exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      have hs : (r : Zsqrtd 30) ∣ p * p := by
        rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul]
        exact ⟨dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _),
          dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h _)⟩
      have hpr : p ∣ (r : Zsqrtd 30) := by
        obtain ⟨t, ht⟩ := hs
        rcases hp.dvd_or_dvd (show p ∣ (r : Zsqrtd 30) * t by rw [← ht]; exact dvd_mul_right _ _) with h1 | ⟨w, hw⟩
        · exact h1
        have he : p = (r : Zsqrtd 30) * w := by
          apply mul_left_cancel₀ hp.ne_zero
          calc
            p * p = (r : Zsqrtd 30) * (p * w) := by rw [← hw, ht]
            _ = _ := by ring
        rcases hp.irreducible.isUnit_or_isUnit he with hu | hu
        · rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.norm_intCast, Int.isUnit_iff] at hu
          rcases hu with hu | hu <;> nlinarith
        · rw [he]
          simpa using mul_dvd_mul (dvd_refl (r : Zsqrtd 30)) (hu.dvd : w ∣ 1)
      have hroot : p ∣ (Zsqrtd.sqrtd : Zsqrtd 30) := by
        have hmul : p ∣ (Zsqrtd.sqrtd : Zsqrtd 30) * Zsqrtd.sqrtd := by
          rw [Zsqrtd.dmuld]
          exact hpr.trans ((Zsqrtd.intCast_dvd_intCast _ _).mpr hd)
        exact (hp.dvd_or_dvd hmul).elim id id
      have normdvd (x : Zsqrtd 30) (hx : p ∣ x) : p.norm ∣ x.norm := by
        obtain ⟨t, rfl⟩ := hx
        rw [Zsqrtd.norm_mul]
        exact dvd_mul_right _ _
      have hr2 := normdvd _ hpr
      rw [Zsqrtd.norm_intCast] at hr2
      have h30 : p.norm ∣ -30 := by
        have hh := normdvd _ hroot
        rwa [show (Zsqrtd.sqrtd : Zsqrtd 30).norm = -30 by decide] at hh
      apply Int.dvd_antisymm hn.le (by omega) _ hnrm
      obtain ⟨a,b,hab⟩ := hbez
      exact hab.symm ▸ dvd_add (dvd_mul_of_dvd_left hr2 a) (dvd_mul_of_dvd_left h30 b)
    have hh := forbid p
    refine ⟨?_, fun h => hh.2.2.1 (aux 3 (by decide) (by decide) ⟨-3,-1,by decide⟩ h),
      fun h => hh.2.2.2 (aux 5 (by decide) (by decide) ⟨-1,-1,by decide⟩ h)⟩
    rw [Int.odd_iff]
    by_contra ho
    exact hh.2.1 (aux 2 (by decide) (by decide) ⟨8,1,by decide⟩ (by omega))
  refine ⟨by decide, forbid, fun p _ hn hp => lock p hn hp, ?_⟩
  rintro _ ⟨p, q, _, hn, hp, _, hm, hq, rfl⟩
  rw [Zsqrtd.re_add]
  exact (lock p hn hp).1.add_odd (lock q hm hq).1
