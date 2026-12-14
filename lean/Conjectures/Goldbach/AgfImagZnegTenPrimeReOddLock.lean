import Mathlib

namespace Ten
abbrev R := Zsqrtd (-10)
def t : R := ⟨0,1⟩
lemma nt (p : R) : p.norm = p.re^2+10*p.im^2 := by simp [Zsqrtd.norm_def]; ring

lemma indiv (p : R) (hp : Prime p) (h : p ∣ t) (hd : p ∣ (2:R) ∨ p ∣ (5:R)) : False := by
  have hdv (z : R) (hz : p ∣ z) : p.norm ∣ z.norm := by
    obtain ⟨w,rfl⟩ := hz
    rw [Zsqrtd.norm_mul]
    exact dvd_mul_right _ _
  have ht : p.norm ∣ 10 := by
    have := hdv t h
    rwa [show t.norm = 10 by rw [nt];norm_num [t]] at this
  have hn : p.norm ∣ 2 ∨ p.norm ∣ 5 := by
    rcases hd with h|h
    · have h4 := hdv _ h
      rw [show (2:R).norm = 4 by rw [nt]; norm_num] at h4
      exact Or.inl (by convert dvd_sub ht (dvd_mul_of_dvd_right h4 (2:ℤ)) using 1;norm_num)
    · have h5 := hdv _ h
      rw [show (5:R).norm = 25 by rw [nt]; norm_num] at h5
      exact Or.inr (by convert dvd_sub h5 (dvd_mul_of_dvd_right ht (2:ℤ)) using 1;norm_num)
  have hle : p.norm ≤ 5 := by
    rcases hn with h | h
    · exact (Int.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact Int.le_of_dvd (by norm_num) h
  rw [nt] at hle hn
  have hi : p.im = 0 := by nlinarith
  rw [hi] at hle hn
  have hr : -2 ≤ p.re ∧ p.re ≤ 2 := by constructor <;> nlinarith
  have hr' : p.re = -1 ∨ p.re = 1 := by
    obtain ⟨h1,h2⟩ := hr
    interval_cases p.re <;> first | solve | norm_num | norm_num at hn
  apply hp.not_isUnit
  rcases hr' with hr'|hr'
  · rw [show p = -1 by ext <;> simp [hr',hi]]
    exact isUnit_one.neg
  · rw [show p = 1 by ext <;> simp [hr',hi]]
    exact isUnit_one

lemma avoid (p : R) (hp : Prime p) : ¬ (2:ℤ) ∣ p.re ∧ ¬ (5:ℤ) ∣ p.re := by
  have h0 : p.norm ≠ 0 := by
    intro he
    rw [nt] at he
    have hi : p.im = 0 := by nlinarith
    have hr : p.re = 0 := by nlinarith
    exact hp.ne_zero (by ext <;>simp [hi,hr])
  constructor
  · rintro ⟨k,hk⟩
    let a : R := ⟨-5*p.im,k⟩
    have he : (2:R)*a = p*t := by ext <;> simp [a,t,hk]; ring
    rcases hp.dvd_or_dvd (show p ∣ (2:R)*a from ⟨t,he⟩) with h|h
    · have ht := hp.dvd_or_dvd (show p ∣ t*t from h.trans ⟨-5,by ext <;>norm_num [t]⟩)
      exact indiv p hp (ht.elim id id) (Or.inl h)
    · obtain ⟨q,hq⟩ := h
      rw [hq] at he
      have hn := congrArg Zsqrtd.norm he
      simp only [Zsqrtd.norm_mul, show (2:R).norm=4 by rw [nt];norm_num,
        show t.norm=10 by rw [nt];norm_num [t]] at hn
      have hu : 4*q.norm = 10 := mul_left_cancel₀ h0 (by linarith)
      omega
  · rintro ⟨k,hk⟩
    let a : R := ⟨-2*p.im,k⟩
    have he : (5:R)*a = p*t := by ext <;> simp [a,t,hk]; ring
    rcases hp.dvd_or_dvd (show p ∣ (5:R)*a from ⟨t,he⟩) with h|h
    · have ht := hp.dvd_or_dvd (show p ∣ t*t from h.trans ⟨-2,by ext <;>norm_num [t]⟩)
      exact indiv p hp (ht.elim id id) (Or.inr h)
    · obtain ⟨q,hq⟩ := h
      rw [hq] at he
      have hn := congrArg Zsqrtd.norm he
      simp only [Zsqrtd.norm_mul, show (5:R).norm=25 by rw [nt];norm_num,
        show t.norm=10 by rw [nt];norm_num [t]] at hn
      have hu : 25*q.norm = 10 := mul_left_cancel₀ h0 (by linarith)
      omega
end Ten
theorem Conjectures.Goldbach.AgfImagZnegTenPrimeReOddLock : (by
  classical
  exact (∀ π : Zsqrtd (-10), Prime π → Odd π.re ∧ ¬ (5 : ℤ) ∣ π.re) ∧
    (∀ z : Zsqrtd (-10), Odd z.re → ¬ ∃ p q : Zsqrtd (-10), Prime p ∧ Prime q ∧ p + q = z)) := by
  constructor
  · intro p hp
    obtain ⟨h2,h5⟩ := Ten.avoid p hp
    exact ⟨Int.odd_iff.mpr (by omega),h5⟩
  · rintro z hz ⟨p,q,hp,hq,rfl⟩
    have hp' := (Ten.avoid p hp).1
    have hq' := (Ten.avoid q hq).1
    change Odd (p.re+q.re) at hz
    rw [Int.odd_iff] at hz
    omega
