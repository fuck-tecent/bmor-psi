import Mathlib

theorem Conjectures.Goldbach.AntoRealcondZsqrtThirteenAndTwentyoneFfourCollapse : (by
  classical
  exact
    (∀ d : ℤ, d % 4 = 1 → ∀ x y : ℤ, x ^ 2 - d * y ^ 2 ≠ 2 ∧ x ^ 2 - d * y ^ 2 ≠ -2) ∧
    (¬ Prime (⟨2, 0⟩ : Zsqrtd 13) ∧ ∀ π : Zsqrtd 13, Prime π → Odd (π.re + π.im)) ∧
    (¬ Prime (⟨2, 0⟩ : Zsqrtd 21) ∧ ∀ π : Zsqrtd 21, Prime π → Odd (π.re + π.im))) := by
  have sq (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rw [pow_two, Int.mul_emod x x]
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  refine ⟨?_, ?_⟩
  · intro d hd x y
    have h : (x^2 - d*y^2) % 4 ≠ 2 := by
      rw [Int.sub_emod, Int.mul_emod d, hd, one_mul, Int.emod_emod]
      have := sq x
      have hy := sq y
      omega
    omega
  have lock (d k : ℤ) [IsDomain (Zsqrtd d)] (hd : d = 4*k+1)
      (p : Zsqrtd d) (hp : Prime p) : Odd (p.re + p.im) := by
    let t : Zsqrtd d := ⟨2,0⟩
    let a : Zsqrtd d := ⟨1,1⟩
    have na : ¬ t ∣ a := by
      rintro ⟨w,hw⟩
      have := congrArg Zsqrtd.im hw
      simp [a,t] at this
      omega
    by_contra hn
    unfold Odd at hn
    push Not at hn
    let m := (p.re+p.im)/2
    have hm : p.re+p.im = 2*m := by
      specialize hn m
      unfold m at *
      omega
    let z : Zsqrtd d := ⟨m+2*k*p.im,m⟩
    have hz : p*a = t*z := by
      apply Zsqrtd.ext <;> simp [a,t,z,hd] <;> linear_combination hm
    have dz : p ∣ z := by
      rcases hp.dvd_or_dvd (show p ∣ t*z from ⟨a,hz.symm⟩) with ht|h
      · have ha : p ∣ a*a := ht.trans ⟨⟨2*k+1,1⟩, by
          apply Zsqrtd.ext <;> simp [a,t,hd] <;> ring⟩
        have pa := (hp.dvd_or_dvd ha).elim id id
        have e : z = t * (⟨k*p.im,0⟩ : Zsqrtd d) + a * ⟨m,0⟩ := by
          apply Zsqrtd.ext <;> simp [z,t,a] <;> ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left pa _)
      exact h
    obtain ⟨w,hw⟩ := dz
    rw [hw, mul_left_comm t] at hz
    exact na ⟨w,mul_left_cancel₀ hp.ne_zero hz⟩
  let : Zsqrtd.Nonsquare 13 := ⟨by intro n; by_cases h : n ≤ 3 <;> nlinarith⟩
  let : Zsqrtd.Nonsquare 21 := ⟨by intro n; by_cases h : n ≤ 4 <;> nlinarith⟩
  have l := lock (↑(13 : ℕ)) 3 (by decide)
  have r := lock (↑(21 : ℕ)) 5 (by decide)
  refine ⟨⟨fun h => ?_,l⟩,fun h => ?_,r⟩
  · obtain ⟨w,hw⟩ := l _ h
    change (2:ℤ)+0 = 2*w+1 at hw
    omega
  · obtain ⟨w,hw⟩ := r _ h
    change (2:ℤ)+0 = 2*w+1 at hw
    omega
