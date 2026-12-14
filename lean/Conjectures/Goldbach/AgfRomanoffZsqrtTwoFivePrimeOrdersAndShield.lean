import Mathlib

theorem Conjectures.Goldbach.AgfRomanoffZsqrtTwoFivePrimeOrdersAndShield : (by
  classical
  exact
    let ε : Zsqrtd 2 := ⟨3, 2⟩
    ((⟨3, 1⟩ : Zsqrtd 2) ∣ (ε ^ 3 - 1)) ∧
    ((⟨3, -1⟩ : Zsqrtd 2) ∣ (ε ^ 3 - 1)) ∧
    ((3 : Zsqrtd 2) ∣ (ε ^ 4 - 1)) ∧
    ((5 : Zsqrtd 2) ∣ (ε ^ 6 - 1)) ∧
    ((11 : Zsqrtd 2) ∣ (ε ^ 12 - 1)) ∧
    (∀ (w : Zsqrtd 2) (k : ℕ), ((16 : Zsqrtd 2) * w - ε ^ k).norm % 16 = 1)) := by
  try dsimp only
  have h2 : (⟨3, 2⟩ : Zsqrtd 2) ^ 2 = ⟨17, 12⟩ := by
    norm_num [sq, Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h3 : (⟨3, 2⟩ : Zsqrtd 2) ^ 3 = ⟨99, 70⟩ := by
    rw [show (⟨3, 2⟩ : Zsqrtd 2) ^ 3 = (⟨3, 2⟩ : Zsqrtd 2) ^ 2 * ⟨3, 2⟩ from pow_succ _ _, h2]
    norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h4 : (⟨3, 2⟩ : Zsqrtd 2) ^ 4 = ⟨577, 408⟩ := by
    rw [show (⟨3, 2⟩ : Zsqrtd 2) ^ 4 = (⟨3, 2⟩ : Zsqrtd 2) ^ 3 * ⟨3, 2⟩ from pow_succ _ _, h3]
    norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h6 : (⟨3, 2⟩ : Zsqrtd 2) ^ 6 = ⟨19601, 13860⟩ := by
    rw [show (⟨3, 2⟩ : Zsqrtd 2) ^ 6 = (⟨3, 2⟩ : Zsqrtd 2) ^ 3 * (⟨3, 2⟩ : Zsqrtd 2) ^ 3 from
      pow_add _ 3 3, h3]
    norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h12 : (⟨3, 2⟩ : Zsqrtd 2) ^ 12 = ⟨768398401, 543339720⟩ := by
    rw [show (⟨3, 2⟩ : Zsqrtd 2) ^ 12 = (⟨3, 2⟩ : Zsqrtd 2) ^ 6 * (⟨3, 2⟩ : Zsqrtd 2) ^ 6 from
      pow_add _ 6 6, h6]
    norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have key : ∀ a b c d : ℤ, a * a - 2 * b * b = 1 →
      ((16 * c - a) * (16 * c - a) - 2 * (16 * d - b) * (16 * d - b)) % 16 = 1 := by
    intro a b c d h
    have e : (16 * c - a) * (16 * c - a) - 2 * (16 * d - b) * (16 * d - b)
        = 1 + 16 * (16 * c * c - 2 * a * c - 2 * (16 * d * d - 2 * b * d)) := by
      linear_combination h
    rw [e]
    exact (Int.add_mul_emod_self_left 1 16 _).trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3]
    exact ⟨⟨22, 16⟩, by norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
  · rw [h3]
    exact ⟨⟨62, 44⟩, by norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
  · rw [h4]
    exact ⟨⟨192, 136⟩, by
      norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]⟩
  · rw [h6]
    exact ⟨⟨3920, 2772⟩, by
      norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]⟩
  · rw [h12]
    exact ⟨⟨69854400, 49394520⟩, by
      norm_num [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]⟩
  · intro w k
    have hn : ((⟨3, 2⟩ : Zsqrtd 2) ^ k).norm = 1 := by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Zsqrtd.norm_mul, ih]
        norm_num [Zsqrtd.norm_def]
    generalize (⟨3, 2⟩ : Zsqrtd 2) ^ k = x at hn ⊢
    rw [Zsqrtd.norm_def] at hn
    have hk := key x.re x.im w.re w.im hn
    convert hk using 2
    simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Nat.cast_ofNat]
    ring
