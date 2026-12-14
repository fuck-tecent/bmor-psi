import Mathlib

namespace Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux

theorem sq_ge (b : ℤ) (hb : b ≠ 0) : 1 ≤ b * b := by
  rcases lt_or_gt_of_ne hb with h' | h'
  · have h1 : b ≤ -1 := by omega
    nlinarith
  · have h1 : 1 ≤ b := by omega
    nlinarith

theorem units_aux (k : ℤ) (hk : 2 ≤ k) (a b : ℤ) (h : a * a + k * (b * b) = 1) :
    b = 0 ∧ (a = 1 ∨ a = -1) := by
  have hb : b = 0 := by
    by_contra hb
    have h1 := sq_ge b hb
    nlinarith [mul_self_nonneg a, mul_le_mul hk h1 (by norm_num) (by linarith)]
  refine ⟨hb, ?_⟩
  rw [hb] at h
  have ha : a * a = 1 := by linarith
  have h2 : (a - 1) * (a + 1) = 0 := by
    have e : (a - 1) * (a + 1) = a * a - 1 := by ring
    rw [e]
    omega
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    omega
  · right
    omega

theorem no23 (a b : ℤ) : a * a + 5 * (b * b) ≠ 2 ∧ a * a + 5 * (b * b) ≠ 3 := by
  have key : ∀ t : ℤ, t = 2 ∨ t = 3 → a * a + 5 * (b * b) ≠ t := by
    intro t ht h
    have ht3 : t ≤ 3 := by
      rcases ht with h' | h' <;> omega
    have hb : b = 0 := by
      by_contra hb
      have h1 := sq_ge b hb
      nlinarith [mul_self_nonneg a]
    rw [hb] at h
    have ha : a * a = t := by linarith
    have hu : a ≤ 1 := by
      by_contra hc
      have h2 : 2 ≤ a := by omega
      nlinarith
    have hl : -1 ≤ a := by
      by_contra hc
      have h2 : a ≤ -2 := by omega
      nlinarith
    have h3 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3] at ha <;> rcases ht with ht | ht <;>
      rw [ht] at ha <;> norm_num at ha
  exact ⟨key 2 (Or.inl rfl), key 3 (Or.inr rfl)⟩

theorem norm23 (z : Zsqrtd (-5)) : z.norm ≠ 2 ∧ z.norm ≠ 3 := by
  have h := no23 z.re z.im
  rw [Zsqrtd.norm_def]
  exact ⟨fun hh => h.1 (by linarith), fun hh => h.2 (by linarith)⟩

theorem arith (N x y : ℤ) (hN : N = 4 ∨ N = 9 ∨ N = 6 ∨ N = 14) (h : N = x * y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx2 : x ≠ 2) (hx3 : x ≠ 3) (hy2 : y ≠ 2) (hy3 : y ≠ 3) :
    x = 1 ∨ y = 1 := by
  have hNpos : 0 < N := by
    rcases hN with h' | h' | h' | h' <;> omega
  have hy1 : 1 ≤ y := by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      omega
    · omega
  have hxN : x ≤ N := by nlinarith
  rcases hN with rfl | rfl | rfl | rfl
  · interval_cases x <;> omega
  · interval_cases x <;> omega
  · interval_cases x <;> omega
  · interval_cases x <;> omega

theorem irr (w : Zsqrtd (-5)) (hN : w.norm = 4 ∨ w.norm = 9 ∨ w.norm = 6 ∨ w.norm = 14) :
    Irreducible w := by
  rw [irreducible_iff]
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num) w]
    rcases hN with h' | h' | h' | h' <;> omega
  · intro a b hab
    have hn : w.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
    have ha0 := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) a
    have hb0 := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) b
    have ha := norm23 a
    have hb := norm23 b
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num) a, ← Zsqrtd.norm_eq_one_iff' (by norm_num) b]
    exact arith w.norm a.norm b.norm hN hn ha0 hb0 ha.1 ha.2 hb.1 hb.2

theorem notdvd (w t : Zsqrtd (-5)) (a b : ℤ) (ha : w.norm = a) (hb : t.norm = b)
    (hab : ¬ a ∣ b) : ¬ w ∣ t := by
  rintro ⟨c, hc⟩
  have h := congrArg Zsqrtd.norm hc
  rw [Zsqrtd.norm_mul, ha, hb] at h
  exact hab ⟨c.norm, h⟩

theorem notdvd_re (q : ℤ) (t : Zsqrtd (-5)) (h : ¬ q ∣ t.re) :
    ¬ (⟨q, 0⟩ : Zsqrtd (-5)) ∣ t := by
  rintro ⟨c, hc⟩
  apply h
  rw [hc]
  have h1 : ((⟨q, 0⟩ : Zsqrtd (-5)) * c).re = q * c.re + (-5) * 0 * c.im := rfl
  rw [h1]
  exact ⟨c.re, by ring⟩

end Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux

theorem Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreducibles : (by
  classical
  exact Irreducible (⟨1, 1⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨1, 1⟩ : Zsqrtd (-5)) ∧
    Irreducible (⟨3, 1⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨3, 1⟩ : Zsqrtd (-5))) := by
  refine ⟨Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.irr _ (Or.inr (Or.inr (Or.inl (by decide)))), ?_,
    Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.irr _ (Or.inr (Or.inr (Or.inr (by decide)))), ?_⟩
  · intro hp
    have hd : (⟨1, 1⟩ : Zsqrtd (-5)) ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * ⟨3, 0⟩ := ⟨⟨1, -1⟩, by decide⟩
    rcases hp.dvd_or_dvd hd with h | h
    · exact Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.notdvd _ _ 6 4 (by decide) (by decide) (by decide) h
    · exact Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.notdvd _ _ 6 9 (by decide) (by decide) (by decide) h
  · intro hp
    have hd : (⟨3, 1⟩ : Zsqrtd (-5)) ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * ⟨7, 0⟩ := ⟨⟨3, -1⟩, by decide⟩
    rcases hp.dvd_or_dvd hd with h | h
    · exact Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.notdvd _ _ 14 4 (by decide) (by decide) (by decide) h
    · exact Conjectures.Goldbach.AntZneg5EvenNormNonprimeIrreduciblesAux.notdvd _ _ 14 49 (by decide) (by decide) (by decide) h
