import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcTargetThm12Existence.AffineBox

namespace KCSevenMinor

open ChowlaRUON ChowlaRMC

/-- An affine line in the good-state lattice box has O(Y^(4/5)) points. -/
theorem lattice_strip_affine_card (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hgood : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α))
    (S : Finset (ℤ × ℤ)) {m n C : ℤ} (hnonzero : m ≠ 0 ∨ n ≠ 0)
    (hS : ∀ v ∈ S, |(v.1 : ℝ)| ≤ 17280 * (Y : ℝ) ∧
      1 / 16 ≤ (v.2 : ℝ) + (v.1 : ℝ) * α ∧ (v.2 : ℝ) + (v.1 : ℝ) * α ≤ 16 ∧
      m * v.1 + n * v.2 = C) :
    (S.card : ℝ) ≤ (2 * 10 ^ 12 + 1) * (Y : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨a, b, c, e, hab, A, B, hA, hB, _, hbox⟩ := lattice_box Y hY α hgood
  let f (p : ℤ × ℤ) := (a * p.1 + b * p.2, c * p.1 + e * p.2)
  have hinj : Function.Injective f := LATOP_unimod_injective hab
  let m' := -m * b + n * a
  let n' := -(m * e - n * c)
  have hnz : m' ≠ 0 ∨ n' ≠ 0 := by
    by_contra! h
    obtain ⟨hm, hn⟩ := h
    dsimp only [m'] at hm
    dsimp only [n'] at hn
    have hm₀ : m = 0 := by
      linear_combination -a * hn + c * hm - m * hab
    have hn₀ : n = 0 := by
      linear_combination -b * hn + e * hm - n * hab
    exact hnonzero.elim (fun h => h hm₀) (fun h => h hn₀)
  have hcard : S.card ≤ 2 * max A B + 1 := by
    rw [← Finset.card_image_of_injOn hinj.injOn]
    apply card_box_det_eq (S.image f) A B (C := C) hnz
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hℓ, hτlo, hτhi, hline⟩ := hS p hp
    exact ⟨(hbox p.1 p.2 hℓ hτlo hτhi).1, (hbox p.1 p.2 hℓ hτlo hτhi).2, by
      dsimp only [f, m', n']
      linear_combination hline + (m * p.1 + n * p.2) * hab⟩
  have hYr : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hBp : (B : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ (4 / 5 : ℝ) := hB.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hYr (by norm_num)) (by norm_num))
  have hmax : (↑(max A B) : ℝ) ≤ 10 ^ 12 * (Y : ℝ) ^ (4 / 5 : ℝ) := by
    push_cast
    exact max_le hA hBp
  have hone : 1 ≤ (Y : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow hYr (by norm_num)
  calc
    _ ≤ (2 : ℝ) * (↑(max A B) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := by linarith

/-- For (C.14), fix the two source positions and the common cofactor. The
determinant difference places the common target in an affine line of the box. -/
theorem same_pad_fixed_second_card (Y : ℕ) (hY : 1 ≤ Y) {d : ℕ} (hd : 0 < d)
    {r s : ℝ} (hs : 0 < s) {w z : Point} (hw : Int.gcd w.1 w.2 = 1) (hz : z ≠ w)
    (hwt : 1 ≤ s * tau r w ∧ s * tau r w ≤ 16) (hdz : (d : ℤ) ∣ det w z)
    (hgood : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r w)))
    (S : Finset Point) {C : ℤ}
    (hS : ∀ v ∈ S, (d : ℤ) ∣ det w v ∧ |((det w v / (d : ℤ) : ℤ) : ℝ)| ≤ 17280 * (Y : ℝ) ∧
      1 ≤ s * tau r v ∧ s * tau r v ≤ 16 ∧ det w v - det z v = (d : ℤ) * C) :
    (S.card : ℝ) ≤ (2 * 10 ^ 12 + 1) * (Y : ℝ) ^ (4 / 5 : ℝ) := by
  let L (v : Point) : ℤ × ℤ := (det w v / (d : ℤ), coord w v)
  let α := (d : ℝ) * rrel r w
  have hd₀ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hLmul (v : Point) (hv : v ∈ S) : (L v).1 * (d : ℤ) = det w v :=
    Int.ediv_mul_cancel (hS v hv).1
  have hLz : (L z).1 * (d : ℤ) = det w z := Int.ediv_mul_cancel hdz
  have hcoeff : 1 - (L z).2 ≠ 0 ∨ (L z).1 ≠ 0 := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    have hc : coord w z = 1 := by
      change 1 - coord w z = 0 at h₁
      omega
    have hdw : det w z = 0 := by rw [← hLz, h₂, zero_mul]
    have hcw : coord w w = 1 := COORDS_det_wstar w hw
    have hww : det w w = 0 := by unfold det; ring
    exact hz (coord_injective hw (hc.trans hcw.symm) (hdw.trans hww.symm))
  have hinj : Set.InjOn L (S : Set Point) := by
    intro v hv v' hv' h
    have hww : det w v = det w v' :=
      (hLmul v hv).symm.trans ((congrArg (fun p : ℤ × ℤ => p.1 * (d : ℤ)) h).trans (hLmul v' hv'))
    exact coord_injective hw (congrArg Prod.snd h) hww
  have hcard := lattice_strip_affine_card Y hY α hgood (S.image L) hcoeff (C := C) (fun p hp => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    have hvτ := tau_ratio hw hs hwt.1 hwt.2 (hS v hv).2.2.1 (hS v hv).2.2.2.1
    rw [← hLmul v hv] at hvτ
    have ht : ((L v).2 : ℝ) + ((L v).1 : ℝ) * α ∈ Set.Icc (1 / 16 : ℝ) 16 := by
      simpa only [α, L, Int.cast_mul, Int.cast_natCast, mul_assoc] using hvτ
    refine ⟨(hS v hv).2.1, ht.1, ht.2, ?_⟩
    apply mul_right_cancel₀ hd₀
    calc
      _ = (L v).1 * (d : ℤ) - ((L z).2 * ((L v).1 * (d : ℤ)) -
          ((L z).1 * (d : ℤ)) * (L v).2) := by ring
      _ = det w v - det z v := by
        rw [hLmul v hv, hLz, det_in_basis hw z v]
      _ = C * (d : ℤ) := ((hS v hv).2.2.2.2).trans (mul_comm _ _))
  simpa only [Finset.card_image_of_injOn hinj] using hcard

end KCSevenMinor
