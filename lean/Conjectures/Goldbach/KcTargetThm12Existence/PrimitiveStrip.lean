import Mathlib

namespace KCSevenMinor

private def coord (α : ℝ) (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * α

private def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

private theorem eq_of_primitive_det_zero {v w : ℤ × ℤ}
    (hv : Int.gcd v.1 v.2 = 1) (hw : Int.gcd w.1 w.2 = 1) (hdet : det v w = 0)
    {α : ℝ} (hvp : 0 < coord α v) (hwp : 0 < coord α w) : v = w := by
  let a : ℤ := Int.gcdA v.1 v.2
  let b : ℤ := Int.gcdB v.1 v.2
  let t : ℤ := w.1 * a + w.2 * b
  have hvbez : v.1 * a + v.2 * b = 1 := by
    have h := Int.gcd_eq_gcd_ab v.1 v.2
    rw [hv] at h
    exact h.symm
  have h1 : w.1 = t * v.1 := by
    dsimp only [t]
    dsimp only [det] at hdet
    linear_combination -w.1 * hvbez - b * hdet
  have h2 : w.2 = t * v.2 := by
    dsimp only [t]
    dsimp only [det] at hdet
    linear_combination -w.2 * hvbez + a * hdet
  have ht : t ∣ (1 : ℤ) := by
    refine ⟨Int.gcdA w.1 w.2 * v.1 + Int.gcdB w.1 w.2 * v.2, ?_⟩
    have h := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at h
    linear_combination h + Int.gcdA w.1 w.2 * h1 + Int.gcdB w.1 w.2 * h2
  have hcoord : coord α w = (t : ℝ) * coord α v := by
    have h1' : (w.1 : ℝ) = (t : ℝ) * (v.1 : ℝ) := by exact_mod_cast h1
    have h2' : (w.2 : ℝ) = (t : ℝ) * (v.2 : ℝ) := by exact_mod_cast h2
    dsimp only [coord]
    rw [h1', h2']
    ring
  have htpos : 0 < t := by
    exact_mod_cast pos_of_mul_pos_left (hcoord ▸ hwp) hvp.le
  obtain ⟨t', ht'⟩ := ht
  have htone := Int.eq_one_of_mul_eq_one_right htpos.le ht'.symm
  exact Prod.ext (by simpa [htone] using h1.symm) (by simpa [htone] using h2.symm)

private theorem card_le_of_separated {Point : Type*} (S : Finset Point)
    (f : Point → ℝ) {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hbounds : ∀ z ∈ S, a ≤ f z ∧ f z ≤ b)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → δ ≤ |f w - f v|) :
    (S.card : ℝ) ≤ 1 + (b - a) / δ := by
  classical
  let scaled (z : Point) := (f z - a) / δ
  let index (z : Point) := ⌊scaled z⌋₊
  have hnonneg {z : Point} (hz : z ∈ S) : 0 ≤ scaled z :=
    div_nonneg (sub_nonneg.mpr (hbounds z hz).1) hδ.le
  have hindex : (S.image index) ⊆ Finset.range (⌊(b - a) / δ⌋₊ + 1) := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    have h := Nat.floor_le_floor (div_le_div_of_nonneg_right
      (sub_le_sub_right (hbounds z hz).2 a) hδ.le)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hinj : Set.InjOn index (S : Set Point) := by
    intro v hv w hw h
    by_contra hne
    have hv1 := Nat.floor_le (hnonneg hv)
    have hv2 := Nat.lt_floor_add_one (scaled v)
    have hw1 := Nat.floor_le (hnonneg hw)
    have hw2 := Nat.lt_floor_add_one (scaled w)
    change ⌊scaled v⌋₊ = ⌊scaled w⌋₊ at h
    rw [h] at hv1 hv2
    have hdiff : |scaled w - scaled v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff' : |f w - f v| / δ < 1 := by
      simpa only [scaled, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ] using hdiff
    have hle := hsep v hv w hw hne
    have hlt := (div_lt_iff₀ hδ).mp hdiff'
    linarith
  have hcard : S.card ≤ ⌊(b - a) / δ⌋₊ + 1 := by
    calc
      S.card = (S.image index).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊(b - a) / δ⌋₊ + 1)).card := Finset.card_le_card hindex
      _ = _ := Finset.card_range _
  have hfloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ ⌊(b - a) / δ⌋₊ + 1).trans (by linarith)

theorem primitive_strip_card (S : Finset (ℤ × ℤ)) (α U : ℝ) (hU : 0 ≤ U)
    (m : ℕ) (hm : 0 < m)
    (hprimitive : ∀ z ∈ S, Int.gcd z.1 z.2 = 1)
    (hcoord : ∀ z ∈ S, (1 : ℝ) / 16 ≤ (z.1 : ℝ) + (z.2 : ℝ) * α ∧
      (z.1 : ℝ) + (z.2 : ℝ) * α ≤ 16)
    (hstrip : ∀ z ∈ S, |(z.2 : ℝ)| ≤ U)
    (hdiv : ∀ v ∈ S, ∀ w ∈ S, (m : ℤ) ∣ (v.1 * w.2 - v.2 * w.1)) :
    (S.card : ℝ) ≤ 1 + 8192 * U / m := by
  let slope (z : ℤ × ℤ) : ℝ := (z.2 : ℝ) / coord α z
  have hp (z : ℤ × ℤ) (hz : z ∈ S) : 0 < coord α z := by
    have h : (1 : ℝ) / 16 ≤ coord α z := (hcoord z hz).1
    linarith
  have hbound (z : ℤ × ℤ) (hz : z ∈ S) : |slope z| ≤ 16 * U := by
    have hbelow : (1 : ℝ) / 16 ≤ coord α z := (hcoord z hz).1
    dsimp only [slope]
    rw [abs_div, abs_of_pos (hp z hz), div_le_iff₀ (hp z hz)]
    exact (hstrip z hz).trans (by nlinarith)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsep (v : ℤ × ℤ) (hv : v ∈ S) (w : ℤ × ℤ) (hw : w ∈ S) (hne : v ≠ w) :
      (m : ℝ) / 256 ≤ |slope w - slope v| := by
    have hne' : det v w ≠ 0 := fun hz =>
      hne (eq_of_primitive_det_zero (hprimitive v hv) (hprimitive w hw) hz (hp v hv) (hp w hw))
    obtain ⟨u, hu⟩ := hdiv v hv w hw
    change det v w = (m : ℤ) * u at hu
    have hune : u ≠ 0 := by
      rintro rfl
      exact hne' (by simpa using hu)
    have huabs : (1 : ℝ) ≤ |(u : ℝ)| := by
      have h : (1 : ℤ) ≤ |u| := Int.one_le_abs hune
      exact_mod_cast h
    have hdet : (m : ℝ) ≤ |(det v w : ℝ)| := by
      have h : (det v w : ℝ) = (m : ℝ) * (u : ℝ) := by exact_mod_cast hu
      rw [h, abs_mul, abs_of_pos hm']
      nlinarith
    have hslope : slope w - slope v = (det v w : ℝ) / (coord α v * coord α w) := by
      dsimp only [slope]
      rw [div_sub_div _ _ (hp w hw).ne' (hp v hv).ne', mul_comm (coord α w) (coord α v)]
      congr 1
      dsimp only [det, coord]
      push_cast
      ring
    have hpos := mul_pos (hp v hv) (hp w hw)
    rw [hslope, abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    have hvc : coord α v ≤ 16 := (hcoord v hv).2
    have hwc : coord α w ≤ 16 := (hcoord w hw).2
    calc
      (m : ℝ) / 256 * (coord α v * coord α w) ≤ (m : ℝ) / 256 * 256 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul hvc hwc (hp w hw).le (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by norm_num)
      _ = (m : ℝ) := by ring
      _ ≤ _ := hdet
  have hcard := card_le_of_separated S slope (δ := (m : ℝ) / 256) (by positivity)
    (a := -16 * U) (b := 16 * U) (by linarith) (fun z hz => by
      have hb := abs_le.mp (hbound z hz)
      exact ⟨by linarith [hb.1], hb.2⟩) hsep
  convert hcard using 1
  ring

end KCSevenMinor
