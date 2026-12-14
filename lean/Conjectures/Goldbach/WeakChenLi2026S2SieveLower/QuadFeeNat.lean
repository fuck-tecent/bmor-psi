import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadDefs

/-! Express the three masses and the integrated fee as exact fractions.
Round upwards once, at the end of each cell, in units of ten to the minus twelve. -/
namespace Wang2.Tail.Quad

private def wNum (i : ℕ) : ℕ := (hi i - lo i)*10^10 + lo i
private def wDen (i : ℕ) : ℕ := lo i * 10^10

private def zNum (y : ℕ) : ℕ := y * 10^8 + 2400
private def zDen : ℕ := 2400 * 10^8

private def feeNum (y : ℕ) : ℕ :=
  (2400+y) * 10^6 * ((6015*zNum y+9*zDen) * zNum y)
private def feeDen (b : ℕ) : ℕ := 1600*b * (1000*zDen^2)

def feeNat (i j k y : ℕ) : ℕ :=
  let num := wNum i * wNum j * wNum k * feeNum y
  let den := wDen i * wDen j * wDen k * feeDen (L i j k)
  10^12 * num / den + 1

private lemma mass_eq (i : ℕ) : mass i = (wNum i : ℝ) / wDen i := by
  have ha : 0 < lo i := by unfold lo; omega
  have hab : lo i ≤ hi i := by unfold hi lo; omega
  unfold mass wNum wDen
  push_cast [Nat.cast_sub hab]
  field_simp
  ring

private lemma feeNum_eq (i j k y : ℕ) :
    quadFee ((L i j k:ℝ)/10^6) ((y:ℝ)/800) = (feeNum y : ℝ) / feeDen (L i j k) := by
  have hb : 0 < L i j k := by unfold L; omega
  unfold quadFee feeNum feeDen zNum zDen
  dsimp
  push_cast
  field_simp
  ring

private lemma round_le (n d : ℕ) :
    (n:ℝ)/d ≤ ((10^12 * n / d + 1:ℕ):ℝ) / 10^12 := by
  by_cases hd : d = 0
  · subst d; norm_num
  have h := Nat.lt_mul_div_succ (10^12*n) (Nat.pos_of_ne_zero hd)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (d:ℝ)]
  exact_mod_cast h.le

theorem feeNat_bound (i j k y : ℕ) :
    mass i * mass j * mass k * quadFee ((L i j k:ℝ)/10^6) ((y:ℝ)/800) ≤
      (feeNat i j k y : ℝ)/10^12 := by
  refine le_trans ?_ (round_le (wNum i * wNum j * wNum k * feeNum y)
    (wDen i * wDen j * wDen k * feeDen (L i j k)))
  simp only [mass_eq, feeNum_eq, div_mul_div_comm, Nat.cast_mul, le_refl]

end Wang2.Tail.Quad
