import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarCost

/- BrickAuxStarFeeNat -/
section

/-! Integer cell bounds on the two- and four-dimensional prime grids.
Adapted from Goldbach-Proofs, WeakChenLi2026S2SieveLower.QuadFeeNat
(Apache-2.0). Round each cell upwards once in units of 10^(-12). -/

open Wang2.Tail (quadFee)
namespace EXBrick.Star

private def wNum (lo : ℕ → ℕ) (i : ℕ) : ℕ := (lo (i+1) - lo i)*10^10 + lo i
private def wDen (lo : ℕ → ℕ) (i : ℕ) : ℕ := lo i * 10^10

private def zNum (y : ℕ) : ℕ := y * 10^8 + 2400
private def zDen : ℕ := 2400 * 10^8

private def feeNum (y : ℕ) : ℕ :=
  (2400+y) * 10^6 * ((6015*zNum y+9*zDen) * zNum y)
private def feeDen (b : ℕ) : ℕ := 1600*b * (1000*zDen^2)

private lemma wt_eq {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (i : ℕ) :
    wt lo i = (wNum lo i : ℝ) / wDen lo i := by
  have ha : 0 < lo i := lt_of_lt_of_le (by rw [hg.first]; decide) (hg.mono (Nat.zero_le i))
  have hab := hg.mono (Nat.le_succ i)
  unfold wt wNum wDen
  push_cast [Nat.cast_sub hab]
  field_simp
  ring

private lemma feeNum_eq {b : ℕ} (hb : 0 < b) (y : ℕ) :
    quadFee ((b:ℝ)/10^6) ((y:ℝ)/800) = (feeNum y : ℝ) / feeDen (b) := by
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

namespace Tri

def feeNat (lo : ℕ → ℕ) (i j y : ℕ) : ℕ :=
  let num := wNum lo i * wNum lo j * feeNum y
  let den := wDen lo i * wDen lo j * feeDen (L lo i j)
  10^12 * num / den + 1

def cell (lo : ℕ → ℕ) (i j y : ℕ) : ℕ :=
  if skip lo i j y then 0 else feeNat lo i j y

theorem feeNat_bound {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (i j y : ℕ) :
    wt lo i * wt lo j * quadFee ((L lo i j:ℝ)/10^6) ((y:ℝ)/800) ≤
      (feeNat lo i j y : ℝ)/10^12 := by
  have hb : 0 < L lo i j := by unfold L; omega
  refine le_trans ?_ (round_le (wNum lo i * wNum lo j * feeNum y)
    (wDen lo i * wDen lo j * feeDen (L lo i j)))
  simp only [wt_eq hg,feeNum_eq hb,div_mul_div_comm,Nat.cast_mul,le_refl]

end Tri

namespace Five

def feeNat (lo : ℕ → ℕ) (i j k l y : ℕ) : ℕ :=
  let num := wNum lo i * wNum lo j * wNum lo k * wNum lo l * feeNum y
  let den := wDen lo i * wDen lo j * wDen lo k * wDen lo l * feeDen (L lo i j k l)
  10^12 * num / den + 1

def cell (lo : ℕ → ℕ) (i j k l y : ℕ) : ℕ :=
  if skip lo i j k l y then 0 else feeNat lo i j k l y

theorem feeNat_bound {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (i j k l y : ℕ) :
    wt lo i * wt lo j * wt lo k * wt lo l * quadFee ((L lo i j k l:ℝ)/10^6) ((y:ℝ)/800) ≤
      (feeNat lo i j k l y : ℝ)/10^12 := by
  have hb : 0 < L lo i j k l := by unfold L; omega
  refine le_trans ?_ (round_le (wNum lo i * wNum lo j * wNum lo k * wNum lo l * feeNum y)
    (wDen lo i * wDen lo j * wDen lo k * wDen lo l * feeDen (L lo i j k l)))
  simp only [wt_eq hg,feeNum_eq hb,div_mul_div_comm,Nat.cast_mul,le_refl]

end Five

end EXBrick.Star

end
