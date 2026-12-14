import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radii.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Radii for the two logarithmic directions of the Birch–Bombieri family. -/
noncomputable section
namespace Dwork.Birch

variable (p : ℕ) [Fact p.Prime]

private def smallRadius (c : ℝ) : PosReal :=
  ⟨(p : ℝ) ^ (1 / (c * (p : ℝ))),
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _⟩

def rk : PosReal := smallRadius p 2
def rc : PosReal := smallRadius p 16
def rd : PosReal := smallRadius p 4
def rb : PosReal := PosReal.pow (rc p) p
def re : PosReal := PosReal.pow (rd p) p

lemma rk_val : (rk p).1 = (p : ℝ) ^ (1 / (2 * (p : ℝ))) := rfl
lemma rc_val : (rc p).1 = (p : ℝ) ^ (1 / (16 * (p : ℝ))) := rfl
lemma rd_val : (rd p).1 = (p : ℝ) ^ (1 / (4 * (p : ℝ))) := rfl

private lemma largeRadius_val (c : ℝ) :
    (PosReal.pow (smallRadius p c) p).1 = (p : ℝ) ^ (1 / c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  change ((p : ℝ) ^ (1 / (c * (p : ℝ)))) ^ p = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← div_div, div_mul_cancel₀ _ hp.ne']

lemma rb_val : (rb p).1 = (p : ℝ) ^ ((1 : ℝ) / 16) := largeRadius_val p 16
lemma re_val : (re p).1 = (p : ℝ) ^ ((1 : ℝ) / 4) := largeRadius_val p 4

private lemma smallRadius_gt {c : ℝ} (hc : 0 < c) : 1 < (smallRadius p c).1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Real.one_lt_rpow hp (one_div_pos.mpr (mul_pos hc (zero_lt_one.trans hp)))

lemma rk_gt : 1 < (rk p).1 := smallRadius_gt p (by norm_num : (0 : ℝ) < 2)
lemma rc_gt : 1 < (rc p).1 := smallRadius_gt p (by norm_num : (0 : ℝ) < 16)
lemma rd_gt : 1 < (rd p).1 := smallRadius_gt p (by norm_num : (0 : ℝ) < 4)
lemma rb_gt : 1 < (rb p).1 := one_lt_pow₀ (rc_gt p) (Fact.out : p.Prime).ne_zero
lemma re_gt : 1 < (re p).1 := one_lt_pow₀ (rd_gt p) (Fact.out : p.Prime).ne_zero

variable {p} (r : PosReal)

def xVar (a : ℂ_[p]) : TateDisk p r := (dworkGamma p ^ 2 * a) • (TateDisk.T ^ 3)
def yVar (b : ℂ_[p]) : TateDisk p r := (dworkGamma p ^ 2 * b) • TateDisk.T

lemma D_xVar (a : ℂ_[p]) : TateDisk.D (xVar r a) = (3 : ℂ_[p]) • xVar r a := by
  rw [xVar, map_smul, TateDisk.D_pow _ 2, TateDisk.D_T, ← pow_succ, smul_comm]
  norm_num

lemma D_yVar (b : ℂ_[p]) : TateDisk.D (yVar r b) = yVar r b := by
  rw [yVar, map_smul, TateDisk.D_T]

end Dwork.Birch
