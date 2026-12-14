import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNTerms
noncomputable section
namespace MarkerConst.Numeric

variable {k w d : ℕ} {l h : ℤ} {z : ℝ} {p : List ℤ}
def floorCheck (n : ℤ) (p : List ℤ) (w d : ℕ) (l h : ℤ) :=
  n * ((den p*w:ℕ):ℤ) ≤ 1000000000 * d * area p l h
def ceilCheck (n : ℤ) (k : ℕ) (p : List ℤ) (w d : ℕ) (l h : ℤ) :=
  1000000000 * 250000^k * d * area p l h ≤ n * 249999^k * ((den p*w:ℕ):ℤ)
instance (n : ℤ) : Decidable (floorCheck n p w d l h) := by unfold floorCheck;infer_instance
instance (n : ℤ) : Decidable (ceilCheck n k p w d l h) := by unfold ceilCheck;infer_instance

lemma Cert.lower (t : Cert k z p w d l h) (hw : 0 < w) (n : ℤ)
    (hn : floorCheck n p w d l h) : (n:ℝ)/1000000000 ≤ z := by
  have hp : 0 < ((den p*w:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) hw)
  have he : (n:ℝ)*((den p*w:ℕ):ℝ) ≤ 1000000000 * d * (area p l h:ℝ) := by
    unfold floorCheck at hn
    exact_mod_cast hn
  unfold Cert at t
  apply le_trans _ t.le
  rw [div_le_div_iff₀ (by norm_num) hp]
  linarith only [he]

lemma Cert.upper (t : Cert k z p w d l h) (hw : 0 < w) (n : ℤ)
    (hn : ceilCheck n k p w d l h) : z ≤ (n:ℝ)/1000000000 := by
  have hp : 0 < ((den p*w:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) hw)
  have he : 1000000000 * (250000:ℝ)^k * d * (area p l h:ℝ) ≤
      n * (249999:ℝ)^k * ((den p*w:ℕ):ℝ) := by
    unfold ceilCheck at hn
    exact_mod_cast hn
  unfold Cert at t
  apply t.up.trans
  rw [R,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [he]
end MarkerConst.Numeric
