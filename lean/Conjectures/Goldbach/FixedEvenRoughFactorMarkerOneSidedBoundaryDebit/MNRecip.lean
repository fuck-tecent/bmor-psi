import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNEval
noncomputable section
namespace MarkerConst.Numeric

def R : ℝ := 250000 / 249999
def q (t : ℝ) := 100000 * ev Q (100000*t) / E
def T (x : ℝ) := 2*x^2 - 1
def H (t : ℝ) := T (T (T ((200000*t-116630)/83370)))
lemma Rpos : 0 < R := by norm_num [R]
lemma νpos : 0 < ν := by norm_num [ν]
lemma Epos : 0 < (E:ℝ) := by norm_num [E]

lemma Tmap {x : ℝ} (h : |x| ≤ 1) : |T x| ≤ 1 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  rw [T,abs_le]
  constructor <;> nlinarith only [hs,sq_nonneg x]

set_option maxHeartbeats 2000000 in
lemma cheb (t : ℝ) : t*q t = 1-H t^2/(H 0)^2 := by
  norm_num [q,H,T,Q,E,ev]
  ring

lemma reciprocal {t : ℝ} (ha : ν ≤ t) (hb : t ≤ 1) :
    0 ≤ q t ∧ q t ≤ 1/t ∧ 1/t ≤ R*q t := by
  have ht := νpos.trans_le ha
  unfold ν at ha
  have hy : |H t| ≤ 1 := by
    apply Tmap
    apply Tmap
    apply Tmap
    rw [abs_le]
    constructor <;> linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hh
  have hp : 250000 ≤ (H 0)^2 := by norm_num [H,T]
  have hg : H t^2 / H 0^2 ≤ 1/250000 :=
    div_le_div₀ (by norm_num) (by linarith only [hh]) (by norm_num) hp
  have hl : 249999/250000 ≤ t*q t := by rw [cheb];linarith
  have hu : t*q t ≤ 1 := by rw [cheb];exact sub_le_self _ (by positivity)
  refine ⟨nonneg_of_mul_nonneg_right (by linarith only [hl]) ht,?_,?_⟩
  · rw [le_div_iff₀ ht,mul_comm];exact hu
  rw [div_le_iff₀ ht,R]
  linarith only [hl]
end MarkerConst.Numeric
