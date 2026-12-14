import Conjectures.Goldbach.PcSingleStepFourierMoments.Trig

namespace PCMom
open Real

noncomputable def S (x : ℝ) := |sin (π*x)|
theorem sn (x : ℝ) : 0 ≤ S x := abs_nonneg _
theorem su (x : ℝ) : S x ≤ 1 := abs_sin_le_one _
theorem sneg (x : ℝ) : S (-x) = S x := by simp [S]
theorem speriod (x : ℝ) (k : ℤ) : S (x+k) = S x := by
  rw [S,S,mul_add,mul_comm π (k:ℝ),sin_add_int_mul_pi,abs_mul,abs_zpow]
  norm_num

def foldN (n : ℕ) := min (Nat.mod n D) (D - Nat.mod n D)
theorem foldAux (n : ℕ) : S (val n) = sin (π*val (foldN n)) ∧ val (foldN n) ≤ 1/2 := by
  let k := Nat.mod n D
  have hk : k ≤ D := (Nat.mod_lt n (by decide : 0 < D)).le
  have he : val n = val k + ((↑(n/D:ℕ):ℤ):ℝ) := by
    conv => lhs; rw [← Nat.mod_add_div n D,va,mul_comm D,vm,vd,mul_one]
    rw [Int.cast_natCast]
    rfl
  have hle := vle hk
  rw [vd] at hle
  have hnn := nn k
  rw [he,speriod,S,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (mul_le_of_le_one_right pi_pos.le hle))]
  change _ = sin (π*val (min k (D-k))) ∧ val (min k (D-k)) ≤ _
  rw [vmin,vs hk,vd]
  rcases le_total (val k) (1-val k) with h|h
  · rw [min_eq_left h]
    exact ⟨rfl,by linarith⟩
  · rw [min_eq_right h,mul_sub,mul_one,sin_pi_sub]
    exact ⟨rfl,by linarith⟩

def pl := 31415926535
def pu := 31415926536
theorem pl_le : val pl ≤ π := by
  norm_num [val,pl,D]
  linarith [pi_gt_d20]
theorem pu_ge : π ≤ val pu := by
  norm_num [val,pu,D]
  linarith [pi_lt_d20]

def sinL (n : ℕ) :=
  let k := foldN n
  md (md pl k) (scl (md pl k) (mu pu k))
def sinU (n : ℕ) :=
  let k := foldN n
  mu (mu pu k) (scu (md pl k) (mu pu k))

theorem smul (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem sinBounds (n : ℕ) : val (sinL n) ≤ S (val n) ∧ S (val n) ≤ val (sinU n) := by
  obtain ⟨he,hf⟩ := foldAux n
  let k := foldN n
  let x := π*val k
  have hl : val (md pl k) ≤ x := mulLo pl_le le_rfl
  have hu : x ≤ val (mu pu k) := mulHi pu_ge le_rfl (nn _)
  have hp := (nn _).trans hl
  have ht : x ≤ π/2 := by unfold x k; nlinarith [pi_pos]
  have hs := sclReal _ _ hl hu ht
  rw [he,← smul]
  exact ⟨mulLo hl hs,mulHi hu (scuReal _ _ hl hu ht) ((nn _).trans hs)⟩

def errN (l u : ℕ) := mu pu (u-l)
def sLo (l u : ℕ) := sinL l - errN l u
def sHi (l u : ℕ) := min D (sinU l + errN l u)
theorem sBox {l u : ℕ} {x : ℝ} (hl : val l ≤ x) (hu : x ≤ val u) :
    val (sLo l u) ≤ S x ∧ S x ≤ val (sHi l u) := by
  have h : |S x - S (val l)| ≤ val (errN l u) := by
    refine (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [← mul_sub,abs_of_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hl))]
    exact mulHi pu_ge ((sub_le_sub hu (le_refl (val l))).trans (subHi _ _)) (sub_nonneg.mpr hl)
  obtain ⟨h₁,h₂⟩ := sinBounds l
  rw [abs_le] at h
  unfold sLo sHi
  rw [vmin,vd,va]
  exact ⟨subLo (sn _) (by linarith),le_min (su _) (by linarith)⟩

end PCMom
