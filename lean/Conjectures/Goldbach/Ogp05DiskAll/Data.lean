import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Disk
import Conjectures.Goldbach.Ogp04BoxesMain.Base

open Finset Filter Topology GaussianChen Real
open scoped Classical
noncomputable section
namespace GaussDisk

abbrev B := B2.Mult
abbrev U := B2.UnitsOK
def losses (X Q M T : ℝ) (f : Fn) (j : ℕ) : Set ℝ :=
  {s | ∃ (q : G) (χ : Fn) (m : ℤ) (t : ℝ),
    1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
    (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
    s = B2.twistLoss X f j χ m t}

def D (X Q M T : ℝ) (f : Fn) (j : ℕ) : ℝ := sInf (losses X Q M T f j)

def W := exp 1000
def b := 1/(200*1000*W)
def a := 1/(200*12*W)

theorem W_pos : 0 < W := exp_pos _
theorem W_one : 1 ≤ W := Real.one_le_exp (by norm_num)
theorem b_pos : 0 < b := by unfold b; have := W_pos; positivity
theorem b_le : b ≤ 1 := by
  unfold b
  rw [div_le_iff₀ (by have := W_pos; positivity)]
  linarith [W_one]

def corr (X : ℝ) (f g : Fn) (η q β : G) : ℂ :=
  ∑ z ∈ coset X q β, f z * g (z+η)

theorem corr_sum (X : ℝ) (f g : Fn) (η q β : G) :
    (∑' z : G, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0) =
      corr X f g η q β := by
  rw [tsum_eq_sum (s := coset X q β)]
  · refine sum_congr rfl fun z hz => if_pos (mem_coset.mp hz)
  · exact fun z hz => if_neg (mt mem_coset.mpr hz)

theorem corr_le {f g : Fn} (hf : B f) (hg : B g) (X : ℝ) (η q β : G) :
    ‖corr X f g η q β‖ ≤ ((coset X q β).card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans_eq (by simp)
  intro z _
  rw [norm_mul]
  simpa using mul_le_mul (hf.2.1 z) (hg.2.1 (z+η)) (norm_nonneg _) zero_le_one

structure Data (X L : ℝ) (f g : Fn) (j : ℕ) (η q : G) : Prop where
  hx : 3 ≤ X
  large : 1 < L
  scale : L ≤ log X ^ (1/200000 : ℝ)
  hf : B f
  hg : B g
  hu : U f j
  sep : 40 * log L ≤ D X (L^4) (4*L^30*√X + 20*log X) (4*L^30*√X + 20*log X) f j
  eta1 : 1 ≤ N η
  eta2 : N η ≤ L ^ (1/100 : ℝ)
  mod0 : q ≠ 0
  small : N q ≤ L ^ b

theorem D_mono {X Q M T Q' M' T' : ℝ} {f : Fn} {j : ℕ}
    (hq : 1 ≤ Q') (hm : 0 ≤ M') (ht : 0 ≤ T')
    (hQ : Q' ≤ Q) (hM : M' ≤ M) (hT : T' ≤ T)
    (hd : 0 < D X Q M T f j) : D X Q M T f j ≤ D X Q' M' T' f j := by
  have hb : BddBelow (losses X Q M T f j) := by
    by_contra nh
    rw [D, Real.sInf_of_not_bddBelow nh] at hd
    exact lt_irrefl _ hd
  apply le_csInf
  · refine ⟨_, 1, (fun _ => 1), 0, 0, by simp, by simpa, by simpa, by simpa,
      fun _ _ _ => rfl, fun _ _ => by simp, fun z hz => ?_, fun u _ => by simp, rfl⟩
    exact (hz (isCoprime_one_right)).elim
  · rintro s ⟨q, χ, m, t, h1, h2, h3, h4, hr⟩
    exact csInf_le hb ⟨q, χ, m, t, h1, h2.trans hQ, h3.trans hM, h4.trans hT, hr⟩

theorem log_scale {X L : ℝ} (hx : 3 ≤ X) (hl : 1 < L)
    (hs : L ≤ log X ^ (1/200000 : ℝ)) : L ^ (200000 : ℕ) ≤ log X := by
  have hp := log_pos (by linarith : 1 < X)
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ L) hs 200000).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num

theorem scale_power {X L : ℝ} (hx : 3 ≤ X) (hl : 1 < L)
    (hs : L ≤ log X ^ (1/200000 : ℝ)) (n : ℕ) :
    L^n ≤ log X ^ ((n:ℝ)/200000) := by
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ L) hs n).trans_eq ?_
  rw [← Real.rpow_mul_natCast (log_nonneg (by linarith : 1 ≤ X)), one_div, inv_mul_eq_div]

theorem bound_from_scale {X L : ℝ} (hx : 3 ≤ X) (hl : 1 < L)
    (hs : L ≤ log X ^ (1/200000 : ℝ)) : L ^ b ≤ X := by
  have hx' : 0 < X := by linarith
  have h := log_scale hx hl hs
  exact (Real.rpow_le_self_of_one_le hl.le b_le).trans <|
    (le_self_pow₀ hl.le (by decide : 200000 ≠ 0)).trans (h.trans (log_le_self hx'.le))
