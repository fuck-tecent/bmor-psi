import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.SieveBands
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.BandMean
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global

/-! The reciprocal densities telescope. The product of the remaining losses
is bounded uniformly in the number of bands by an exponential of a geometric sum. -/

noncomputable section
namespace ShortAP.Sieve
open Finset
variable {X d : ℕ}

def mass (X d : ℕ) : ℝ := ∏ j ∈ range X, bandMu j (ps X d j)

private theorem losses (X : ℕ) :
    (∏ j ∈ range X, (1+160*((4:ℝ)⁻¹)^(j+1))) ≤ 2^100 := by
  have hs : (∑ j ∈ range X, 160*((4:ℝ)⁻¹)^(j+1)) ≤ 160/3 := by
    simp only [pow_succ,← mul_sum, ← sum_mul, geom_sum_eq (by norm_num : (4:ℝ)⁻¹ ≠ 1)]
    have hp := pow_nonneg (by norm_num : (0:ℝ) ≤ (4:ℝ)⁻¹) X
    ring_nf at hp ⊢
    linarith
  calc
    _ ≤ ∏ j ∈ range X, Real.exp (160*((4:ℝ)⁻¹)^(j+1)) := by
      apply prod_le_prod₀ (by intros; positivity)
      intro j _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ j ∈ range X, 160*((4:ℝ)⁻¹)^(j+1)) := (Real.exp_sum _ _).symm
    _ ≤ 2^100 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]

private theorem dens_product (hx : 1 ≤ X) (hd : 2 ≤ d) :
    (∏ j ∈ range X, dens (ps X d j)) * cost (edge X d 0) = cost d := by
  have h (n : ℕ) :
      (∏ j ∈ range n, dens (ps X d j)) * cost (edge X d 0) = cost (edge X d n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,mul_comm _ (dens _),mul_assoc,ih,ps_cost hx]
  simpa only [edge_end X hd] using h X

theorem mass_bounds (hx : 1 ≤ X) (hd : 2 ≤ d) :
    cost d ≤ mass X d * cost (edge X d 0) ∧
      mass X d * cost (edge X d 0) ≤ cost d * 2^100 := by
  have h (j : ℕ) := bandMu_bounds (ps X d j) j (ps_prime X d j) (ps_dens hx hd j)
  have hp (j : ℕ) : 0 ≤ dens (ps X d j) :=
    (show (0:ℝ) ≤ 1/80 by norm_num).trans (ps_dens hx hd j)
  constructor
  · conv_lhs => rw [← dens_product hx hd]
    apply mul_le_mul_of_nonneg_right _ (cost_pos _).le
    exact prod_le_prod₀ (fun j _ => hp j) (fun j _ => (h j).1)
  · calc
      _ ≤ (∏ j ∈ range X, dens (ps X d j) * (1+160*((4:ℝ)⁻¹)^(j+1))) *
            cost (edge X d 0) := by
        apply mul_le_mul_of_nonneg_right _ (cost_pos _).le
        exact prod_le_prod₀ (fun j _ => (hp j).trans (h j).1) (fun j _ => (h j).2)
      _ = cost d * (∏ j ∈ range X, (1+160*((4:ℝ)⁻¹)^(j+1))) := by
        rw [prod_mul_distrib,mul_right_comm,dens_product hx hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (losses X) (cost_pos _).le

theorem mass_pos (hx : 1 ≤ X) (hd : 2 ≤ d) : 0 < mass X d :=
  pos_of_mul_pos_left ((cost_pos _).trans_le (mass_bounds hx hd).1) (cost_pos _).le

theorem mass_inv_upper (hx : 2 ≤ X) (hd : 2 ≤ d) (hdx : d ≤ X) :
    1 / mass X d ≤ 40 * (L X:ℝ) := by
  have h1 : 1 ≤ X := by omega
  have had : edge X d 0 ≤ X := by
    refine max_le hdx (Nat.floor_le_of_le ?_)
    calc
      rad X 0 ≤ rad X 0 ^ (2^60:ℕ) := le_self_pow₀ (rad_ge h1 _) (by positivity)
      _ = _ := rad_pow X 0
  have h2 := hd.trans (edge_ge X d 0)
  have hl : 1 ≤ L X := Nat.le_log_of_pow_le (by decide) (by simpa using hx)
  have hL : Real.log (X:ℝ) ≤ 2 * (L X:ℝ) := by
    have hh : (X:ℝ) ≤ 2^((L X)+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
    have he := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at he
    push_cast at he
    have hl' : 1 ≤ (L X:ℝ) := by exact_mod_cast hl
    nlinarith [Real.log_two_lt_d9]
  calc
    _ ≤ cost (edge X d 0) := by
      rw [div_le_iff₀ (mass_pos h1 hd),mul_comm]
      exact (cost_one _).trans (mass_bounds h1 hd).1
    _ ≤ _ := by
      have ha := (cost_bounds h2).2
      have hpos : 0 < (edge X d 0:ℝ) := by
        exact_mod_cast (show 0 < edge X d 0 by omega)
      linarith [Real.log_le_log hpos (by exact_mod_cast had : (edge X d 0:ℝ) ≤ X)]

private theorem log_edge (hx : 1 ≤ X) (hd : 2 ≤ d) :
    Real.log (X:ℝ) ≤ 2^61 * cost (edge X d 0) := by
  have h1 := rad_le_edge_sq X hd 0
  have h := Real.log_le_log (zero_lt_one.trans_le (rad_ge hx 0)) h1
  rw [Real.log_pow,rad,Real.log_rpow (by positivity),slope] at h
  norm_num at h
  linarith [(cost_bounds (hd.trans (edge_ge X d 0))).1]

theorem mass_inv_prime (hx : 2 ≤ X) (hd : 2 ≤ d) {n : ℕ} (hn : 0 < n) (hnx : n ≤ 2*X) :
    c0 * Real.log n / cost d ≤ 1 / mass X d := by
  have h1 : 1 ≤ X := by omega
  have hL : Real.log (n:ℝ) ≤ 2 * Real.log X := by
    have hh : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (show n ≤ X^2 by nlinarith)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hh
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h0 : c0 * Real.log n * (2:ℝ)^100 ≤ cost (edge X d 0) := by
    unfold c0
    linarith [log_edge h1 hd,cost_pos (edge X d 0)]
  rw [div_le_div_iff₀ (cost_pos d) (mass_pos h1 hd),one_mul]
  apply (mul_le_mul_iff_left₀ (cost_pos (edge X d 0))).mp
  rw [mul_assoc]
  calc
    _ ≤ c0 * Real.log n * (cost d * 2^100) :=
      mul_le_mul_of_nonneg_left (mass_bounds h1 hd).2 (mul_nonneg (by unfold c0; positivity) hlog)
    _ = cost d * (c0 * Real.log n * 2^100) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (cost_pos _).le

end ShortAP.Sieve
