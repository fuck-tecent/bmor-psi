import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BWMarks
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary
open Debit
variable {x n d : ℕ}

def low (v : ℝ) := v ≤ β
def mid (v : ℝ) := ρ < v ∧ v ≤ β

lemma low_band : Band low := fun _ h _ hc => hc.trans h
lemma mid_band : Band mid := fun h h' hl hu => ⟨h.1.trans_le hl,hu.trans h'.2⟩

lemma expansion (x n : ℕ) :
    W x n = 1 - mark x 1 low n + mark x 2 mid n - mark x 3 low n := by
  simp only [mark_card,low,mid,W,singles,pairs,triples]
  congr 4
  congr 1

lemma row_weight (hx : Good x) (hd : 0 < d) :
    |∑ q ∈ row x d, residue x (d*q)*W x (d*q)| ≤ 385*cost x d := by
  have h₀ := row_residue hx hd
  have h₁ := mark_residue hx hd low_band 1
  have h₂ := mark_residue hx hd mid_band 2
  have h₃ := mark_residue hx hd low_band 3
  simp only [expansion,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans
  exact le_of_eq (by ring)

lemma cost_sum (hx : Good x) :
    ∑ d ∈ Icc 1 x, 385 * cost x d ≤ 3850 * x / (log x)^2 := by
  have hL := hx.hl
  have hS := ExceptionalModuli.sum_inv_nat_le_one_add_log x
    ((by norm_num : 1 ≤ 2).trans hx.hx)
  calc
    _ = 1925 * x / (log x)^3 * ∑ d ∈ Icc 1 x, 1/(d:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold cost
      ring
    _ ≤ 1925 * x / (log x)^3 * (2*log x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp;ring

theorem weighted_error : ∀ᶠ x : ℕ in atTop,
    |∑ n ∈ rough x, residue x n * W x n| ≤ 3850*x/(log x)^2 := by
  filter_upwards [good,eventually_context] with x hx h
  rw [rows_sum h]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun d hd => row_weight hx (mem_Icc.mp hd).1).trans (cost_sum hx))

def Z (x : ℕ) := (x:ℝ)/(2*log x)
def model (x : ℕ) := (∑ n ∈ rough x, b x n * W x n)/Z x
def plain (x : ℕ) := (∑ n ∈ rough x, W x n)/Z x
def scale (x : ℕ) := adapt x / series x

lemma exact_error (x : ℕ) :
    model x - scale x * plain x =
      (∑ n ∈ rough x, residue x n * W x n) / series x / Z x := by
  unfold model scale plain
  simp_rw [b_eq]
  rw [← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro n _
  unfold residue
  ring

theorem asymptotic_model : Tendsto (fun x : ℕ => model x - scale x * plain x) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℕ => (3850/constant)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_inf
  apply squeeze_zero_norm' _ hh
  filter_upwards [weighted_error,good] with x he hx
  have hL := hx.hl
  have hx' := hx.hx
  have hS := const_pos
  have hz : 0 < Z x := by unfold Z;positivity
  rw [Real.norm_eq_abs,exact_error,abs_div,abs_div,abs_of_pos hz,abs_of_pos (series_pos x)]
  apply (div_le_div_of_nonneg_right (div_le_div₀ (by positivity) he
    (mul_pos (by norm_num) hS) (series_lb x)) hz.le).trans
  unfold Z
  exact le_of_eq (by field_simp)

end Boundary
end
