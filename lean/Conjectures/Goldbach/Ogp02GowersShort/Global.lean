import Conjectures.Goldbach.Ogp02GowersShort.Basic
import Conjectures.Goldbach.Ogp02GowersShort.Minor

noncomputable section
namespace OGPWindow.Arc
open Finset
open scoped Classical

def linearSum (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, f n * addPhase (α*n)

theorem reindex (X : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, g n = ∑ j ∈ range X, g (j+1) := by
  symm
  refine sum_nbij' (fun j => j+1) (fun n => n-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩
  · intro n hn
    have := mem_Icc.mp hn
    exact mem_range.mpr (by omega)
  · intro j _
    omega
  · intro n hn
    have := mem_Icc.mp hn
    omega

theorem shift_error (g : ℕ → ℂ) (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) (X k : ℕ) :
    ‖(∑ n ∈ Icc 1 X, g n) - ∑ v ∈ Icc 1 X, g (v+k)‖ ≤ 2 * (k:ℝ) := by
  rw [reindex, reindex]
  have he : (∑ j ∈ range X, g (j+1)) + (∑ i ∈ range k, g (X+i+1)) =
      (∑ i ∈ range k, g (i+1)) + ∑ j ∈ range X, g (j+1+k) := by
    have h := sum_range_add (fun i => g (i+1)) X k
    rw [add_comm X k, sum_range_add] at h
    rw [← h]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [show k+j+1 = j+1+k by omega]
  have hdiff : (∑ j ∈ range X, g (j+1)) - (∑ v ∈ range X, g (v+1+k)) =
      (∑ j ∈ range k, g (j+1)) - ∑ i ∈ range k, g (X+i+1) := by
    linear_combination (norm := abel) he
  have small (b : ℕ) : ‖∑ i ∈ range k, g (b+i+1)‖ ≤ (k:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range k, (1:ℝ) := sum_le_sum fun _ _ => hg _ (by omega)
      _ = _ := by simp
  have small0 := small 0
  simp only [zero_add] at small0
  rw [hdiff,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add small0 (small X))

theorem shifted_to_global (X D : ℕ) (f : ℕ → ℂ) (hf : B f) (α : ℝ) :
    D * ‖linearSum X f α‖ ≤
      (∑ v ∈ Icc 1 X, ‖∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k)‖) + D * (2 * (D:ℝ)) := by
  let g := fun n : ℕ => f n * addPhase (α*n)
  let A := linearSum X f α
  let S := fun k : ℕ => ∑ v ∈ Icc 1 X, g (v+k)
  have hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1 := by
    intro n hn
    unfold g
    rw [norm_mul,phase_norm,mul_one]
    exact hf.1 _ hn
  have err : ‖∑ k ∈ Icc 1 D, (A - S k)‖ ≤ D * (2 * (D:ℝ)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Icc 1 D, 2 * (D:ℝ) := by
        refine sum_le_sum fun k hk => (shift_error g hg X k).trans ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hk).2) (by norm_num)
      _ = _ := by simp
  have up : ‖∑ k ∈ Icc 1 D, S k‖ ≤
      ∑ v ∈ Icc 1 X, ‖∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k)‖ := by
    unfold S
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    refine le_of_eq (sum_congr rfl fun v _ => ?_)
    have hv : (∑ k ∈ Icc 1 D, g (v+k)) =
        addPhase (α*v) * ∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold g
      rw [Nat.cast_add, mul_add, phase_add]
      ring
    rw [hv,norm_mul,phase_norm,one_mul]
  have eq : D * ‖linearSum X f α‖ =
      ‖(∑ k ∈ Icc 1 D, S k) + (∑ k ∈ Icc 1 D, (A - S k))‖ := by
    rw [← sum_add_distrib]
    simp [A]
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add up err)

theorem phase_minor (X : ℕ) (f : ℕ → ℂ) (hf : B f) (α R : ℝ)
    (hR : 10000 ≤ R) (hx : 16 ≤ X) (hlog : 2 * R ≤ Real.log X)
    (hminor : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ R^5 → ∀ a : ℤ,
      R^5 / ((X:ℝ)/R) < |α - (a:ℝ) / q|) :
    ‖linearSum X f α‖ ≤ 10000 * X * (Real.log R / R) := by
  have hX : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hX0 : (0:ℝ) < X := by linarith
  have hr : 0 < R := by linarith
  have hrl := Real.log_le_sub_one_of_pos hr
  have hr1 : 1 ≤ Real.log R := log_one (by linarith)
  let H := (X:ℝ)/R
  have hp : 0 < H := by unfold H; positivity
  have hrh : R ≤ Real.log H := by
    unfold H
    rw [Real.log_div hX0.ne' hr.ne']
    linarith
  have hh : 10 ≤ H := by linarith [Real.log_le_sub_one_of_pos hp]
  have hhx : H ≤ X := div_le_self hX0.le (by linarith)
  let D := ⌊H⌋₊
  have hdl : (D:ℝ) ≤ H := Nat.floor_le hp.le
  have hdh : H ≤ 2 * (D:ℝ) := by
    have := Nat.lt_floor_add_one H
    change H < (D:ℝ) + 1 at this
    linarith
  have hd : (0:ℝ) < D := by linarith
  have hdsc := discrete_minor (X:ℝ) H hh hhx f hf.1 hf.2 α (R^5) R (by positivity)
    hr rfl hrh hR hminor
  rw [Nat.floor_natCast] at hdsc
  have hb := (shifted_to_global X D f hf α).trans (add_le_add_left hdsc (D * (2 * (D:ℝ))))
  have herr : (D:ℝ) ≤ X * (Real.log R / R) := by
    apply hdl.trans
    unfold H
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hX0.le hr1) hr.le
  have hn : 0 ≤ X * (Real.log R / R) := hd.le.trans herr
  apply (mul_le_mul_iff_right₀ hd).mp
  apply hb.trans
  linarith only [mul_le_mul_of_nonneg_right hdh hn, mul_le_mul_of_nonneg_left herr hd.le,
    mul_nonneg hd.le hn]

end OGPWindow.Arc
