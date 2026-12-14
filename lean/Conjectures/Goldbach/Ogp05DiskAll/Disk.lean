import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic

open Finset Filter Topology GaussianChen Real
open scoped Classical
noncomputable section
namespace GaussDisk

abbrev G := GaussianInt
abbrev ι := GaussianInt.toComplex
abbrev Fn := G → ℂ

def N (z : G) : ℝ := Zsqrtd.norm z

lemma N_nat (z : G) : N z = (gnorm z : ℝ) := by
  unfold N
  rw [← gnorm_coe_int z, Int.cast_natCast]

theorem N_sq (z : G) : N z = ‖ι z‖ ^ 2 :=
  (GaussianInt.intCast_real_norm z).trans (Complex.normSq_eq_norm_sq _)

theorem N_nn (z : G) : 0 ≤ N z := by rw [N_sq]; positivity

@[simp] theorem N_zero : N 0 = 0 := by simp [N_nat, gnorm_zero]
@[simp] theorem N_one : N 1 = 1 := by simp [N_nat, gnorm_one]
@[simp] theorem N_neg (z : G) : N (-z) = N z := by simp [N_nat, gnorm_neg]
theorem N_pos {z : G} (h : z ≠ 0) : 0 < N z := by
  rw [N_nat]; exact_mod_cast (gnorm_pos_iff z).2 h

theorem N_ge {z : G} (h : z ≠ 0) : 1 ≤ N z := by
  rw [N_nat]; exact_mod_cast (show 1 ≤ gnorm z from (gnorm_pos_iff z).2 h)

theorem N_mul (x y : G) : N (x*y) = N x * N y := by
  simp [N_nat, gnorm_mul]

theorem N_pow (x : G) (k : ℕ) : N (x^k) = N x ^ k := by
  simp [N_nat, gnorm_pow]

theorem N_prod {α : Type*} (s : Finset α) (f : α → G) :
    N (∏ a ∈ s, f a) = ∏ a ∈ s, N (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, N_mul, ih]

theorem N_dvd {x y : G} (h : y ≠ 0) (hd : x ∣ y) : N x ≤ N y := by
  rw [N_nat, N_nat]; exact_mod_cast gnorm_le_of_dvd h hd

theorem N_add (x y : G) : N (x+y) ≤ 2*(N x + N y) := by
  simp only [N_sq, map_add]
  nlinarith [sq_nonneg (‖ι x‖ - ‖ι y‖), pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (ι x) (ι y)) 2]

theorem N_sub (x y : G) : N (x-y) ≤ 2*(N x + N y) := by
  simpa [sub_eq_add_neg] using N_add x (-y)

def disk (X : ℝ) : Finset G := (gBall ⌊X⌋₊).filter fun z => N z ≤ X
def coset (X : ℝ) (q a : G) := (disk X).filter fun z => q ∣ z-a

theorem disk_eq {X : ℝ} (h : 0 ≤ X) : disk X = gBall ⌊X⌋₊ := by
  apply filter_true_of_mem
  intro z hz
  rw [N_nat]
  exact (Nat.cast_le.mpr (mem_gBall.mp hz)).trans (Nat.floor_le h)

@[simp] theorem mem_disk {X : ℝ} {z : G} : z ∈ disk X ↔ N z ≤ X := by
  rw [disk, mem_filter]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  rw [N_nat] at hz
  exact mem_gBall.mpr (Nat.le_floor hz)

@[simp] theorem mem_coset {X : ℝ} {q a z : G} :
    z ∈ coset X q a ↔ N z ≤ X ∧ q ∣ z-a := by simp [coset]

theorem coset_count {X : ℝ} (hX : 0 ≤ X) {q : G} (hq : q ≠ 0) (a : G) :
    |((coset X q a).card : ℝ) - π * X / N q| ≤
      10 * √(X / N q) + 33 := by
  have hq1 := N_ge hq
  have hp := N_pos hq
  have hc := congruence_disk_card ⌊X⌋₊ hq a
  rw [← N_nat, ← disk_eq hX] at hc
  change |((coset X q a).card : ℝ) - π * (⌊X⌋₊ : ℝ) / N q| ≤ _ at hc
  have hf := Nat.floor_le hX
  have hd := sqrt_le_sqrt (div_le_div_of_nonneg_right hf hp.le)
  have ht : π * X / N q - π * (⌊X⌋₊ : ℝ) / N q ≤ 4 := by
    rw [← sub_div, ← mul_sub, div_le_iff₀ hp]
    nlinarith [Nat.lt_floor_add_one X, pi_pos, pi_lt_four]
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf pi_pos.le) hp.le
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩

theorem disk_count {X : ℝ} (hX : 0 ≤ X) :
    |((disk X).card : ℝ) - π * X| ≤ 10 * √X + 33 := by
  simpa [coset] using coset_count hX one_ne_zero 0

theorem coset_le {X Y : ℝ} (hX : 0 ≤ X) {q : G} (hq : q ≠ 0)
    (a : G) (hY : 1 ≤ Y) (h : X / N q ≤ Y) :
    ((coset X q a).card : ℝ) ≤ 47 * Y := by
  have hx := div_nonneg hX (N_pos hq).le
  have hs : √(X / N q) ≤ Y :=
    (sqrt_le_sqrt h).trans (by nlinarith [sq_sqrt (by linarith : 0 ≤ Y)])
  have hm := (mul_le_mul_of_nonneg_left h pi_pos.le).trans
    (mul_le_mul_of_nonneg_right pi_lt_four.le (by linarith : 0 ≤ Y))
  rw [← mul_div_assoc] at hm
  linarith [(abs_le.mp (coset_count hX hq a)).2]

theorem disk_le {X : ℝ} (hX : 1 ≤ X) : ((disk X).card : ℝ) ≤ 47 * X := by
  simpa [coset] using coset_le (by linarith : 0 ≤ X) one_ne_zero 0 hX (by simp)

theorem disk_diff {X Y : ℝ} (hX : 0 ≤ X) (hY : X ≤ Y) :
    ((disk Y \ disk X).card : ℝ) ≤ 4 * (Y-X) + 20 * √Y + 66 := by
  have h : disk X ⊆ disk Y := fun _ hz => mem_disk.mpr ((mem_disk.mp hz).trans hY)
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  nlinarith [(abs_le.mp (disk_count (hX.trans hY))).2, (abs_le.mp (disk_count hX)).1,
    sqrt_le_sqrt hY, pi_lt_four]
