import Conjectures.Goldbach.Anon03Single.AsIBox
import Conjectures.Goldbach.Anon03Single.AsIReprPoint
import Conjectures.Goldbach.Anon03Single.AsIReprCount

open Finset
open scoped Classical
noncomputable section
namespace ASingle.TI

/-- For a positive output index all four coordinates of a contributing box
tuple divide that index. -/
private lemma boxes_dvd (z S W h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((box z S W h).filter (fun i => scale i ∣ n)).card ≤ n.divisors.card ^ 4 := by
  let D := n.divisors
  have hcard : (D ×ˢ D ×ˢ D ×ˢ D).card = n.divisors.card ^ 4 := by
    simp only [card_product, D]
    ring
  rw [← hcard]
  apply card_le_card
  intro i hi
  have hd := (mem_filter.mp hi).2
  have mem {d : ℕ} (h : d ∣ scale i) : d ∈ D :=
    Nat.mem_divisors.mpr ⟨dvd_trans h hd, Nat.ne_of_gt hn⟩
  simp only [mem_product]
  exact ⟨mem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
    mem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
    mem (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), mem (dvd_mul_left _ _)⟩

/-- Put the multiples of a fixed scale into one common interval. -/
private lemma sum_multiples {d : ℕ} (hd : 1 ≤ d) (X : ℕ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
    (∑ m ∈ Ioc 0 ((X - 1) / d), g (d * m)) ≤
      ∑ n ∈ Icc 1 X, if d ∣ n then g n else 0 := by
  let T := Ioc 0 ((X - 1) / d)
  have hinj : Set.InjOn (fun m => d * m) (T : Set ℕ) := by
    intro m _ n _ he
    exact Nat.mul_left_cancel hd he
  have hsub : T.image (fun m => d * m) ⊆ (Icc 1 X).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm' := mem_Ioc.mp hm
    have hle : d * m ≤ X - 1 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hm'.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm'.1, hle.trans (Nat.sub_le X 1)⟩,
      dvd_mul_right _ _⟩
  rw [← sum_filter, ← sum_image (f := g) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)

private lemma combos_norm_sub (z S W h X : ℕ) (F G : ℕ → ℂ) :
    ‖combos z S W h X F - combos z S W h X G‖ ≤
      ∑ n ∈ Icc 1 X, (((box z S W h).filter (fun i => scale i ∣ n)).card : ℝ) *
        ‖F (n - h) - G (n - h)‖ := by
  let g : ℕ → ℝ := fun n => ‖F (n - h) - G (n - h)‖
  unfold combos
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ box z S W h, ∑ n ∈ Icc 1 X, if scale i ∣ n then g n else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (wt_le i)).trans ?_
      exact (norm_sum_le _ _).trans (sum_multiples (scale_pos hi) X g fun _ => norm_nonneg _)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The exceptional positive differences contribute only via the square
divisors from P. The divisor multiplicity is taken before squaring. -/
lemma repr_error {X h z S W R : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) (hpr : ∀ p ∈ P, p.Prime)
    (F σ G : ℕ → ℂ) (hF : HitOne P F σ G) :
    ‖combos z S W h X F - combos z S W h X (repr P σ G)‖ ^ 2 ≤
      4 * (X:ℝ)^2 * Lg X ^ 257 / R := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (repr_count (h := h) hX hR P hP)
  refine (combos_norm_sub z S W h X F (repr P σ G)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  have hpt := repr_point hpr hF (n - h)
  simp only [show 1 ≤ n - h ↔ h < n by omega] at hpt
  by_cases he : h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h
  · rw [ite_eq_left he] at hpt ⊢
    have hcard : (((box z S W h).filter (fun i => scale i ∣ n)).card : ℝ) ≤
        (n.divisors.card : ℝ) ^ 4 := by
      exact_mod_cast boxes_dvd z S W h (hh.trans he.1.le)
    rw [mul_comm]
    exact mul_le_mul hpt hcard (Nat.cast_nonneg _) (by norm_num)
  · rw [ite_eq_right he] at hpt ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hpt

end ASingle.TI
end
