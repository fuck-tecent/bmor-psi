import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Fourier
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

/-!
An almost concentrated physical vector contributes at most the sampled
length times its norm. A concentrated Fourier vector contributes at most
its full Fourier norm. In either case Parseval controls the remainder.
-/

noncomputable section
namespace TFI
open Finset Real

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private lemma orbit_Cauchy {I : Type} (S : Finset I) (f : I → ℂ)
    {c B : ℝ} (hc : (S.card:ℝ) ≤ c)
    (he : ∑ j ∈ S, ‖f j‖^2 ≤ (q:ℝ) * B) :
    ∑ j ∈ S, ‖f j‖ ≤ √(q:ℝ) * (√c * √B) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun j => ‖f j‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [mul_left_comm,← Real.sqrt_mul (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  gcongr

private lemma orbit_physical (S : Finset (ZMod q)) (v : ZMod q → ℂ)
    (a : ZMod q) {B : ℝ} (ha : A v ≤ ‖v a‖^2 + B) :
    ∑ j ∈ S, ‖FT v j‖ ≤ (S.card:ℝ) * √(A v) +
      √(q:ℝ) * (√(S.card:ℝ) * √B) := by
  let f (j : ZMod q) := ∑ b ∈ univ.erase a, v b * ZMod.stdAddChar (j*b)
  have h1 : ‖v a‖ ≤ √(A v) :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun b => ‖v b‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  have h2 (j : ZMod q) : ‖FT v j‖ ≤ √(A v) + ‖f j‖ := by
    rw [FT,← sum_erase_add _ _ (mem_univ a),add_comm]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul,show ‖ZMod.stdAddChar (j*a)‖ = 1 from Circle.norm_coe _,mul_one]
    exact h1
  refine (sum_le_sum (fun j _ => h2 j)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl (orbit_Cauchy S f le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans ?_
  have hf := sum_norm_char_sq (univ.erase a) id (Set.injOn_id _) v
  change (∑ j, ‖f j‖^2) = _ at hf
  rw [hf,sum_erase_eq_sub (mem_univ a)]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ha) (by positivity)

private lemma orbit_frequency (S : Finset (ZMod q)) (v : ZMod q → ℂ)
    (j : ZMod q) {B : ℝ} (hj : A v ≤ ‖FT v j‖^2 / (q:ℝ) + B) :
    ∑ i ∈ S, ‖FT v i‖ ≤ √(q:ℝ) * √(A v) +
      √(q:ℝ) * (√(S.card:ℝ) * √B) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have h1 : ‖FT v j‖ ≤ √(q:ℝ) * √(A v) := by
    rw [← Real.sqrt_mul hq.le]
    apply Real.le_sqrt_of_sq_le
    rw [← sum_norm_FT_sq]
    exact single_le_sum (f := fun i => ‖FT v i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hsub : S ⊆ insert j (S.erase j) := by
    intro i hi
    by_cases hij : i = j
    · exact mem_insert.mpr (.inl hij)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hij,hi⟩))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [sum_insert (notMem_erase _ _)]
  refine add_le_add h1 (orbit_Cauchy (S.erase j) (FT v)
    (by exact_mod_cast card_le_card (erase_subset j S)) ?_)
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset_erase j (subset_univ S))
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_erase_eq_sub (mem_univ j),sum_norm_FT_sq]
  have hh := (le_div_iff₀ hq).mp (sub_le_iff_le_add.mpr hj)
  linarith

theorem orbit_weight (S : Finset (ZMod q)) (v : ZMod q → ℂ)
    {B : ℝ}
    (h : (∃ a, A v ≤ ‖v a‖^2 + B) ∨ (∃ j, A v ≤ ‖FT v j‖^2 / (q:ℝ) + B)) :
    ∑ i ∈ S, ‖FT v i‖ ≤ √(q:ℝ) * √(A v) + (S.card:ℝ) * √(A v) +
      √(q:ℝ) * (√(S.card:ℝ) * √B) := by
  rcases h with ⟨a,ha⟩ | ⟨j,hj⟩
  · exact (orbit_physical S v a ha).trans
      (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)
  · exact (orbit_frequency S v j hj).trans
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

end TFI
