import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Disk

open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace GaussDisk


theorem mem_sqrt {X : ℝ} (hx : 0 ≤ X) {z : G} :
    z ∈ disk X ↔ ‖ι z‖ ≤ √X := by
  rw [mem_disk,N_sq, ← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),sq_sqrt hx]

theorem disk_lower {X : ℝ} (hx : 0 ≤ X) (hs : 100 ≤ √X) :
    X ≤ ((disk X).card : ℝ) := by
  have h1 := (abs_le.mp (disk_count hx)).1
  have h2 := mul_le_mul_of_nonneg_right pi_gt_three.le hx
  nlinarith [mul_le_mul_of_nonneg_right hs (sqrt_nonneg X),sq_sqrt hx]

def misses (X : ℝ) (h : G) := (disk X).filter fun i => i+h ∉ disk X

theorem misses_count {X d : ℝ} (hx : 0 ≤ X) (hd : 1 ≤ d) (hdx : d ≤ √X)
    {h : G} (hh : ‖ι h‖ ≤ d) :
    ((misses X h).card : ℝ) ≤ 100*d*√X := by
  have hd0 := zero_le_one.trans hd
  have he : (√X-d)^2 ≤ X := (pow_le_pow_left₀ (sub_nonneg.mpr hdx)
    (sub_le_self _ hd0) 2).trans_eq (sq_sqrt hx)
  have inc : misses X h ⊆ disk X \ disk ((√X-d)^2) := by
    intro i hi
    obtain ⟨hi,hout⟩ := mem_filter.mp hi
    apply Finset.mem_sdiff.mpr
    refine ⟨hi, fun hsmall => hout ?_⟩
    rw [mem_sqrt (sq_nonneg _),sqrt_sq (sub_nonneg.mpr hdx)] at hsmall
    rw [mem_sqrt hx,map_add]
    exact (norm_add_le _ _).trans (by linarith)
  refine (Nat.cast_le.mpr (card_le_card inc)).trans ((disk_diff (sq_nonneg _) he).trans ?_)
  have hm := mul_le_mul_of_nonneg_right hd (sqrt_nonneg X)
  nlinarith [sq_sqrt hx, sq_nonneg d]

lemma sum_misses {X d C : ℝ} (hx : 0 ≤ X) (hd : 1 ≤ d) (hdx : d ≤ √X)
    {h : G} (hh : ‖ι h‖ ≤ d) {F : G → ℂ} (hc : 0 ≤ C) (hf : ∀ t, ‖F t‖ ≤ C) :
    ‖∑ t ∈ misses X h, F t‖ ≤ 100*d*√X*C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hf x)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (misses_count hx hd hdx hh) hc

lemma disk_translate {X d C : ℝ} (hx : 0 ≤ X) (hd : 1 ≤ d) (hdx : d ≤ √X)
    {h : G} (hh : ‖ι h‖ ≤ d) {F : G → ℂ} (hc : 0 ≤ C) (hf : ∀ t, ‖F t‖ ≤ C) :
    ‖(∑ t ∈ disk X, F (h+t)) - ∑ t ∈ disk X, F t‖ ≤ 200*d*√X*C := by
  have he : (∑ t ∈ (disk X).filter (fun t => t+h ∈ disk X), F (h+t)) =
      ∑ t ∈ (disk X).filter (fun t => t+(-h) ∈ disk X), F t := by
    refine sum_bij' (fun t _ => t+h) (fun t _ => t+(-h)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).2, by simpa using (mem_filter.mp ht).1⟩
    · intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).2, by simpa using (mem_filter.mp ht).1⟩
    · intros; simp
    · intros; simp
    · intros; rw [add_comm h]
  have he' : (∑ t ∈ disk X, F (h+t)) - ∑ t ∈ disk X, F t =
      (∑ t ∈ misses X h, F (h+t)) - ∑ t ∈ misses X (-h), F t := by
    rw [← sum_filter_add_sum_filter_not _ (fun t => t+h ∈ disk X) (fun t => F (h+t)),
      ← sum_filter_add_sum_filter_not _ (fun t => t+(-h) ∈ disk X) F,he]
    unfold misses
    abel
  rw [he']
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (sum_misses hx hd hdx hh hc (fun t => hf (h+t)))
    (sum_misses hx hd hdx (h:=-h) (by simpa using hh) hc hf)).trans_eq (by ring)

def sample (X Y : ℝ) (h : G) (F : G → ℂ) :=
  ∑ i ∈ disk Y, ∑ t ∈ disk X, if i+h ∈ disk Y then F (i+t) else 0

lemma sample_error {X Y d C : ℝ} (hx : 1 ≤ X) (hy : 0 ≤ Y)
    (hd : 1 ≤ d) (hdy : d ≤ √Y) (hyx : √Y ≤ √X)
    {h : G} (hh : ‖ι h‖ ≤ d) {F : G → ℂ} (hc : 0 ≤ C) (hf : ∀ t, ‖F t‖ ≤ C) :
    ‖sample X Y h F - (disk Y).card * (∑ t ∈ disk X, F t)‖ ≤
      (disk Y).card * (200*√Y*√X*C) + (100*d*√Y) * (47*X*C) := by
  let U := (disk Y).filter (fun i => i+h ∈ disk Y)
  let V := misses Y h
  have hu : ∀ i ∈ U, ‖(∑ t ∈ disk X, if i+h ∈ disk Y then F (i+t) else 0) -
      ∑ t ∈ disk X, F t‖ ≤ 200*√Y*√X*C := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    simp only [he,ite_true]
    exact disk_translate (zero_le_one.trans hx) (hd.trans hdy) hyx ((mem_sqrt hy).mp hi) hc hf
  have hv : ∀ i ∈ V, ‖(∑ t ∈ disk X, if i+h ∈ disk Y then F (i+t) else 0) -
      ∑ t ∈ disk X, F t‖ ≤ 47*X*C := by
    intro i hi
    have he := (mem_filter.mp hi).2
    simp only [he, ite_false, sum_const_zero,zero_sub,norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hf x)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (disk_le hx) hc
  unfold sample
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib,
    ← sum_filter_add_sum_filter_not _ (fun i => i+h ∈ disk Y)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact (sum_le_sum hu).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset ..)))
        (by positivity))
  · apply (norm_sum_le _ _).trans
    exact (sum_le_sum hv).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (misses_count hy hd hdy hh)
        (by have := zero_le_one.trans hx; positivity))
