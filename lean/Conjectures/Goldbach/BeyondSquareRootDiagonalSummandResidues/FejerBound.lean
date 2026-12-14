import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Fejer
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FejerGroup

/- The no-wrap argument uses the same interval as MrtTt2018's
u3Pow8Real_interval_eq_u3GowersPow8 in CutSmallTransferenceGowers.
Here the shifts are integer differences, before passing to the cyclic group. -/
namespace GBDiag

noncomputable section
open Finset FejerGroup
open scoped BigOperators

namespace Fejer

variable {P : ℕ} [NeZero P] {N : ℕ}

omit [NeZero P] in
private lemma cast_inj (hP : 4 * N < P) :
    Set.InjOn (fun x : ℤ => (x : ZMod P)) (seg N) := by
  intro x hx y hy he
  obtain ⟨_, _⟩ := mem_Icc.mp hx
  obtain ⟨_, _⟩ := mem_Icc.mp hy
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub x y P).mp he
  have heq := Int.eq_zero_of_abs_lt_dvd he' (by rw [abs_lt]; omega)
  omega

private lemma lift_support (hP : 4 * N < P) (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0)
    {x : ℤ} (hl : -(3 * (N : ℤ)) ≤ x) (hr : x ≤ 4 * (N : ℤ)) :
    f ((x : ZMod P).val : ℤ) = f x := by
  let y : ℤ := (x : ZMod P).val
  have hd : (P : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y]
  by_cases h : x ∈ seg N ∨ y ∈ seg N
  · have hval := ZMod.val_lt (x : ZMod P)
    have he : |x-y| < (P : ℤ) := by
      simp only [seg, mem_Icc] at h
      rw [abs_lt]
      dsimp [y] at *
      omega
    exact congrArg f (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd he)).symm
  · exact (hf y (fun hy => h (Or.inr hy))).trans (hf x (fun hx => h (Or.inl hx))).symm

private lemma face_lift (hP : 4 * N < P) (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0)
    {x u v : ℤ} (hxl : -(N:ℤ) ≤ x) (hxr : x ≤ 2 * (N:ℤ))
    (hu : |u| ≤ N) (hv : |v| ≤ N) :
    squareFace (fun x : ZMod P => f (x.val : ℤ)) u v x = quad f x u v := by
  rw [abs_le] at hu hv
  unfold quad squareFace
  simp only [← Int.cast_add]
  rw [lift_support hP f hf (x := x) (by omega) (by omega),
      lift_support hP f hf (x := x+u) (by omega) (by omega),
      lift_support hP f hf (x := x+v) (by omega) (by omega),
      lift_support hP f hf (x := x+u+v) (by omega) (by omega)]

theorem cube_lift (hP : 4 * N < P) (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0)
    {u v z : ℤ} (hu : |u| ≤ N) (hv : |v| ≤ N) (hz : |z| ≤ N) :
    cube N f u v z = (P : ℝ) / N *
      corr (fun x : ZMod P => f (x.val : ℤ)) u v z := by
  let F := fun x : ZMod P => f (x.val : ℤ)
  let A := fun x : ZMod P => squareFace F u v x * squareFace F u v (x + z)
  have hs : (∑ x ∈ seg N, quad f x u v * quad f (x + z) u v) = ∑ x, A x := by
    calc
      _ = ∑ x ∈ seg N, A (x : ZMod P) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨_, _⟩ := mem_Icc.mp hx
        rw [abs_le] at hz
        dsimp only [A, F]
        rw [← Int.cast_add, face_lift hP f hf (by omega) (by omega) hu hv,
          face_lift hP f hf (by omega) (by omega) hu hv]
      _ = ∑ x ∈ (seg N).image (fun x : ℤ => (x : ZMod P)), A x :=
        (sum_image (cast_inj hP)).symm
      _ = _ := by
        refine sum_subset (subset_univ _) fun x _ hx => ?_
        have h : (x.val : ℤ) ∉ seg N := fun he =>
          hx (mem_image.mpr ⟨(x.val : ℤ), he, by simp⟩)
        simp only [A, F, squareFace, hf _ h, zero_mul]
  have hc := Fintype.card_mul_expect A
  rw [ZMod.card] at hc
  change (𝔼 x ∈ seg N, quad f x u v * quad f (x + z) u v) =
    (P : ℝ) / N * (𝔼 x, A x)
  rw [expect_eq_sum_div_card, card_seg, div_mul_eq_mul_div, hc, hs]

private lemma shift_mem {L M : ℕ} (hL : 0 < L) (hb : L * M ≤ N) {x : ℤ} (hx : x ∈ seg M) :
    (L : ℤ) * x ∈ seg N := by
  obtain ⟨hx₀, hx₁⟩ := mem_Icc.mp hx
  have ht : 0 < (L : ℤ) * x := by positivity
  exact mem_Icc.mpr ⟨by omega,
    (mul_le_mul_of_nonneg_left hx₁ (Int.natCast_nonneg L)).trans (by exact_mod_cast hb)⟩

private def move (P L : ℕ) (x : ℤ) : ZMod P := ((L : ℤ) * x : ℤ)

omit [NeZero P] in
private lemma move_inj {L M : ℕ} (hP : 4 * N < P) (hL : 0 < L) (hb : L * M ≤ N) :
    Set.InjOn (move P L) (seg M) := by
  intro x hx y hy h
  have he := cast_inj hP (shift_mem hL hb hx) (shift_mem hL hb hy) h
  exact mul_left_cancel₀ (by exact_mod_cast hL.ne') he

private lemma shift_bound {L M : ℕ} (hL : 0 < L) (hb : L * M ≤ N)
    {x y : ℤ} (hx : x ∈ seg M) (hy : y ∈ seg M) : |(L:ℤ)*(y-x)| ≤ N := by
  obtain ⟨_, _⟩ := mem_Icc.mp (shift_mem hL hb hx)
  obtain ⟨_, _⟩ := mem_Icc.mp (shift_mem hL hb hy)
  rw [mul_sub, abs_le]
  omega

omit [NeZero P] in
private lemma sample_eq (L M : ℕ) (g : ZMod P → ℝ) :
    sample (seg M) (move P L) g = Fejer L M (fun u => g (u : ZMod P)) := by
  unfold sample Fejer move
  simp_rw [mul_sub, Int.cast_sub]

private theorem cube_avg_lift {L₁ M₁ L₂ M₂ L₃ M₃ : ℕ}
    (hP : 4*N < P) (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (b₁ : L₁*M₁ ≤ N) (b₂ : L₂*M₂ ≤ N) (b₃ : L₃*M₃ ≤ N) :
    Fejer L₁ M₁ (fun u => Fejer L₂ M₂ (fun v => Fejer L₃ M₃ (cube N f u v))) =
      (P:ℝ) / N * sample (seg M₁) (move P L₁) (fun u =>
        sample (seg M₂) (move P L₂) (fun v =>
          sample (seg M₃) (move P L₃) (corr (fun x : ZMod P => f (x.val : ℤ)) u v))) := by
  simp_rw [sample_eq, Fejer.mul]
  refine Fejer.congr fun x₁ hx₁ y₁ hy₁ => Fejer.congr fun x₂ hx₂ y₂ hy₂ =>
    Fejer.congr fun x₃ hx₃ y₃ hy₃ => ?_
  exact cube_lift hP f hf (shift_bound h₁ b₁ hx₁ hy₁)
    (shift_bound h₂ b₂ hx₂ hy₂) (shift_bound h₃ b₃ hx₃ hy₃)

end Fejer

theorem fejer_cube_le {P : ℕ} [NeZero P] {N L₁ M₁ L₂ M₂ L₃ M₃ : ℕ}
    (hP : 4*N < P) (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (m₁ : 0 < M₁) (m₂ : 0 < M₂) (m₃ : 0 < M₃)
    (b₁ : L₁*M₁ ≤ N) (b₂ : L₂*M₂ ≤ N) (b₃ : L₃*M₃ ≤ N) :
    Fejer L₁ M₁ (fun u => Fejer L₂ M₂ (fun v => Fejer L₃ M₃ (cube N f u v))) ≤
      (P:ℝ) / N * (P / (M₁:ℝ) * (P / (M₂:ℝ) * (P / (M₃:ℝ) *
        MrtTt2018.u3Pow8Real (fun x : ZMod P => f (x.val : ℤ))))) := by
  rw [Fejer.cube_avg_lift hP f hf h₁ h₂ h₃ b₁ b₂ b₃]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh := sample_cube_le (fun x : ZMod P => f (x.val : ℤ))
    (Fejer.seg_nonempty m₁) (Fejer.seg_nonempty m₂) (Fejer.seg_nonempty m₃)
    (Fejer.move_inj hP h₁ b₁) (Fejer.move_inj hP h₂ b₂) (Fejer.move_inj hP h₃ b₃)
  simpa only [Fejer.card_seg] using hh

end
end GBDiag
