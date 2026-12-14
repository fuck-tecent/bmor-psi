import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-!
A bilinear bound and the accompanying order on quadratic forms.
The only entries tested by these forms are those on the given finite set.
-/

noncomputable section
namespace PrimeMid

open Finset

variable (A : Finset ℕ)

theorem B_one_one (H : Ker) :
    B A H 1 1 = ∑ a ∈ A, ∑ b ∈ A, H a b := by
  simp [B]

theorem B_one (f g : ℕ → ℝ) :
    B A 1 f g = (∑ a ∈ A, f a) * (∑ b ∈ A, g b) := by
  rw [sum_mul]
  simp [B, mul_sum]

theorem B_diag (f g : ℕ → ℝ) :
    B A diag f g = ∑ a ∈ A, f a * g a := by
  unfold B
  refine sum_congr rfl fun a ha => ?_
  simp [diag, ha]

theorem B_smul (c : ℝ) (H : Ker) (f g : ℕ → ℝ) :
    B A (c • H) f g = c * B A H f g := by
  simp only [B, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem B_smul_diag (T : ℝ) (f : ℕ → ℝ) :
    B A (fun a b => T * diag a b) f f = T * ∑ a ∈ A, f a ^ 2 := by
  change B A (T • diag) f f = _
  rw [B_smul, B_diag]
  simp only [sq]

theorem B_add (H J : Ker) (f g : ℕ → ℝ) :
    B A (H + J) f g = B A H f g + B A J f g := by
  simp only [B, Pi.add_apply, mul_add, sum_add_distrib]

theorem B_sub (H J : Ker) (f g : ℕ → ℝ) :
    B A (H - J) f g = B A H f g - B A J f g := by
  simp only [B, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem B_sum {ι : Type*} (s : Finset ι) (H : ι → Ker) (f g : ℕ → ℝ) :
    B A (∑ i ∈ s, H i) f g = ∑ i ∈ s, B A (H i) f g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, B_add, ih]

variable {A} {H H' D D' : Ker}

theorem B_congr (e : ∀ a ∈ A, ∀ b ∈ A, H a b = H' a b) (f g : ℕ → ℝ) :
    B A H f g = B A H' f g := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [e a ha b hb]

theorem Pos.one : Pos A 1 := by
  intro f
  rw [B_one]
  exact mul_self_nonneg _

theorem Pos.diag : Pos A diag := by
  intro f
  rw [B_diag]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem Pos.add (h : Pos A H) (h' : Pos A H') : Pos A (H + H') := by
  intro f
  rw [B_add]
  exact add_nonneg (h f) (h' f)

theorem Pos.smul (h : Pos A H) {c : ℝ} (hc : 0 ≤ c) : Pos A (c • H) := by
  intro f
  rw [B_smul]
  exact mul_nonneg hc (h f)

theorem Pos.congr (h : Pos A H) (e : ∀ a ∈ A, ∀ b ∈ A, H a b = H' a b) : Pos A H' := by
  intro f
  rw [← B_congr e]
  exact h f

theorem Dom.one : Dom A 1 1 := by
  intro f g
  rw [B_one, B_one, B_one]
  set x := ∑ a ∈ A, f a
  set y := ∑ b ∈ A, g b
  rcases le_total 0 (x*y) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (x-y)]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (x+y)]

theorem Dom.abs_B_le (h : Dom A H D) (f : ℕ → ℝ) :
    |B A H f f| ≤ B A D f f := by
  linarith only [h f f]

theorem Dom.abs_sum_le (h : Dom A H D) :
    |∑ a ∈ A, ∑ b ∈ A, H a b| ≤ B A D 1 1 := by
  rw [← B_one_one]
  exact h.abs_B_le 1

theorem Dom.pos (h : Dom A H D) : Pos A D :=
  fun f => (abs_nonneg _).trans (h.abs_B_le f)

theorem Dom.mono (h : Dom A H D) (e : ∀ f, B A D f f ≤ B A D' f f) : Dom A H D' :=
  fun f g => (h f g).trans (add_le_add (e f) (e g))

theorem Dom.mono_smul {c c' : ℝ} (h : Dom A H (c • D)) (hD : Pos A D)
    (hc : c ≤ c') : Dom A H (c' • D) := by
  refine h.mono fun f => ?_
  rw [B_smul, B_smul]
  exact mul_le_mul_of_nonneg_right hc (hD f)

theorem Dom.weaken (h : Dom A H D) {c : ℝ} (hc : 1 ≤ c) : Dom A H (c • D) := by
  refine h.mono fun f => ?_
  rw [B_smul]
  exact le_mul_of_one_le_left (h.pos f) hc

theorem Dom.congr (h : Dom A H D) (e : ∀ a ∈ A, ∀ b ∈ A, H a b = H' a b) :
    Dom A H' D := by
  intro f g
  rw [← B_congr e]
  exact h f g

theorem Dom.add (h : Dom A H D) (h' : Dom A H' D') : Dom A (H + H') (D + D') := by
  intro f g
  rw [B_add, B_add, B_add]
  linarith only [h f g, h' f g, abs_add_le (B A H f g) (B A H' f g)]

theorem Dom.sub (h : Dom A H D) (h' : Dom A H' D') : Dom A (H - H') (D + D') := by
  intro f g
  rw [B_sub, B_add, B_add]
  linarith only [h f g, h' f g, abs_sub (B A H f g) (B A H' f g)]

theorem Dom.smul (h : Dom A H D) (c : ℝ) : Dom A (c • H) (|c| • D) := by
  intro f g
  rw [B_smul, B_smul, B_smul, abs_mul, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h f g) (abs_nonneg _)

theorem Dom.diag_C {r : ℝ} {p : ℕ} (h : Dom A H (r • (diag * C p)))
    (hr : 0 ≤ r) (hp : 0 < p) : Dom A H (r • diag) := by
  have e : diag * C p = (1 - 1 / (p : ℝ)) • diag := by
    funext a b
    by_cases hab : a = b <;> simp [diag, C, hab]
  refine h.mono fun f => ?_
  rw [e, B_smul, B_smul, B_smul]
  apply mul_le_mul_of_nonneg_left _ hr
  exact mul_le_of_le_one_left (Pos.diag f) (sub_le_self _ (by positivity))

end PrimeMid
