import Conjectures.Goldbach.Ogp02GowersShort.Tighten

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def mild {N : ℕ} (a : ℕ) (κ : ℝ) (w : ZMod N → ℂ) : Prop :=
  ∀ x, ‖w (x+a) - w x‖ ≤ κ

def shortAv {N : ℕ} (H : ℕ) (w : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 t ∈ range H, w (x+t)

def highPart {N : ℕ} (H : ℕ) (w : ZMod N → ℂ) (x : ZMod N) :=
  (w x - shortAv H w x) / 2

omit [NeZero N] in
theorem mild.repeat {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (x : ZMod N) (t : ℕ) :
    ‖w (x+↑(a*t:ℕ)) - w x‖ ≤ t * κ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.cast_add,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*κ)]
    have h₁ := h (x+↑(a*n:ℕ))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w (x+↑(a*n:ℕ))) _).trans
    exact add_le_add h₁ ih

omit [NeZero N] in
theorem mild.multiple {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) {t : ℕ} (ht : a ∣ t) (x : ZMod N) :
    ‖w (x+t) - w x‖ ≤ t * κ := by
  by_cases ha : a = 0
  · simp [ha] at ht
    simp [ht]
  obtain ⟨n,rfl⟩ := ht
  exact (h.repeat x n).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero ha)) hκ)

omit [NeZero N] in
theorem mild.residue {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (x : ZMod N) (t : ℕ) :
    ‖w (x+t) - w (x+↑(Nat.mod t a : ℕ))‖ ≤ ((t/a : ℕ):ℝ) * κ := by
  have h' := h.repeat (x+↑(Nat.mod t a:ℕ)) (t/a)
  have he : Nat.mod t a + a * (t/a) = t := Nat.mod_add_div t a
  rwa [add_assoc,← Nat.cast_add,he] at h'

omit [NeZero N] in
theorem mild.short {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w) {H : ℕ}
    (hh : 0 < H) : mild a κ (shortAv H w) := by
  intro x
  unfold shortAv
  rw [← expect_sub_distrib]
  refine av_le (nonempty_range_iff.mpr hh.ne') ?_
  intro t _
  rw [add_right_comm]
  exact h _

omit [NeZero N] in
theorem mild.high {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w) {H : ℕ}
    (hh : 0 < H) : mild a κ (highPart H w) := by
  intro x
  unfold highPart
  rw [← sub_div,sub_sub_sub_comm,norm_div]
  norm_num
  linarith [norm_sub_le (w (x+a)-w x) (shortAv H w (x+a)-shortAv H w x),
    h x,h.short hh x]

omit [NeZero N] in
theorem high_bound {w : ZMod N → ℂ} (h : ∀ x, ‖w x‖ ≤ 1) (H : ℕ) (x : ZMod N) :
    ‖highPart H w x‖ ≤ 1 := by
  have h' : ‖shortAv H w x‖ ≤ 1 := av_one (fun _ _ => h _)
  rw [highPart,norm_div]
  norm_num
  linarith [norm_sub_le (w x) (shortAv H w x),h x]

theorem product_error {x y z t : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*z - y*t‖ ≤ ‖x-y‖ + ‖z-t‖ := by
  rw [show x*z-y*t = (x-y)*z + y*(z-t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hz)
    (mul_le_of_le_one_left (norm_nonneg _) hy)

theorem residue_avg {a L : ℕ} (ha : 0 < a) (hL : Nat.Coprime a L) (z : ℕ) (f : ℕ → ℂ) :
    (𝔼 j ∈ range a, f (Nat.mod (j*L+z) a)) = 𝔼 j ∈ range a, f j := by
  let t := fun j : ℕ => Nat.mod (j*L+z) a
  have ht (j) : t j < a := Nat.mod_lt _ ha
  have h_inj (i j : ℕ) (hi : i < a) (hj : j < a) (he : t i = t j) : i = j := by
    have h : i*L+z ≡ j*L+z [MOD a] := he
    exact ((h.add_right_cancel' z).cancel_right_of_coprime hL).eq_of_lt_of_lt hi hj
  let p : Fin a → Fin a := fun j => ⟨t j,ht _⟩
  have hp : Function.Injective p := by
    intro i j h
    exact Fin.ext (h_inj i j i.isLt j.isLt (congrArg Fin.val h))
  refine expect_bij (fun j _ => t j) (fun j _ => mem_range.mpr (ht _))
    (fun _ _ => rfl) (fun i hi j hj => h_inj i j (mem_range.mp hi) (mem_range.mp hj)) ?_
  intro j hj
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hp ⟨j,mem_range.mp hj⟩
  exact ⟨i,mem_range.mpr i.isLt,congrArg Fin.val hi⟩

omit [NeZero N] in
theorem mild.arithmetic {a L H z : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) (ha : 0 < a) (hL : Nat.Coprime a L) (hz : z ≤ H) (x : ZMod N) :
    ‖(𝔼 j ∈ range a, w (x+↑(j*L:ℕ)+z)) - (𝔼 j ∈ range a, w (x+j))‖ ≤
      ((L:ℝ)+H/a)*κ := by
  rw [← residue_avg ha hL z (fun j => w (x+j)),← expect_sub_distrib]
  refine av_le (nonempty_range_iff.mpr ha.ne') (fun j hj => ?_)
  rw [add_assoc,← Nat.cast_add]
  refine (h.residue x (j*L+z)).trans (mul_le_mul_of_nonneg_right ?_ hκ)
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (L:ℝ)]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right L (mem_range.mp hj).le) hz

omit [NeZero N] in
theorem mild.high_mean {a L H : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) (ha : 0 < a) (hL : Nat.Coprime a L) (hh : 0 < H) (x : ZMod N) :
    ‖𝔼 j ∈ range a, highPart H w (x+↑(j*L:ℕ))‖ ≤ ((L:ℝ)+H/a)*κ := by
  let C := 𝔼 j ∈ range a, w (x+j)
  let T := ((L:ℝ)+H/a)*κ
  have h₁ : ‖(𝔼 j ∈ range a, w (x+↑(j*L:ℕ))) - C‖ ≤ T := by
    simpa only [Nat.cast_zero,add_zero] using h.arithmetic hκ ha hL (Nat.zero_le H) x
  have h₂ : ‖(𝔼 j ∈ range a, shortAv H w (x+↑(j*L:ℕ))) - C‖ ≤ T := by
    unfold shortAv
    rw [expect_comm]
    conv_lhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hh.ne') C]
    rw [← expect_sub_distrib]
    exact av_le (nonempty_range_iff.mpr hh.ne') (fun z hz =>
      h.arithmetic hκ ha hL (mem_range.mp hz).le x)
  unfold highPart
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul,expect_sub_distrib,norm_mul,norm_inv]
  norm_num
  have h₃ := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 j ∈ range a, w (x+↑(j*L:ℕ))) C (𝔼 j ∈ range a, shortAv H w (x+↑(j*L:ℕ)))
  rw [norm_sub_rev C] at h₃
  simp only [Nat.cast_mul] at h₁ h₂ h₃
  change _ ≤ T
  linarith

end OGPWindow.High
