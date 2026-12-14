import Conjectures.Goldbach.Ogp02GowersShort.DualDFT
import Conjectures.Goldbach.Ogp02GowersShort.Dirichlet
import Conjectures.Goldbach.Ogp02GowersShort.CRT

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def smooth (H q : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 t ∈ range H, g (x + q*t)

def energy (H q : ℕ) (g : ZMod N → ℂ) : ℝ :=
  𝔼 x, ‖smooth H q g x‖^2

def profile (A s H q : ℕ) (V : ℕ → ZMod N → ℂ) :=
  𝔼 h : Fin s → ZMod N, meanA A (fun a => energy H q (fun x => full s (V a) x h))

theorem energy_nonneg (H q : ℕ) (g : ZMod N → ℂ) : 0 ≤ energy H q g :=
  expect_nonneg (fun _ _ => sq_nonneg _)

theorem energy_one (H q : ℕ) {g : ZMod N → ℂ} (h : ∀ x, ‖g x‖ ≤ 1) :
    energy H q g ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  have hm : ‖smooth H q g x‖ ≤ 1 := av_one fun _ _ => h _
  simpa using pow_le_pow_left₀ (norm_nonneg _) hm 2

theorem energy_zero (A H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A 0 H q V = meanA A (fun a => energy H q (V a)) := by
  simp only [profile,full,Fintype.expect_const]

theorem energy_shift (H : ℕ) {f w : ZMod N → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, f x * shortAv H w x‖^2 ≤ energy H 1 f := by
  refine (smooth_corr hw).trans (le_of_eq ?_)
  unfold energy
  refine Fintype.expect_equiv (Equiv.addRight (-(H:ZMod N)+1)) _ _ ?_
  intro x
  simp only [smooth,shortAv,Nat.cast_one,one_mul,Equiv.coe_addRight,sub_eq_add_neg,add_assoc]

theorem coeff_shift (g : ZMod N → ℂ) (k t : ZMod N) :
    coeff (fun x => g (x+t)) k = coeff g k * star (character k t) := by
  rw [coeff,coeff,expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight t) _ _ (fun x => ?_)
  rw [Equiv.coe_addRight,character_add,mul_assoc,mul_assoc,← square,character_norm]
  simp

theorem coeff_smooth (H q : ℕ) (g : ZMod N → ℂ) (k : ZMod N) :
    coeff (smooth H q g) k =
      coeff g k * star (𝔼 t ∈ range H, OGPWindow.Arc.addPhase (q*fraction k*t)) := by
  rw [coeff,star_av,mul_expect]
  simp only [smooth,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl (fun t _ => ?_)
  have h := coeff_shift g k ((q:ZMod N)*t)
  have he : character k ((q:ZMod N)*t) = character ((q:ZMod N)*k) t := by
    unfold character
    ring_nf
  rw [he,dilate_rep] at h
  exact h

theorem energy_atom {e : ℝ} {q H : ℕ} (hh : 0 < H) (he : 0 ≤ e)
    (hs : 32*e*H ≤ 1) {g : ZMod N → ℂ} {k : ZMod N} (hn : near (q*fraction k) e) :
    (‖coeff g k‖/2)^2 ≤ energy H q g := by
  let P := fun t : ℕ => OGPWindow.Arc.addPhase (q*fraction k*t)
  have h₀ : ‖(𝔼 t ∈ range H, P t) - 1‖ ≤ 1/2 := by
    conv_lhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hh.ne') (1:ℂ)]
    rw [← expect_sub_distrib]
    refine av_le (nonempty_range_iff.mpr hh.ne') ?_
    intro t ht
    refine (near_multiple hn t).trans ?_
    have h' : (t:ℝ) ≤ H := by exact_mod_cast (mem_range.mp ht).le
    linarith [mul_le_mul_of_nonneg_left h' he]
  have h₁ : 1/2 ≤ ‖𝔼 t ∈ range H, P t‖ := by
    have := norm_le_norm_add_norm_sub (𝔼 t ∈ range H, P t) (1:ℂ)
    rw [norm_one] at this
    linarith
  have h₂ : ‖coeff g k‖/2 ≤ ‖coeff (smooth H q g) k‖ := by
    rw [coeff_smooth,norm_mul,norm_star]
    convert mul_le_mul_of_nonneg_left h₁ (norm_nonneg (coeff g k)) using 1
    ring
  refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
  have h₃ := cs univ (fun x => smooth H q g x * character k x)
  simpa only [coeff,energy,norm_mul,character_norm,mul_one] using h₃

end OGPWindow.High
