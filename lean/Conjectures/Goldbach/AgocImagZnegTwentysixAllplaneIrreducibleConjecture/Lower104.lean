import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.FineCDF
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Remainder104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset
open SieveCertificate (everyBelow everyBelow_spec subtotal subtotal_eq)
noncomputable section
namespace FineCert

def stage (j : ℕ) := 35935 + 750*j
def kNat (j : ℕ) := 1000000000000000000000000000 / (prob (stage j+1)-10000000000000000) + 1
def fee (j : ℕ) : ℝ := (kNat j:ℝ) / 1000000

def digitCheck (j : ℕ) : Bool :=
  Nat.blt 10000000000000000 (prob (stage j+1)) && Nat.ble (prob (stage j+1)) 1000000000000000000000

set_option maxRecDepth 32000 in
theorem digit_correct : everyBelow digitCheck 30 = true := by decide +kernel

theorem digit_bounds {j : ℕ} (h : j < 30) :
    10000000000000000 < prob (stage j+1) ∧ prob (stage j+1) ≤ 1000000000000000000000 := by
  have he := everyBelow_spec digit_correct j h
  rw [digitCheck,Bool.and_eq_true] at he
  simpa only [Nat.blt_eq,Nat.ble_eq] using he

theorem fee_bounds {j : ℕ} (h : j < 30) :
    0 < F (stage j) ∧ (F (stage j))⁻¹ ≤ fee j ∧ 1 ≤ fee j := by
  obtain ⟨hl,hu⟩ := digit_bounds h
  have hl' : (10000000000000000:ℝ) < prob (stage j+1) := by exact_mod_cast hl
  have hu' : (prob (stage j+1):ℝ) ≤ 1000000000000000000000 := by exact_mod_cast hu
  have hp : 0 < F (stage j) := by unfold F; linarith only [hl']
  have hq : F (stage j) ≤ 1 := by unfold F; linarith only [hu']
  have hx : (F (stage j))⁻¹ ≤ fee j := by
    have hmul : 1000000000000000000000000000 ≤
        (prob (stage j+1)-10000000000000000) * kNat j :=
      (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt hl)).le
    have he : (1000000000000000000000000000:ℝ) ≤
        (↑(prob (stage j+1)-10000000000000000:ℕ):ℝ) * kNat j := by exact_mod_cast hmul
    rw [Nat.cast_sub hl.le] at he
    push_cast at he
    rw [← one_div,div_le_iff₀ hp,fee,F]
    linarith only [he]
  refine ⟨hp,hx,le_trans ?_ hx⟩
  rw [← one_div,le_div_iff₀ hp,one_mul]
  exact hq

theorem F_tail : 1 - 1/25000 ≤ F 58435 := by
  have h : 999970000000000000000 ≤ prob (58435+1) := by decide +kernel
  have he : (999970000000000000000:ℝ) ≤ prob (58435+1) := by exact_mod_cast h
  unfold F
  linarith only [he]

def charge (j : ℕ) := (267401 + 5000*j) * (kNat j - 1000000)

set_option maxRecDepth 16000 in
theorem charge_ok : subtotal charge 30 ≤ 16330000000 := by decide +kernel

def jump (j : ℕ) : ℝ := (267401 + 5000*(j:ℝ))/7017201
def loss (j : ℕ) : ℝ := fee j - 1
theorem loss_nonneg {j : ℕ} (h : j < 30) : 0 ≤ loss j :=
  sub_nonneg.mpr (fee_bounds h).2.2

theorem main_budget : (∑ j ∈ range 30, jump j * loss j) ≤ 233/100000 := by
  have he (j : ℕ) (hj : j ∈ range 30) : jump j * loss j = (charge j:ℝ) / 7017201000000 := by
    have hx := loss_nonneg (mem_range.mp hj)
    unfold loss fee at hx
    have hl : 1000000 ≤ kNat j := by
      have hh : (1000000:ℝ) ≤ (kNat j:ℝ) := by linarith
      exact_mod_cast hh
    unfold jump loss fee charge
    rw [Nat.cast_mul,Nat.cast_sub hl]
    push_cast
    ring
  have hu : (subtotal charge 30:ℝ) ≤ 16330000000 := by exact_mod_cast charge_ok
  rw [sum_congr rfl he,← sum_div,subtotal_eq]
  linarith only [hu]

end FineCert
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

structure RangeBase (B : ℝ) : Prop where
  big : 100000000 ≤ B
  adj : ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L
  wtBound : ∀ L, (∑ p ∈ band B L, ell p * g p) ≤ 201/100 * max L 0

theorem base_large : ∀ᶠ B in atTop, RangeBase B := by
  filter_upwards [eventually_ge_atTop (100000000:ℝ),step_threshold,weighted_all] with B h a w
  exact ⟨h,a,w⟩

variable {z : R}
namespace Stage

variable (S : Stage z B)
def remaining (L M : ℝ) := survivors (S.x L) (mark z) (band B M)
def target (L : ℝ) := S.y L * factor B L
def deficit (L M : ℝ) :=
  S.y L * factor B M * (1 + 1/1000000 * factor B L) - S.remaining L M

structure Eligible (L : ℝ) : Prop where
  base : RangeBase B
  window : S.Ready L
  small : precision L * (factor B L)⁻¹^10 ≤ 1/1000000 * factor B L
  finite : Cumulative L

theorem eligible (h : RangeBase B) : ∀ᶠ L in atTop, S.Eligible L := by
  filter_upwards [S.ready,remainder h.big,cumulative] with L r e w
  exact ⟨h,r,e,w⟩

theorem target_pos (h : S.Eligible L) : 0 < S.target L :=
  mul_pos (S.positive h.window) (factor_pos S.threshold _)

theorem deficit_start (h : S.Eligible L) (hm : M ≤ B) :
    S.deficit L M ≤ S.target L / 500000 := by
  have hw := h.window
  have hl : 0 < L := by linarith [hw.1]
  have h₁ := S.level hw ∅ (empty_subset _) (by simp only [wt,sum_empty];positivity)
  rw [tally_empty,coeff,prod_empty,mul_one,mul_one,abs_le] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (total_remainder S.threshold h.small)
    (S.positive hw).le
  rw [deficit,target,remaining,factor_empty hm,band_empty hm,survivors_empty]
  linarith

end Stage

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

def budget (L : ℝ) : ℝ := 2649/250 * L
def radius (L M : ℝ) : ℝ := (budget L - M) / 2

variable {z : R}
namespace Stage
variable (S : Stage z B)

theorem deficit_step (h : S.Eligible L) {M' K₀ : ℝ}
    (hm : M ≤ L) (hn : M' ≤ M)
    (hc : (cdf g ell (band B M) (radius L M))⁻¹ ≤ 1 + K₀) :
    S.deficit L M ≤ S.deficit L M' + S.y L * (factor B M' - factor B M) * K₀ := by
  have hw := h.window
  have hu : 0 ≤ radius L M := by unfold radius budget;linarith [hw.1]
  have hy := S.positive hw
  have hp : 0 ≤ precision L := (exp_pos _).le
  have hs : Level (S.x L) (mark z) ell g (band B M) (S.y L) (precision L) (2649/250*L) :=
    fun a ha => S.level hw a (ha.trans (band_subset le_rfl hm))
  have h₁ := hs.slice (reg S.threshold M) (weights_nn _ _) hy.le hp hu
    (b := band B M) (d := band B M')
    (by intro i hi; unfold radius budget; linarith [(mem_band.mp hi).2.2])
    (Subset.refl _) (band_subset le_rfl hn)
  have hh : S.remaining L M' ≤ S.remaining L M +
      S.y L*(factor B M' - factor B M)*(1 + K₀ + 1/1000000 * factor B L) := by
    apply h₁.trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hc (sub_remainder S.threshold M hm h.small))
      (mul_nonneg hy.le (sub_nonneg.mpr (factor_anti S.threshold hn))))
  unfold deficit
  linarith only [hh]

end Stage

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

def Stable (B s r : ℝ) : Prop :=
  ∀ M : ℝ, B ≤ M → 1 - cdf g ell (band B M) ((s-1)/2*M) ≤ r

theorem stable_large :
    ∀ᶠ B in atTop, Stable B (4149/250) (1/25000) := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 cumulative
  filter_upwards [eventually_ge_atTop y,eventually_ge_atTop (2:ℝ)] with B hb hb' M hm
  have hw := hy M (hb.trans hm) B hb' 58435 (by decide) ((4149/250-1)/2*M)
    (by push_cast;linarith)
  exact sub_le_comm.mp (F_tail.trans hw)

theorem Stable.next {s r : ℝ} (h : Stable B s r)
    (hb : RangeBase B) (hs : 4149/250 ≤ s) (hr : 0 ≤ r) :
    Stable B (s+2) (r/3) := by
  intro M hm
  have hp : 0 < M := by linarith [hb.big]
  have hb' : 2 ≤ B := by linarith [hb.big]
  have hg := reg hb' M
  let u := (s-1)/2*M
  have ht := tail_recur hg (weights_nn _ _) M u (fun _ hi => (mem_band.mp hi).2.2)
  have hu : 7*M ≤ u + M := by
    unfold u
    linarith [mul_le_mul_of_nonneg_right hs hp.le]
  have h₁ := hb.wtBound M
  rw [max_eq_left hp.le] at h₁
  have h₂ : 0 ≤ 1-cdf g ell (band B M) u := sub_nonneg.mpr (cdf_le_one hg _ _)
  have h₃ : 0 ≤ 1-cdf g ell (band B M) (u+M) := sub_nonneg.mpr (cdf_le_one hg _ _)
  have h₄ := mul_le_mul h₁ (show 1-cdf g ell (band B M) u ≤ r from h M hm)
    h₂ (by positivity)
  rw [show (s+2-1)/2*M = u+M by unfold u;ring]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_right hu h₃,ht,h₄,mul_nonneg hp.le hr]

theorem inverse_stable {r f : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hf : 1-f ≤ r) : f⁻¹ ≤ 1 + 2*r := by
  have hp : 0 < f := by linarith
  rw [← one_div,div_le_iff₀ hp]
  nlinarith [mul_nonneg hr (show 0 ≤ f-1/2 by linarith)]

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

variable {s r : ℝ}

theorem scale_range (hl : 0 < L) (hs : 4149/250 ≤ s) :
    budget L / s ≤ L ∧ 5/6 * (budget L / s) ≤ budget L / (s+2) ∧
    budget L / (s+2) ≤ budget L / s := by
  have hp : 0 < s := by linarith
  have ht : 0 < budget L := by unfold budget;positivity
  refine ⟨?_,?_,div_le_div_of_nonneg_left ht.le hp (by linarith)⟩
  · rw [div_le_iff₀ hp]
    unfold budget
    linarith [mul_le_mul_of_nonneg_right hs hl.le]
  rw [← mul_div_assoc,div_le_div_iff₀ hp (by linarith)]
  linarith [mul_le_mul_of_nonneg_right hs ht.le]

theorem scale_radius (L : ℝ) (hs : 0 < s) :
    radius L (budget L / s) = (s-1)/2*(budget L/s) := by
  unfold radius
  field_simp

theorem tail_algebra {v w y : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hw : w ≤ 3/2*v) :
    y*w*(2*(r/3)) + y*(w-v)*(2*r) ≤ y*v*(2*r) := by
  linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hy hr)]

namespace Stage

variable {z : R} (S : Stage z B)

theorem tail_descent (h : S.Eligible L) (n : ℕ) (hs : 4149/250 ≤ s)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hw : Stable B s r)
    (hn : budget L ≤ B * (s+2*n)) :
    S.deficit L (budget L / s) ≤ S.target L / 500000 +
      S.y L * factor B (budget L / s) * (2*r) := by
  have hp : 0 < L := by linarith [h.window.1]
  have hy := S.positive h.window
  induction n generalizing s r with
  | zero =>
    have ht : budget L / s ≤ B := by
      rw [div_le_iff₀ (by linarith)]
      simpa using hn
    exact (S.deficit_start h ht).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_pos hy (factor_pos S.threshold _)).le (by positivity)))
  | succ n ih =>
    by_cases hm : budget L / s ≤ B
    · exact (S.deficit_start h hm).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_pos hy (factor_pos S.threshold _)).le (by positivity)))
    obtain ⟨hs₁,hs₂,hs₃⟩ := scale_range hp hs
    have hu : (cdf g ell (band B (budget L / s)) (radius L (budget L / s)))⁻¹ ≤
        1+2*r := by
      rw [scale_radius L (by linarith : 0 < s)]
      exact inverse_stable hr hr' (hw _ (le_of_not_ge hm))
    have hd := S.deficit_step h hs₁ hs₃ hu
    have hh := ih (by linarith : 4149/250 ≤ s+2) (by positivity : 0 ≤ r/3) (by linarith)
      (hw.next h.base hs hr) (by push_cast at hn;linarith only [hn])
    have hq := tail_algebra hy.le hr (h.base.adj _ _ hs₂ hs₃)
    linarith only [hd,hh,hq]

end Stage

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

def width (j : ℕ) : ℝ := 2649 / (2649 + 50*(j:ℝ))

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem width_zero : width 0 = 1 := by norm_num [width]
theorem width_anti : Antitone width := by
  intro i j h
  unfold width
  gcongr
theorem width_le (j : ℕ) : width j ≤ 1 := (width_anti (Nat.zero_le j)).trans_eq width_zero

theorem width_last (L : ℝ) : width 30 * L = budget L / (4149/250) := by
  unfold width budget
  push_cast
  ring

theorem jump_bound (j : ℕ) :
    (1/width (j+1))^2 - (1/width j)^2 < jump j := by
  simp only [width,jump,Nat.cast_add,Nat.cast_one,one_div,inv_div]
  linarith only [Nat.cast_nonneg (α := ℝ) j]

theorem width_mertens (hb : 2 ≤ B) (j : ℕ) :
    ∀ᶠ L in atTop, factor B (width (j+1)*L) - factor B (width j*L) ≤ jump j * factor B L := by
  have hu (i : ℕ) := ratio_limit hb (width_pos i) (width_le i)
  filter_upwards [((hu (j+1)).sub (hu j)).eventually_lt_const (jump_bound j)] with L h
  rw [← sub_div,div_lt_iff₀ (factor_pos hb L)] at h
  exact h.le

theorem width_mertens_last (hb : 2 ≤ B) :
    ∀ᶠ L in atTop, factor B (width 30 * L) ≤ 5/2*factor B L := by
  filter_upwards [(ratio_limit hb (width_pos 30) (width_le 30)).eventually_lt_const
    (by norm_num [width] : (1 / width 30)^2 < 5/2)] with L h
  exact ((div_lt_iff₀ (factor_pos hb L)).mp h).le

theorem width_radius (L : ℝ) (j : ℕ) :
    radius L (width j*L) = (2399+50*(j:ℝ))/500 * (width j*L) := by
  unfold radius budget width
  field_simp
  ring

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

theorem stage_lower (j : ℕ) :
    (stage j:ℝ) + 50 ≤ 7500 * ((2399+50*(j:ℝ))/500) := by
  unfold stage
  push_cast
  linarith

theorem width_loss (hb : 2 ≤ B) (hl : 0 < L) {j : ℕ} (hj : j < 30)
    (hf : Cumulative (width j*L)) :
    (cdf g ell (band B (width j*L)) (radius L (width j*L)))⁻¹ ≤ 1+loss j := by
  rw [loss,add_sub_cancel]
  obtain ⟨h₁,h₂,_⟩ := fee_bounds hj
  refine le_trans ?_ h₂
  rw [← one_div,← one_div (F (stage j))]
  exact one_div_le_one_div_of_le h₁ (hf _ hb (stage j) (by unfold stage; omega) _ (by
    rw [width_radius,← mul_assoc (7500:ℝ)]
    exact mul_le_mul_of_nonneg_right (stage_lower j) (mul_pos (width_pos j) hl).le))

theorem descent_steps (hb : 0 < B) (L : ℝ) :
    ∃ n : ℕ, budget L ≤ B * (4149/250 + 2*n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (budget L / B)
  refine ⟨n,?_⟩
  rw [div_lt_iff₀ hb] at hn
  linarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) n)]

namespace Stage

variable {z : R} (S : Stage z B)

theorem end_deficit (h : S.Eligible L) (hs : Stable B (4149/250) (1/25000))
    (hw : factor B (width 30*L) ≤ 5/2*factor B L) :
    S.deficit L (width 30*L) ≤ 21/100000 * S.target L := by
  obtain ⟨n,hn⟩ := descent_steps (by linarith [S.threshold] : 0 < B) L
  have hd := S.tail_descent h n le_rfl (by norm_num) (by norm_num) hs hn
  rw [← width_last] at hd
  have hx := S.target_pos h
  unfold target at hx hd ⊢
  linarith only [hx,hd,mul_le_mul_of_nonneg_left hw (S.positive h.window).le]

end Stage

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert

namespace Stage

variable {z : R} (S : Stage z B)

theorem step_width (h : S.Eligible L) {j : ℕ} (hj : j < 30)
    (hf : Cumulative (width j*L))
    (hj' : factor B (width (j+1)*L) - factor B (width j*L) ≤ jump j * factor B L) :
    S.deficit L (width j*L) - S.deficit L (width (j+1)*L) ≤
      S.target L * (jump j * loss j) := by
  have hl : 0 < L := by linarith [h.window.1]
  have h₁ := S.deficit_step h (mul_le_of_le_one_left hl.le (width_le j))
    (mul_le_mul_of_nonneg_right (width_anti (Nat.le_succ j)) hl.le)
    (width_loss S.threshold hl hj hf)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj' (S.positive h.window).le) (loss_nonneg hj)
  rw [target]
  linarith only [h₁,h₂]

theorem lower_of_steps (h : S.Eligible L)
    (ht : S.deficit L (width 30*L) ≤ 21/100000 * S.target L)
    (hw : ∀ j ∈ range 30, S.deficit L (width j*L) - S.deficit L (width (j+1)*L) ≤
      S.target L * (jump j * loss j)) :
    9974/10000 * S.target L ≤ S.remaining L L := by
  have hsum : (∑ j ∈ range 30, (S.deficit L (width j*L) - S.deficit L (width (j+1)*L))) ≤
      ∑ j ∈ range 30, S.target L * (jump j * loss j) := sum_le_sum hw
  rw [sum_range_sub' (fun j => S.deficit L (width j*L)),width_zero,one_mul,← mul_sum] at hsum
  have hb := hsum.trans (mul_le_mul_of_nonneg_left main_budget (S.target_pos h).le)
  rw [deficit,← target] at hb
  have hh := mul_pos (S.target_pos h) (factor_pos S.threshold L)
  linarith only [ht,hb,hh,S.target_pos h]

theorem lower (h : RangeBase B) (hs : Stable B (4149/250) (1/25000)) :
    ∀ᶠ L in atTop, 9974/10000 * S.target L ≤ S.remaining L L := by
  have hw : ∀ᶠ L in atTop, ∀ j ∈ range 30,
      Cumulative (width j*L) ∧
        factor B (width (j+1)*L) - factor B (width j*L) ≤ jump j * factor B L := by
    rw [eventually_all_finset]
    intro j _
    exact ((tendsto_id.const_mul_atTop (width_pos j)).eventually cumulative).and
      (width_mertens S.threshold j)
  filter_upwards [S.eligible h,width_mertens_last S.threshold,hw] with L hl hh hu
  exact S.lower_of_steps hl (S.end_deficit hl hs hh)
    (fun j hj => S.step_width hl (mem_range.mp hj) (hu j hj).1 (hu j hj).2)

end Stage

end Disc104.Fine
end
