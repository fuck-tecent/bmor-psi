import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BaseMomentWalk
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFullRange

/-!
Moments and affinity for translated binary walks. We use the first and
third moment estimates from the Goldbach-Proofs contributors in
BlueLinnikSubpowerTripleVariance.FullRange. The middle estimate uses
adjointness of translations at the immediately preceding and following steps.
-/

noncomputable section
open Finset GBLin.Alias
open scoped BigOperators
namespace Five.Base
open Aux Contract

section
variable {X ι : Type} [AddCommGroup X] [Fintype X] [Fintype ι] [Nonempty ι]

private theorem variance_eq (f : X → ℝ) (hf : (𝔼 x, f x) = 1) :
    (𝔼 x, (f x - 1)^2) = (𝔼 x, f x^2) - 1 := by
  simp only [sub_sq, mul_one, one_pow, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_const, ← mul_expect, hf]
  ring

private theorem middle (f : X → ℝ) (v : ι → X) (hf : (𝔼 x, f x) = 1)
    (h1 : (𝔼 x, (f x - 1)^2) ≤ 0.27915)
    (h3 : (𝔼 x, (d3 f v x - 1)^2) ≤ 0.01606) :
    (𝔼 x, (d2 f v x - 1)^2) ≤ 0.067 := by
  have h2 := (d2_mean f v).trans hf
  have hB := (back_mean (d2 f v) v).trans h2
  have h3' : (𝔼 x, (back (d2 f v) v x - 1)^2) ≤ 0.01606 := by
    rw [variance_eq _ hB, back_sq]
    have hr := (d2_mean (d2 f v) v).trans h2
    rwa [← variance_eq _ hr]
  have hc : (𝔼 x, (f x - 1) * (back (d2 f v) v x - 1)) =
      (𝔼 x, (d2 f v x - 1)^2) := by
    rw [variance_eq _ h2]
    simp only [sub_mul, mul_sub, one_mul, mul_one, expect_sub_distrib, Fintype.expect_const,
      ← dual f (d2 f v) v, hf, hB, sq]
    ring
  have ht : 0 ≤ 𝔼 x, (0.24^2 * (f x - 1)^2 + (back (d2 f v) v x - 1)^2 -
      0.48 * ((f x - 1) * (back (d2 f v) v x - 1))) := by
    refine expect_nonneg fun x _ => ?_
    linarith only [sq_nonneg (0.24 * (f x - 1) - (back (d2 f v) v x - 1))]
  rw [expect_sub_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, hc] at ht
  linarith only [h1,h3',ht]

private theorem sqrt_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u+v - 2 * Real.sqrt (u*v) ≤ 1.21*((u-1)^2+(v-1)^2) := by
  let t := Real.sqrt (u*v)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t^2 = u*v := Real.sq_sqrt (mul_nonneg hu hv)
  have hh : 2*t ≤ u+v := by
    nlinarith only [ht', sq_nonneg (u-v), hu, hv, ht]
  change u+v-2*t ≤ _
  rcases le_total 0 (1-1.21*t) with h|h
  · linarith only [mul_nonneg ht h, ht', sq_nonneg (121*(u+v)-171)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h,
      mul_nonneg (add_nonneg hu hv) (sub_nonneg.mpr hh), ht', sq_nonneg (u+v-2)]

private theorem affinity (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : (𝔼 x, f x) = 1) (hn : (𝔼 x, g x) = 1)
    (hv : (𝔼 x, (f x-1)^2) ≤ 0.067) (hw : (𝔼 x, (g x-1)^2) ≤ 0.01606) (n : X) :
    0.9497 ≤ 𝔼 x, Real.sqrt (f x * g (n-x)) := by
  have shift (G : X → ℝ) : (𝔼 x, G (n-x)) = 𝔼 x, G x :=
    Fintype.expect_equiv (Equiv.subLeft n) _ _ fun _ => rfl
  have h : (𝔼 x, (f x + g (n-x) - 2*Real.sqrt (f x*g (n-x)))) ≤
      𝔼 x, 1.21*((f x-1)^2+(g (n-x)-1)^2) :=
    expect_le_expect fun x _ => sqrt_gap (hf x) (hg _)
  rw [expect_sub_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, expect_add_distrib,
    shift g, shift (fun x => (g x-1)^2), hm, hn] at h
  linarith only [h,hv,hw]

end

variable {Q d : ℕ} [NeZero Q] [NeZero d]

theorem var1 (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (𝔼 x, (active Q d x - 1)^2) ≤ 0.27915 := by
  have he := D_sq Q d 1
  simp only [D_one, aliasD_mean_eq ho hs h2] at he
  have h := k11 Q.divisors (fun q hq => by
    have hd := Nat.dvd_of_mem_divisors hq
    exact ⟨Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hd),
      hs.squarefree_of_dvd hd⟩)
  rw [variance_eq _ (mean Q d), he]
  linarith only [h]

theorem var3 (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (𝔼 x, (d3 (active Q d) (aliasPos Q d) x - 1)^2) ≤ 0.01606 := by
  have he := D_sq Q d 3
  simp only [D_three] at he
  rw [variance_eq _ (mean3 Q d), he]
  linarith only [aliasD_mean_unrestricted ho hs h2]

theorem var2 (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (𝔼 x, (d2 (active Q d) (aliasPos Q d) x - 1)^2) ≤ 0.067 :=
  middle _ _ (mean Q d) (var1 ho hs h2) (var3 ho hs h2)

theorem var2_le (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (𝔼 x, (d2 (active Q d) (aliasPos Q d) x - 1)^2) ≤ 0.0671 :=
  (var2 ho hs h2).trans (by norm_num)

theorem hellinger (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) (n : ZMod Q) :
    0.9497 ≤ 𝔼 x, Real.sqrt (d2 (active Q d) (aliasPos Q d) x *
      d3 (active Q d) (aliasPos Q d) (n-x)) :=
  affinity _ _ (fun _ => expect_nonneg fun _ _ => active_nonneg Q d _)
    (fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => active_nonneg Q d _)
    (mean2 Q d) (mean3 Q d) (var2 ho hs h2) (var3 ho hs h2) n

end Five.Base
