import Conjectures.Goldbach.PcSingleStepFourierMoments.Grid

namespace PCMom
open Real

theorem rising (f g : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hM : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => hg y (interior_subset hy))
  exact h0.ge.trans (hM (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem tr1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x/1) - sin x := by simpa using sub_nonneg.mpr (sin_le hx)

theorem tr2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2) := by
  refine rising (fun x => cos x - (1 - x^2/2)) _ (by norm_num) ?_ tr1
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2))) using 1
  norm_num
  ring

theorem tr3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6) := by
  refine rising (fun x => sin x - (x/1 - x^3/6)) _ (by norm_num) ?_ tr2
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6))) using 1
  norm_num
  ring

theorem tr4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24) - cos x) _ (by norm_num) ?_ tr3
  intro x
  convert! ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

theorem tr5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120) - sin x) _ (by norm_num) ?_ tr4
  intro x
  convert! (((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

theorem tr6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  refine rising (fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) _ (by norm_num) ?_ tr5
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720))) using 1
  norm_num
  ring

theorem tr7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040) := by
  refine rising (fun x => sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040)) _ (by norm_num) ?_ tr6
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040))) using 1
  norm_num
  ring

theorem tr8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) _ (by norm_num) ?_ tr7
  intro x
  convert! ((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

theorem tr9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) _ (by norm_num) ?_ tr8
  intro x
  convert! (((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  refine rising (fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) _ (by norm_num) ?_ tr9
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800))) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  refine rising (fun x => sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)) _ (by norm_num) ?_ tr10
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800))) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x) _ (by norm_num) ?_ tr11
  intro x
  convert! ((((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x) _ (by norm_num) ?_ tr12
  intro x
  convert! (((((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800)).add (((hasDerivAt_id' x).pow 13).div_const 6227020800)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

def scl (l u : ℕ) : ℕ :=
  ((39916800*D^10 + 332640*l^4*D^6 + 110*l^8*D^2) - (6652800*u^2*D^8 + 7920*u^6*D^4 + 1*u^10*D^0)) / (39916800*D^9)

theorem sclReal (l u : ℕ)  {x : ℝ}
    (hl : val l ≤ x) (hu : x ≤ val u) (hx : x ≤ π/2) :
    val (scl l u) ≤ sinc x := by
  have hp := (nn l).trans hl
  have hs : 0 ≤ sinc x := (sinc_pos (by rw [abs_of_nonneg hp]; linarith [pi_pos])).le
  have H : 1 - x^2/6 + x^4/120 - x^6/5040 + x^8/362880 - x^10/39916800 ≤ sinc x := by
    by_cases he : x = 0
    · norm_num [he]
    rw [sinc_of_ne_zero he,le_div_iff₀ (hp.lt_of_ne (Ne.symm he))]
    linarith only [tr11 x hp]
  have ha := nn l
  have hb := nn u
  have hh : 1 + val l^4/120 + val l^8/362880 - (val u^2/6 + val u^6/5040 + val u^10/39916800) ≤ sinc x := by
    linarith only [H,pow_le_pow_left₀ hp hu 2, pow_le_pow_left₀ ha hl 4, pow_le_pow_left₀ hp hu 6, pow_le_pow_left₀ ha hl 8, pow_le_pow_left₀ hp hu 10]
  let A := 39916800*D^10 + 332640*l^4*D^6 + 110*l^8*D^2
  let B := 6652800*u^2*D^8 + 7920*u^6*D^4 + 1*u^10*D^0
  have hd : 0 < 39916800*D^9 := by decide
  have hd' := dpos
  have hm : (A:ℝ) - B ≤ sinc x * (39916800*(D:ℝ)^10) := by
    unfold val at hh
    dsimp only [A,B]
    push_cast
    field_simp at hh
    linarith only [hh]
  by_cases he : B ≤ A
  · have ht := divfloor (A-B) (39916800*D^9)
    rw [Nat.cast_sub he] at ht
    push_cast at ht
    change val ((A-B)/(39916800*D^9)) ≤ _
    rw [val,div_le_iff₀ hd']
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 39916800*(D:ℝ)^9 by positivity)
    linarith only [ht,hm]
  · change val ((A-B)/(39916800*D^9)) ≤ _
    rwa [Nat.sub_eq_zero_of_le (by omega : A ≤ B),Nat.zero_div,vz]

def scu (l u : ℕ) : ℕ :=
  ((6227020800*D^12 + 51891840*u^4*D^8 + 17160*u^8*D^4 + 1*u^12*D^0) - (1037836800*l^2*D^10 + 1235520*l^6*D^6 + 156*l^10*D^2)) / (6227020800*D^11)+1

theorem scuReal (l u : ℕ)  {x : ℝ}
    (hl : val l ≤ x) (hu : x ≤ val u) (hx : x ≤ π/2) :
    sinc x ≤ val (scu l u) := by
  have hp := (nn l).trans hl
  have hs : 0 ≤ sinc x := (sinc_pos (by rw [abs_of_nonneg hp]; linarith [pi_pos])).le
  have H : sinc x ≤ 1 - x^2/6 + x^4/120 - x^6/5040 + x^8/362880 - x^10/39916800 + x^12/6227020800 := by
    by_cases he : x = 0
    · norm_num [he]
    rw [sinc_of_ne_zero he,div_le_iff₀ (hp.lt_of_ne (Ne.symm he))]
    linarith only [tr13 x hp]
  have ha := nn l
  have hb := nn u
  have hh : sinc x ≤ 1 + val u^4/120 + val u^8/362880 + val u^12/6227020800 - (val l^2/6 + val l^6/5040 + val l^10/39916800) := by
    linarith only [H,pow_le_pow_left₀ ha hl 2, pow_le_pow_left₀ hp hu 4, pow_le_pow_left₀ ha hl 6, pow_le_pow_left₀ hp hu 8, pow_le_pow_left₀ ha hl 10, pow_le_pow_left₀ hp hu 12]
  let A := 6227020800*D^12 + 51891840*u^4*D^8 + 17160*u^8*D^4 + 1*u^12*D^0
  let B := 1037836800*l^2*D^10 + 1235520*l^6*D^6 + 156*l^10*D^2
  have hd : 0 < 6227020800*D^11 := by decide
  have hd' := dpos
  have hm : sinc x * (6227020800*(D:ℝ)^12) ≤ (A:ℝ) - B := by
    unfold val at hh
    dsimp only [A,B]
    push_cast
    field_simp at hh
    linarith only [hh]
  have ht := divceil (A-B) hd
  have ht' : (A:ℝ)-B ≤ ((↑(A-B:ℕ)):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show A ≤ A-B+B by omega)
  push_cast at ht
  change _ ≤ val ((A-B)/(6227020800*D^11)+1)
  rw [val,le_div_iff₀ hd',Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 6227020800*(D:ℝ)^11 by positivity)
  linarith only [ht,ht',hm]

end PCMom
