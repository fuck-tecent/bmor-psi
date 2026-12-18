import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Medium
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShort

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Mix.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- MiddleKind -/
section

/-!
Adapted from the Goldbach-Proofs contributors' modules
Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBMedium
and Conjectures.Goldbach.WeakChenLi2026S2SieveLower.MediumFactors, and
logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.MediumFactors
(Apache-2.0). The exceptional support is propagated through the cutoff
on the first factor before convolution with the second factor.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Wedge717

private lemma near_cut {H j : ℕ} {M : ℝ} {F G : Weight} (a b : ℕ)
    (h : r3Near H M j F G) : r3Near H M j (cut a b F) (cut a b G) := by
  refine ⟨h.1, fun n hn => ?_⟩
  rw [cut_apply, cut_apply]
  split
  · exact h.2 n hn
  · have := h.1
    simp only [abs_zero, implies_true, and_true, and_self]
    positivity

private lemma kind_near {H : ℕ} (hl : 1 ≤ Real.log H) (a b : ℕ) {F V W : Weight}
    (hf : Tame H 1 0 F) (hv : Tame H 2 1 V) (hw : Tame H 3 2 W) :
    r3Near H ((Real.log H)^6) 5 (cut a b (F*V)*W) (cut a b (r3Clean H F*V)*W) := by
  have hp := zero_le_one.trans hl
  have he := r3_clean_near hp (A:=F) (fun n hn => by simpa using hf n hn)
  have ht : r3Near H ((Real.log H)^2) 1 V V :=
    ⟨by positivity, fun n hn => ⟨hv _ hn, hv _ hn, fun _ => rfl⟩⟩
  have hu : r3Near H ((Real.log H)^3) 2 W W :=
    ⟨by positivity, fun n hn => ⟨hw _ hn, hw _ hn, fun _ => rfl⟩⟩
  rw [show (Real.log H)^6 = Real.log H * (Real.log H)^2 * (Real.log H)^3 by ring]
  exact (near_cut a b (he.mul ht)).mul hu

private theorem restored_price (J p : ℕ) (hm : meshPrice J (p+1)) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ i : Kind,
        Price H L p w a b c d (r3Clean H (centralLeaf H L i)) := by
  filter_upwards [hm, cancelling_kinds LFunction_eq_zero_re (fee J (pay (p+1))),
    logs.eventually_ge_atTop 2] with k hs hc hl H L h w hw a b c d hr i V W hv hW
  have he : 2 ≤ Real.log H := hl
  have ht : 1 ≤ Real.log H := by linarith
  have hh (f g : ℕ → ℝ) (hf : R4Kind f) (hg : R4Kind g) :
      |action H L w (cut a b (separated H L f g * V)*W)| ≤ save H (p+1) := by
    have hel : Eligible H L (rough H L f) (fine H L g) (r4RoughCoefficient H f) :=
      ⟨rough_tame ht hf L, fine_tame ht hg L, fun _ hy => fine_small hy,
        fun M j _ => window_interval h.scale L M j f,
        fun _ hx _ _ hq => raw_avoids hx hq⟩
    exact hs L h w hw a b c d hr _ _ _ hel (hc f hf) V W hv hW
  have hu : R4Kind r3U := Or.inl rfl
  have hm' : R4Kind r3Mu := Or.inr (Or.inl rfl)
  have hg : R4Kind r3Log := Or.inr (Or.inr rfl)
  have hj := save_mono ht (Nat.le_succ p)
  rw [restore]
  cases i
  · exact (hh _ _ hu hu).trans hj
  · exact (hh _ _ hm' hm').trans hj
  · change |action H L w (cut a b ((_+_)*V)*W)| ≤ _
    rw [add_mul, cut, keep_add, add_mul, action_add]
    exact (abs_add_le ..).trans ((add_le_add (hh _ _ hg hu) (hh _ _ hu hg)).trans
      (save_join he _))

theorem kind_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ i : Kind, Price H L p w a b c d (centralLeaf H L i) := by
  filter_upwards [restored_price J (p+1) (mesh_price J (p+1+1)), logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large, dyadic.eventually (r3_rare_card (thinPower (p+1)))]
    with k hs hl hh hc H L h w hw a b c d hr i V W hv hW
  have : R6Large H := hh
  have he : 16 ≤ Real.log H := hl
  have ht : 1 ≤ Real.log H := by linarith
  have hnear := kind_near ht a b (central_tame ht L i) hv hW.1
  have h₁ : Tame H 6 5 (cut a b (centralLeaf H L i*V)*W) := fun n hn => (hnear.2 n hn).1
  have h₂ : Tame H 6 5 (cut a b (r3Clean H (centralLeaf H L i)*V)*W) :=
    fun n hn => (hnear.2 n hn).2.1
  have hd := sparse (a:=p+1) h hw hl (h₁.increase ht (by decide) (by decide))
    (h₂.increase ht (by decide) (by decide)) _ hc fun n hn =>
      (hnear.2 n (mem_Ioc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le.trans h.high⟩)).2.2
  have hu := hs L h w hw a b c d hr i V W hv hW
  exact (by simpa only [H, sub_add_cancel] using
    (abs_add_le _ _).trans ((add_le_add hd hu).trans (save_join (by linarith : 2 ≤ Real.log H) p)))

end Wedge717
end

end

/- MiddleTheta -/
section

/-!
The medium prime term. The character estimate adapts the Goldbach-Proofs
contributors' PortWangRefinedOccupationAsymptoticUpperPremise.BrickShort
and PortWangSieveSbbSameBandPairLowerPremise.HBCharacter (Apache-2.0),
following logtrusoul's RoughSemiprimeJointTenth.ProductCount.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight clean save clean_apply)
open scoped Classical
noncomputable section
namespace Wedge717

open Dyadic2k.P3star
open private EXBrick.Brick.price_character EXBrick.Brick.tiny_prime_bound from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShort

private def thetaC (n : ℕ) : ℂ := BB.Count.thetaWeight n

private lemma thetaC_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ range (X+1), thetaC n * χ (n : ZMod q)) =
      ∑ p ∈ (range (X+1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [thetaC, BB.Count.theta_apply]
  split <;> simp [mul_comm]

private lemma thetaC_cancel (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, Cancel (2^k) u thetaC := by
  obtain ⟨C,hC,h⟩ := grh_primeWeighted_prefix_nonprincipal LFunction_eq_zero_re
  filter_upwards [casting.eventually_ge_atTop 2,logs.eventually_gt_atTop 0,
    casting.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (20/1000:ℝ))).eventually_ge_atTop 2),
    casting.eventually (abl_eventually_logPower_mul_le_rpow u (C:=1) (by norm_num)
      (η:=1) (by norm_num)),casting.eventually (abl_eventually_logPower_mul_le_rpow
      (u+2) (C:=72*(2*C)) (by positivity) (η:=10/1000) (by norm_num))]
    with k hh hl ht hr hs q _ χ hχ hq j a b hj hj' ha hab hb
  have h₂ : 2 ≤ a := by exact_mod_cast ht.trans ha
  have hu : (q:ℝ) ≤ ((2^k:ℕ):ℝ) := hq.trans (by simpa only [one_mul,Real.rpow_one] using hr)
  have : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hc := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right q j)).mp hχ
  have he : Ioc a b = Ico (a+1) (b+1) := by
    ext n
    rw [mem_Ioc,mem_Ico]
    omega
  rw [← sum_changeLevel_natCast,he,sum_Ico_eq_sub _ (Nat.succ_le_succ hab),thetaC_sum,thetaC_sum]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ _ hc b (h₂.trans hab)) (h _ _ hc a h₂)).trans ?_)
  have hp : 0 < 2*C := by positivity
  have h₁ := EXBrick.Brick.price_character hp hh hl (NeZero.pos q) hj h₂ hu hj' (hab.trans hb) ha hs
  have h₃ := EXBrick.Brick.price_character hp hh hl (NeZero.pos q) hj (h₂.trans hab) hu hj' hb
    (ha.trans (Nat.cast_le.mpr hab)) hs
  have h₄ := h₁.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))
  linarith only [h₃,h₄]

private lemma thetaC_eligible : ∀ᶠ k : ℕ in atTop, ∀ L,
    Eligible (2^k) L (clean L BB.Count.thetaWeight) 1 thetaC := by
  filter_upwards [logs.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large,dyadic.eventually_gt_atTop 1] with k hl ht hh hH L
  have : R6Large (2^k) := hh
  have hr : 1 < ((2^k:ℕ):ℝ) := by exact_mod_cast hH
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm : Tame (2^k) 1 0 ArithmeticFunction.vonMangoldt :=
      Wang2.Count.tame_mangoldt (2^k)
    exact (hm.kept Nat.Prime).kept (Nat.Coprime L)
  · intro n _
    rw [ArithmeticFunction.one_apply, pow_one, pow_zero, mul_one]
    split
    · simpa using hl
    · simpa using Real.log_natCast_nonneg (2^k)
  · intro n hn
    have he : n = 1 := by
      by_contra hne
      exact hn (ArithmeticFunction.one_apply_ne hne)
    rw [he,Nat.cast_one]
    exact Real.one_le_rpow hr.le (by norm_num)
  · intro W i _ n
    simp only [window_apply,r3_fiber_Ioc hH,clean_apply,hbMasked,thetaC,
      Nat.coprime_comm (m:=n),left,mem_Ioc]
    split_ifs <;> simp
  · intro n hn hb p hp hd
    have hnp : n.Prime := by
      by_contra hnp
      simp [clean_apply, BB.Count.theta_apply, hnp] at hn
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hnp).mp hd
    have hc := ((Nat.cast_le (α:=ℝ)).mpr (Nat.mem_primesLE.mp hp).1).trans
      (EXBrick.Brick.tiny_prime_bound ht)
    rw [heq] at hc
    exact (Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num : (1:ℝ)/1000000 < 0.024)).not_ge
      (hb.trans hc)

theorem prime_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d →
        Price H L p w a b c d (midTheta H L) := by
  filter_upwards [mesh_price J p, thetaC_eligible, thetaC_cancel (fee J (pay p))]
    with k hm he hf H L hL w hw a b c d hrect
  simpa only [midTheta,smooth,mul_one] using
    hm L hL w hw a b c d hrect _ _ _ (he L) hf

end Wedge717
end

end
