import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Vaughan

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Long.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- PairLong -/
section

/-!
A pair of long factors with two small cofactors. Adapted from the
Goldbach-Proofs contributors' PortWangSieveSbbSameBandPairLowerPremise.HBLong,
WeakChenLi2026S2SieveLower.LongFactors (64cc7901a8629e7d3865e45143b165b6924d9e6c)
and logtrusoul's RoughSemiprimeJointTenth.LongFactors
(535756d182695a46dcc52db63def774131db933d), Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight save Capped)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Wedge717
namespace PairLong

variable {H k L a b c d : ℕ} {V W X : Weight}

private def SmallPart (H L : ℕ) (V : Weight) : Prop :=
  Wang2.Pack.Unit L V ∧ Tame H 5 4 V ∧ Capped H 0.05 V

private theorem tiny_cap (H L : ℕ) (A : Weight) : Capped H bottom (tiny H L A) := by
  intro n hn
  exact ⟨by positivity,(Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hn).1).2).trans
    (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^bottom))⟩

private theorem split_long [R6Large H] (hl : 1 ≤ Real.log H)
    (h : X = w1 H L ∨ X = w2 H L) :
    ∃ A V : Weight, X = big H L A * V ∧ R3Increasing A ∧ SmallPart H L V := by
  have ht : Tame H 1 0 (tiny H L (basic .mob)) := ((basic_tame hl .mob).kept _).kept _
  have hm := tiny_cap H L (basic .mob)
  rcases h with rfl | rfl
  · refine ⟨basic .loga,tiny H L (basic .mob),rfl,r3_log_increasing,smooth_unit _ _ _ _,
      ht.increase hl (by decide) (by decide),?_⟩
    exact fun n hn => (hm n hn).raise (by norm_num [bottom])
  have hΛ : Tame H 1 0 vonMangoldt := by
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,pow_one,pow_zero,mul_one]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hu))
  have hΛ' : Tame H 1 0 (tiny H L vonMangoldt) := (hΛ.kept _).kept _
  refine ⟨basic .plain,tiny H L vonMangoldt * tiny H L (basic .mob),rfl,r3_zeta_increasing,
    (smooth_unit _ _ _ _).times (smooth_unit _ _ _ _),
    (hΛ'.mul ht).increase hl (by decide) (by decide),?_⟩
  exact fun n hn => ((tiny_cap H L vonMangoldt).times hm n hn).raise (by norm_num [bottom])

private theorem small_sum [R6Large H] (s : R6Slow H k 1) (hv : SmallPart H L V)
    {B : ℝ} {f : ℕ → ℝ} (hf : ∀ v ∈ Ioc 0 H, R6Up H |f v| B) :
    R6Up H |∑ v ∈ Ioc 0 H, V v * f v| (0.05 + (10*r6ι+B)) := by
  let S := (Ioc 0 H).filter fun v => V v ≠ 0
  have he : (∑ v ∈ S, V v * f v) = ∑ v ∈ Ioc 0 H, V v * f v := by
    refine sum_subset (filter_subset _ _) fun v h hn => ?_
    have hz : V v = 0 := not_not.mp (fun he => hn (mem_filter.mpr ⟨h,he⟩))
    rw [hz,zero_mul]
  have hs : R6Up H S.card 0.05 :=
    mass_card fun v h => ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,hv.2.2 v (mem_filter.mp h).2⟩
  rw [← he]
  refine sum_up hs ?_
  intro v h
  have hh := (mem_filter.mp h).1
  rw [abs_mul]
  exact (Tame.power s hv.2.1 (mem_Ioc.mp hh).1 (mem_Ioc.mp hh).2).times (hf v hh)

private def block (H L q a b c d : ℕ) (A B : Weight) (u v : ℕ) : ℝ :=
  ∑ x ∈ Ioc (max (a/u) (high H)) (min (b/u) H), A x * (JointTenth.Box.gate L x *
    ∑ y ∈ Ioc (max (c/v) (high H)) (min (d/v) H),
      B y * (JointTenth.Box.gate L y * hbKernel L q ((u*v)*(x*y))))

private theorem expand (h : Site k L) (hv : SmallPart (2^k) L V) (hw : SmallPart (2^k) L W)
    (hb : b ≤ 2^k) (hd : d ≤ 2^k) (hbd : b*d < L) (a c q : ℕ) (A B : Weight) :
    hbCentered L q (cut a b (big (2^k) L A * V) * cut c d (big (2^k) L B * W)) =
      ∑ u ∈ Ioc 0 (2^k), V u * ∑ v ∈ Ioc 0 (2^k), W v * block (2^k) L q a b c d A B u v := by
  let X := cut a b (big (2^k) L A * V)
  let Y := cut c d (big (2^k) L B * W)
  have hu : Wang2.Pack.Unit L (X * Y) :=
    (unit_kept ((smooth_unit _ _ _ _).times hv.1) _).times
      (unit_kept ((smooth_unit _ _ _ _).times hw.1) _)
  have he (x y : ℕ) (hx : X x ≠ 0) (hy : Y y ≠ 0) : x*y < L :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt hbd
  rw [flat_product (X:=X) (Y:=Y) h hu he]
  unfold X Y big
  rw [unroll_smooth hb]
  simp_rw [fun x => unroll_smooth (a:=c) hd B W (fun y => hbKernel L q (x*y)) (high (2^k)) (2^k) L]
  refine sum_congr rfl fun u _ => congrArg (V u * ·) ?_
  simp only [block,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show u*x*(v*y) = u*v*(x*y) by ring]
  ring

private theorem tractable [R6Large (2^k)] (s : R6Slow (2^k) k 1) (h : Site k L)
    (hr : Rect (2^k) L a b c d) (hv : SmallPart (2^k) L V) (hw : SmallPart (2^k) L W)
    {A B : Weight} (ha : R3Increasing A) (hb : R3Increasing B) :
    Tractable (2^k) L (cut a b (big (2^k) L A * V) * cut c d (big (2^k) L B * W)) := by
  intro q hq hq' hL hcap
  have ht : ((2^k:ℕ):ℝ) ^ (0.585:ℝ) ≤ ((2^k:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.scale.le) (by norm_num :
      (0.585:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hbd : b*d < L := by
    have := hr.top
    have := h.pos
    omega
  rw [expand h hv hw (Nat.cast_le.mp (hr.tl.trans ht)) (Nat.cast_le.mp (hr.tr.trans ht))
    hbd a c q A B]
  have hc := pair_charge s h.pos h.high hq hq' hcap
  have hp (u v : ℕ) : R6Up (2^k) |block (2^k) L q a b c d A B u v| (29754/100000) :=
    hc.of_le (abs_nonneg _) (JointTenth.Box.double h.pos hq hL (u*v) _ _ _ _
      (min_le_right ..) (min_le_right ..) ha hb)
  exact (small_sum s hv (fun u _ => small_sum s hw (fun v _ => hp u v))).raise
    (by norm_num [r6ι])

end PairLong

theorem long_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ X Y : Weight,
        (X = w1 H L ∨ X = w2 H L) → (Y = w1 H L ∨ Y = w2 H L) →
        |action H L w (cut a b X * cut c d Y)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,saves p]
    with k hh hs hl he H L h w hw a b c d hr X Y hx hy
  have : R6Large H := hh
  obtain ⟨A,V,rfl,ha,hv⟩ := PairLong.split_long hl hx
  obtain ⟨B,W,rfl,hb,hw'⟩ := PairLong.split_long hl hy
  exact he L J w _ hw (PairLong.tractable hs h hr hv hw' ha hb)

end Wedge717
end

end
