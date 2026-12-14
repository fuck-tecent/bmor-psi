import Conjectures.Goldbach.Anon13Positive.Power
import Conjectures.Goldbach.Anon13Positive.Cost

namespace APos
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic
open OAI.NumberTheory.Transcendence.Arith (height height_eq Place)
open Height NumberField Anon13Zeros Conjectures.Erdos

private def cap (D : ℕ) := 8 * D + 2 * gapFactor D

private theorem sep_arith {r n D g h z : ℝ} (hr : 1 ≤ r) (hn : 0 ≤ n)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hl : 4 * g * D ≤ n) (hgap : r ≤ g * z) (hp : n * z ≤ h + D + D) :
    n ≤ (8 * D + 2 * g) * (h / r) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < r)]
  nlinarith only [mul_le_mul_of_nonneg_left hgap hn, mul_le_mul_of_nonneg_left hp hg,
    le_mul_of_one_le_right hn hr,hl,mul_nonneg hD hh]

private theorem sep_bound {K : Type} [Field K] [NumberField K]
    {D n : ℕ} (hd : 1 ≤ D) (hk : Module.finrank ℚ K ≤ D) (hn : 4 * gapFactor D * D ≤ n)
    {a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha' : logHeight₁ a ≤ D) (hb' : logHeight₁ b ≤ D)
    (hxy : ∀ q : ℕ, 1 ≤ q → x ^ q ≠ y ^ q) :
    (n : ℝ) ≤ cap D * height ((a*x^n)/(b*y^n)) := by
  have hgap := SkolemExplicitHeightGap D hd K hk (x / y) (div_ne_zero hx hy) (by
    intro q hq he
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy)] at he
    exact hxy q hq he)
  have hp := (extract_power (first:=x) (second:=y) ha hb n).trans
    (add_le_add (add_le_add le_rfl hb') ha')
  rw [height_eq,cap,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine sep_arith ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (zero_le_logHeight₁ _)
    (Nat.cast_nonneg _) ?_ hgap hp
  · exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  · exact_mod_cast hn

private theorem exp_bound {n D B : ℕ} (hD : 1 ≤ D) (hb : D ≤ B) {t : ℝ}
    (ht : 0 < t) (hl : 0 < (n : ℝ) + B * Real.log t) :
    Real.exp (-(n : ℝ) / D) < t := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have he : (D : ℝ) ≤ B := by exact_mod_cast hb
  apply (Real.lt_log_iff_exp_lt ht).1
  rw [div_lt_iff₀ hd]
  by_cases hs : Real.log t ≤ 0
  · nlinarith [mul_le_mul_of_nonpos_right he hs]
  · exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) (mul_pos (not_le.mp hs) hd)

set_option maxHeartbeats 1400000 in
theorem powerEstimate (estimate : Estimate) : PowerEstimate := by
  obtain ⟨bound,hbound,hs⟩ := estimate
  have hg : Primrec gapFactor := by
    unfold gapFactor
    repeat' first | exact Primrec.id | exact Primrec.const _ | apply Primrec.nat_add.comp
                  | apply Primrec.nat_mul.comp | apply AP.Q.pr_pow.comp
  have hcap : Primrec cap := (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 8) Primrec.id)
    (Primrec.nat_mul.comp (.const 2) hg))
  refine ⟨fun p => bound (p.1,cap p.2) + 4 * gapFactor p.2 * p.2, ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (hbound.comp (Computable.fst.pair (hcap.to_comp.comp Computable.snd)))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) (hg.comp Primrec.snd)) Primrec.snd).to_comp
  intro m D hm hd K _ _ σ hk hdisc a z h hz n hn
  change bound (m,cap D) + 4 * gapFactor D * D < n at hn
  let first : Fin m := ⟨0,hm⟩
  let term := fun i => a i * z i ^ n
  let x := fun i => term i / term first
  have ht (i) : term i ≠ 0 := mul_ne_zero (h i).1 (pow_ne_zero _ (h i).2.1)
  have hx (i) : x i ≠ 0 := div_ne_zero (ht _) (ht _)
  have hb : D ≤ cap D := by unfold cap; omega
  have hu : 8 * (D : ℝ) ≤ cap D := by exact_mod_cast (show 8 * D ≤ cap D by unfold cap;omega)
  have hr : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  let v := Place.inf (InfinitePlace.mk σ.toRingHom)
  have hh := hs m (cap D) hm K n (Nat.cast_lt.mpr (by omega)) (hk.trans hb)
    ((div_le_self (log_discr_nonneg K) hr).trans (hdisc.trans (Nat.cast_le.mpr hb))) x
    (div_self (ht first)) (by
      intro i
      have hh := ratio_bounds (n:=n) (by omega) (h i).1 (h first).1 (h i).2.1 (h first).2.1
        (h i).2.2.1 (h first).2.2.1 (h i).2.2.2 (h first).2.2.2
      exact ⟨hx i,hh.1.trans hu,hh.2.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))⟩)
    (by
      intro i j hij
      have he : x i / x j = term i / term j := by
        unfold x
        rw [div_div_div_cancel_right₀ (ht first)]
      rw [he]
      exact sep_bound hd hk (by omega) (h i).1 (h j).1 (h i).2.1 (h j).2.1
        (h i).2.2.1 (h j).2.2.1 (hz i j hij)) v rfl (eval_le_mean v (hk.trans hb))
  have hp : 0 < ‖σ (∑ i, x i)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hh.1)
  have hl := exp_bound hd hb hp hh.2
  have hp' : 0 < ‖σ (term first)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (ht first))
  have he : (∑ i, x i) = (∑ i, term i) / term first := (Finset.sum_div ..).symm
  rw [he,map_div₀,norm_div,lt_div_iff₀ hp',mul_comm] at hl
  simpa only [term,first,map_sum,map_mul,map_pow] using hl
end APos
