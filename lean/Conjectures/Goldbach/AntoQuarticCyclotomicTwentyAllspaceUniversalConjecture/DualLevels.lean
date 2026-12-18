import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.IncrementGrowth

/-!
Size bounds for products of the Selberg increment and the original sieve levels.
The normalization is that of the adaptation of @zhengjieji's seventh cyclotomic
proof (108bb05fa), Apache License 2.0.
-/

open Seven Filter Real Finset NumberField CMGold
open scoped Classical
namespace Twenty.Cut
open Twenty.WedgeGrid Twenty.ConeSelection

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem mixed_levels (cut : Cut) (r : Margin) {u : ℝ} (hd : cut.d ≤ u/100) (D : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ i : Fin D,
      let T : ℝ := scaleT t
      let I := r.levels D t i
      1 ≤ I ∧ T^(cut.d/16)*I ≤ cut.start t ∧ cut.start t ≤ cut.stop t ∧
      (cut.stop t:ℝ) ≤ T^3 ∧ (((cut.stop t*I:ℕ):ℝ)^2 ≤ T^(8+u/2)) ∧
      (gateLevel D i ≤ 1-cut.d → (((cut.stop t*I:ℕ):ℝ)^2 ≤ T^(8:ℝ))) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [cut.increment_levels,scaleT_log,r.log_bound,
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop cut.drop).eventually
      (eventually_ge_atTop 1000),r.div_bounds (gateLevel_pos i)] with t he ht hlog hbig hi
  change 1000 ≤ cut.d*t^100 at hbig
  let I := r.levels D t i
  have hx : 0 ≤ t^100 := by positivity
  have hx' := mul_le_mul_of_nonneg_right cut.drop_le_one hx
  have hT : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr ht.1
  have hL : 0 < (cut.start t:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos ht.1 _) he.1)
  have hE : 0 < (cut.stop t:ℝ) := hL.trans_le (Nat.cast_le.mpr he.2.1)
  have hI : 0 < (I:ℝ) := Nat.cast_pos.mpr hi.1
  have ht' : t^100-1 ≤ log (scaleT t:ℝ) :=
    (le_log_iff_exp_le hT).mpr (slide_floor (by linarith) (by linarith))
  have hl : (2+cut.d/8)*t^100-1 ≤ log (cut.start t:ℝ) :=
    (le_log_iff_exp_le hL).mpr (slide_floor (by linarith) (by linarith))
  have hu : log (cut.stop t:ℝ) ≤ (2+cut.d/4)*t^100 :=
    (log_le_iff_le_exp hE).mpr (Nat.floor_le (exp_pos _).le)
  have ha := (gateLevel_pos i).le
  have hm : log (I:ℝ) ≤ 2*gateLevel D i*t^100 := by
    have h₁ : log (I:ℝ) ≤ gateLevel D i * selLog t * (1/4 - 2*r.u) :=
      (log_le_iff_le_exp hI).mpr (Nat.floor_le (exp_pos _).le)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog ha) r.up.le
    have h₃ : (8+r.u)*(1/4 - 2*r.u) ≤ 2 := by linarith only [r.pos,sq_nonneg r.u]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (mul_nonneg ha hx)]
  have hm' : log (I:ℝ) ≤ 2*t^100 := by
    linarith only [hm,mul_le_mul_of_nonneg_right (gateLevel_le i) hx]
  refine ⟨hi.1,?_,he.2.1,?_,?_,?_⟩
  · change (scaleT t:ℝ)^(cut.d/16)*(I:ℝ) ≤ (cut.start t:ℝ)
    rw [← log_le_log_iff (by positivity) hL,log_mul (by positivity) hI.ne',Real.log_rpow hT]
    linarith only [hm',hl,hbig,mul_le_mul_of_nonneg_left ht.2.2 cut.drop.le]
  · rw [← log_le_log_iff hE (by positivity),log_pow]
    push_cast
    linarith only [hu,ht',hbig,hx']
  · change ((↑(cut.stop t*I:ℕ)):ℝ)^2 ≤ (scaleT t:ℝ)^(8+u/2)
    rw [Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),log_pow,
      log_mul hE.ne' hI.ne', Real.log_rpow hT]
    push_cast
    have htd := mul_le_mul_of_nonneg_left ht' cut.drop.le
    have hud : cut.d ≤ u/2 := by linarith [cut.drop]
    linarith only [hu,hm',ht',hbig,htd,cut.drop_le_one,
      mul_le_mul_of_nonneg_right hud (log_natCast_nonneg (scaleT t))]
  · intro hgate
    change ((↑(cut.stop t*I:ℕ)):ℝ)^2 ≤ (scaleT t:ℝ)^(8:ℝ)
    rw [Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),log_pow,
      log_mul hE.ne' hI.ne', Real.log_rpow hT]
    push_cast
    linarith only [hu,hm,ht',hbig,mul_le_mul_of_nonneg_right hgate hx]

end Twenty.Cut
