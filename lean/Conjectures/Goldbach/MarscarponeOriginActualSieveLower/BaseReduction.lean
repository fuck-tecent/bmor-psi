import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseScale

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma negligible :
    ∀ᶠ N : ℕ in atTop, ∀ T, eligible N T →
      count (pool N T) (fun n => ¬ Nat.Coprime N n) + count (pool N T) (squares N)
        ≤ 1/10000 * U N T := by
  obtain ⟨B,_,hb⟩ := exists_nat_log_pow_le_rpow (c := 1/1000000) (α := αg)
    (by norm_num) (by norm_num [αg]) 2
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [growth 20, eventually_ge_atTop B, lg.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with N hg hB hlog hN
  intro T hT
  change 2 ≤ Real.log N at hlog
  have hl : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let v := (N : ℝ)^αg
  let w := (N : ℝ)^(1/3 : ℝ)
  have hw : 1 ≤ w := Real.one_le_rpow hN1 (by norm_num)
  have hlog2 : Real.log N ^ 2 ≤ 1/1000000*v := hb N hB
  have hv : 2 ≤ v := by nlinarith only [hlog2,hlog]
  have hvp : 0 < v := by linarith
  have hvz : v ≤ z N := Nat.le_ceil _
  have hz : 2 ≤ z N := by exact_mod_cast hv.trans hvz
  have hy : (y N : ℝ) ≤ 2*w := by
    have hu : (y N : ℝ) < w+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hvw : v ≤ w := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [αg])
  have hlt : Real.log N ≤ w := by nlinarith only [hvw,hlog2,hlog,hw]
  have hwT : w ≤ 2*T/v := by
    apply (le_div_iff₀ hvp).mpr
    unfold w v
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < N)]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [αg] :
      1/3 + αg ≤ (697/800 : ℝ))).trans hT.2
  have hs : 2*T * (1 / ((z N : ℝ)-1)) ≤ 2*(2*T/v) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hvp]
    nlinarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg T),
      mul_le_mul_of_nonneg_left hvz (Nat.cast_nonneg T)]
  have hU := mul_le_mul_of_nonneg_left (U_lb (hg T hT) hT.1)
    (by norm_num : (0 : ℝ) ≤ 1/10000)
  have hsm : 8*(2*T/v) ≤ 1/10000 * ((T : ℝ)/(5*Real.log N ^ 2)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hvp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg T),
      mul_nonneg (Nat.cast_nonneg T) hvp.le]
  refine le_trans ?_ (hsm.trans hU)
  linarith only [bad_le hN hT.1,square_le N T hz,hs,hy,hlt,hwT]

def tripleCount (N T : ℕ) := count (pool N T) (triples N)

theorem signed_lower :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ T, eligible N T →
      12542/10000 * U N T + (∑ m ∈ Icc 1 ⌊(N : ℝ) ^ θg⌋₊, coef N T m * err T m N) ≤
        (R N T : ℝ) + 1/2 * tripleCount N T := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10000)
  filter_upwards [window_lower (show 0 < δ₀ by norm_num [δ₀]),negligible,growth 20,growth B]
    with N hw hm ht hl
  intro he T hT
  have h := hw he T (by have := ht T hT; omega) hT.1
  unfold losses at h
  unfold tripleCount
  linarith only [h, hm T hT, main_lb (ht T hT) (hB T (hl T hT)) (N := N)]

def SwitchBound : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ T, eligible N T →
    tripleCount N T ≤ 24944/10000 * U N T

end
end OriginSieve
