import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Front

/-! From the analytic grid to one finite table. All constants in the
interface are absorbed before choosing a numerator or a height. -/

namespace Worst23
open AddCircle Finset WnqmGoldbach19 WnqmGoldbach19.Boxes Target Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxRecDepth 4096 in
private theorem log_budget {d C : ℝ} (hd : 0 < d) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (12*N)^5 ≤ (N:ℝ)^d := by
  let t := d/10
  have ht : 0 < t := by unfold t; positivity
  have hw := (tendsto_rpow_atTop (half_pos hd)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hw.eventually (eventually_ge_atTop (C*((12:ℝ)^t/t)^5)),
    eventually_ge_atTop 1] with N h hn
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hx
  have hh : C*((12:ℝ)^t/t)^5 ≤ (N:ℝ)^(d/2) := h
  have hl := Real.log_le_rpow_div (show 0 ≤ 12*(N:ℝ) by positivity) ht
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hp.le] at hl
  calc
    _ ≤ C*(((12:ℝ)^t * (N:ℝ)^t)/t)^5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 5) hc.le
    _ = C*((12:ℝ)^t/t)^5 * ((N:ℝ)^t)^5 := by ring
    _ ≤ (N:ℝ)^(d/2) * ((N:ℝ)^t)^5 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      unfold t
      congr 1
      push_cast
      ring

set_option maxRecDepth 4096 in
theorem budgets {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1024) :
    ∀ᶠ N : ℕ in atTop, Budget N (Real.sqrt N) ((N:ℝ)^d) := by
  have ht : 0 < d/8 := by positivity
  obtain ⟨C,hC,hc⟩ := WnqmLinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m:=1) (by norm_num) ht
  let R := 1 + 1/(d/8)/Real.log 2
  have h1 := (tendsto_rpow_atTop (half_pos hd)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h2 := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h1.eventually (eventually_ge_atTop (max C R)),
    h2.eventually (eventually_ge_atTop ((2:ℝ)^200)),eventually_ge_atTop 1] with N h hbig hn
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hx
  have hr : max C R ≤ (N:ℝ)^(d/2) := h
  have bound (i : ℕ) (hi : i ≤ N^4) : (N:ℝ)^(d/2)*(i:ℝ)^(d/8) ≤ (N:ℝ)^d := by
    have hi' : (i:ℝ) ≤ (N:ℝ)^4 := by exact_mod_cast hi
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hi' ht.le)
      (by positivity : 0 ≤ (N:ℝ)^(d/2))).trans_eq
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  refine ⟨Real.one_le_sqrt.mpr hx, Real.sq_sqrt hp.le,hbig,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith only [hu])
  · intro i hi
    rcases eq_or_ne i 0 with rfl|hi0
    · simpa [depth] using Real.one_le_rpow hx hd.le
    exact (depth_bound ht (Nat.pos_of_ne_zero hi0)).trans ((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hr) (by positivity)).trans (bound i hi))
  · intro i hi
    rcases eq_or_ne i 0 with rfl|hi0
    · simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
    have hi' := hc i (Nat.one_le_iff_ne_zero.mpr hi0)
    rw [pow_one] at hi'
    exact hi'.trans ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hr)
      (by positivity)).trans (bound i hi))

set_option maxRecDepth 4096 in
theorem prepared {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1024) :
    ∀ᶠ N : ℕ in atTop, ∀ Q θ V, Layer N Q θ V →
      ((N:ℝ)^d)^100 * (Real.sqrt N)^(23/6:ℝ) < (Q.card:ℝ)*V^2 →
      Ready N (Real.sqrt N) ((N:ℝ)^d) Q θ V := by
  obtain ⟨C,hC,N₀,h₀⟩ := platform_folded
  filter_upwards [log_budget hd hC,budgets hd hu,eventually_ge_atTop N₀,
    eventually_ge_atTop 1] with N hlog hb hn hn1
  intro Q θ V hh he
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn1
  have hv := lt_of_lt_of_le (by positivity : 0 < (N:ℝ)^(17/24:ℝ)) hh.threshold
  have hf : C * Real.sqrt N ^ 3 * Real.log (12*N)^5 / V^2 ≤
      (N:ℝ)^d * (Real.sqrt N)^(1/6:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = C * Real.log (12*N)^5 * Real.sqrt N ^ 3 := by ring
      _ ≤ (N:ℝ)^d * Real.sqrt N ^ 3 := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = (N:ℝ)^d * (Real.sqrt N)^(1/6:ℝ) * ((N:ℝ)^(17/24:ℝ))^2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul_natCast hp.le,
          ← Real.rpow_mul_natCast hp.le, mul_assoc]
        simp only [← Real.rpow_add hp]
        push_cast
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh.threshold 2)
        (by positivity)
  refine ⟨hb,hh,?_,he⟩
  intro i t hi hi' ht
  apply (h₀ N hn Q θ V hh i t hi hi' ht).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)) (by positivity)

/- The remaining assertion is finite and has no asymptotic parameters. -/
set_option maxRecDepth 4096 in
def NoTable : Prop := ∀ {N : ℕ} {X K : ℝ} {Q : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {V : ℝ}
    {A B : ℕ} {S : Finset ℕ}, Ready N X K Q θ V → Table X K Q θ V A B S → False

set_option maxRecDepth 4096 in
theorem of_no_table (ht : NoTable) : LargeValues := by
  apply LargeValues.of_one
  intro ε hε
  let d := min (ε/100) (1/1024)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (prepared hd (min_le_right _ _))
  obtain ⟨N₁,h₁⟩ := HardBox.grouped_box hd
  refine ⟨max N₀ N₁,?_⟩
  intro N hn hn2 Q θ V h
  by_contra! he
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hN
  have hL : ((N:ℝ)^d)^100 * (Real.sqrt N)^(23/6:ℝ) ≤ (N:ℝ)^(23/12+ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hN (by
      push_cast
      linarith only [show d ≤ ε/100 from min_le_left _ _])
  have hr := h₀ N (by omega) Q θ V h (hL.trans_lt he)
  obtain ⟨j,s,T,hs,hl,hw,_,hE⟩ := h₁ N (by omega) Q θ V h
  exact ht hr (hr.table hs T hl hw hE)


end Worst23
