import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankTypeIICutoff

/-! Transfer of the full-strip Type II saving to all active dyadic boxes
at the complementary product scale. -/
namespace RivatSargos2001
open Finset Filter
noncomputable section

private theorem hb_max_scale {γ α μ x D M : ℝ} (hx : 1≤x) (ha : 0≤α) (ha' : 2*α≤1)
    (hD : (2*x)^α ≤ 65536*D) (hD' : D≤32*(2*x)^(2*α))
    (hlo : 2*x ≤ 4096*M*D) (hhi : M*D ≤ 2*x) (hM : 0≤M)
    (hscale₁ : 131072 ≤ x^((1-2*α)-(5*(1-γ)+μ)))
    (hscale₂ : 131072 ≤ x^((γ-μ)-(1-α))) :
    x^(5*(1-γ)+μ) ≤ M ∧ M ≤ x^(γ-μ) := by
  have hxp := zero_lt_one.trans_le hx
  have hDlo : x^α ≤ 65536*D := (Real.rpow_le_rpow hxp.le (by linarith : x ≤ 2*x) ha).trans hD
  have hDhi : D ≤ 64*x^(2*α) := by
    rw [Real.mul_rpow (by norm_num) hxp.le] at hD'
    have h2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) ha').trans_eq (Real.rpow_one _)
    nlinarith only [hD',mul_le_mul_of_nonneg_right h2 (show 0≤x^(2*α) by positivity)]
  have hl : x^(1-2*α) ≤ 131072*M := by
    rw [Real.rpow_sub hxp,Real.rpow_one,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hDhi hM,hlo]
  have hu : M ≤ 131072*x^(1-α) := by
    rw [Real.rpow_sub hxp,Real.rpow_one,mul_div_assoc',le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hDlo hM,hhi]
  rw [Real.rpow_sub hxp,le_div_iff₀ (by positivity)] at hscale₁ hscale₂
  exact ⟨by linarith only [hscale₁,hl],hu.trans hscale₂⟩

private def hbBounded (X : ℕ) (a : ℕ → ℂ) (n : ℕ) := if n ∈ Icc 1 X then a n else 0

private theorem hb_bounded (X : ℕ) {a : ℕ → ℂ} (ha : hbUnit X a) (n : ℕ) : ‖hbBounded X a n‖ ≤ 1 := by
  dsimp [hbBounded]; split_ifs with h
  · exact ha n h
  · simp

set_option maxHeartbeats 900000 in
private theorem hb_cell_bounded (γ : ℝ) {X r M H : ℕ} (hr : r≤X) (a b : ℕ → ℂ) :
    hbCellNorm γ X r H M a b = hbCellNorm γ X r H M (hbBounded X a) (hbBounded X b) := by
  unfold hbCellNorm hbCellSum
  apply sum_congr rfl; intro h _
  congr 1
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n hn
  split_ifs with hk
  · have hp := (mem_Ioc.mp hk).1
    have hm0 : 1 ≤ m := by
      by_contra! hz
      obtain rfl : m=0 := by omega
      simp at hp
    have hh := (mem_Ioc.mp hk).2.trans hr
    have hM : m ∈ Icc 1 X := mem_Icc.mpr ⟨hm0,(Nat.le_mul_of_pos_right _ (mem_Icc.mp hn).1).trans hh⟩
    simp [hbBounded,hM,hn]
  · rfl

set_option maxHeartbeats 900000 in
/-- The true Type II cell inputs follow from the full-strip estimate whenever
the interval for the complementary exponent is strictly inside section 5's range. -/
theorem hb_typeII_cells_saving {γ α μ ε : ℝ} (hg : 0<γ) (hg' : γ<1) (ha : 0≤α)
    (ha' : 2*α≤1) (hε : 0<ε) (hεg : ε≤γ) (hε' : ε≤1/2) (hμ : 200*ε≤μ)
    (hmlo : 5*(1-γ)+μ < 1-2*α) (hmhi : 1-α < γ-μ) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ r ≤ X, ∀ H : ℕ, 1≤H →
      (H:ℝ) ≤ ((X:ℝ)+1)^(1-γ+ε/2) →
      hbTypeIICells γ α X r H (A*((X:ℝ)+1)^(1-ε)) := by
  have h₁ := (tendsto_rpow_atTop (show 0 < (1-2*α)-(5*(1-γ)+μ) by linarith)).eventually_ge_atTop 131072
  have h₂ := (tendsto_rpow_atTop (show 0 < (γ-μ)-(1-α) by linarith)).eventually_ge_atTop 131072
  have h₃ := (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop 3
  have h₄ := (tendsto_rpow_atTop (show 0<5*(1-γ)+μ by linarith)).eventually_ge_atTop 2
  have hv := typeII_full_savings hg hg' hε hεg hμ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (((((hv.and h₁).and h₂).and h₃).and h₄).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨12*(2+1/ε),by positivity,⌈2*R⌉₊,?_⟩
  intro X hX r hr H hH hfreq D hD hDl hDu M _ hL hU a b ha'₀ hb'₀ _
  let x := (X:ℝ)/2
  let Z := (X:ℝ)+1
  have hxR : R≤x := by
    have hcast : (⌈2*R⌉₊:ℝ) ≤ X := by exact_mod_cast hX
    dsimp [x]; linarith [Nat.le_ceil (2*R)]
  obtain ⟨⟨⟨⟨⟨ht,h1⟩,h2⟩,h3⟩,h4⟩,hx⟩ := hR x hxR
  have hxpos := zero_lt_one.trans_le hx
  have hxx : 2*x=(X:ℝ) := by dsimp [x]; ring
  have hZ : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hp := zero_lt_one.trans_le hZ
  have hscale := hb_max_scale (μ := μ) (γ := γ) (α := α) (M := ((max 1 M:ℕ):ℝ)) (D := (D:ℝ))
    hx ha ha' (hxx ▸ hDl) (hxx ▸ hDu) (by rw [hxx]; exact_mod_cast hL.le)
    (by rw [hxx]; exact_mod_cast hU) (Nat.cast_nonneg _) h1 h2
  have h2M : (2:ℝ) ≤ (max 1 M:ℕ) := h4.trans hscale.1
  have hM : 1 ≤ M := by
    have hhi : 2 ≤ max 1 M := by exact_mod_cast h2M
    omega
  rw [max_eq_right hM] at hscale
  have hfreq' : (H:ℝ) ≤ x^(1-γ+ε) := by
    have he : 0≤1-γ+ε/2 := by linarith
    have he' : 1-γ+ε/2≤1 := by linarith
    have hle : Z ≤ 3*x := by dsimp [Z]; linarith
    have hh := hfreq.trans (Real.rpow_le_rpow hp.le hle he)
    rw [Real.mul_rpow (by norm_num) hxpos.le] at hh
    have h3' := (Real.rpow_le_rpow_of_exponent_le (by norm_num: 1≤(3:ℝ)) he').trans_eq (Real.rpow_one _)
    apply hh.trans
    calc
      _ ≤ x^(ε/2)*x^(1-γ+ε/2) := mul_le_mul_of_nonneg_right (h3'.trans h3) (by positivity)
      _ = _ := by rw [←Real.rpow_add hxpos]; congr 1; ring
  rw [hb_cell_bounded γ hr a b]
  have hc := hb_typeII_cell_cutoff hr hM γ _ _ (show 0≤12*x^(1-2*ε) by positivity)
    (fun θ => ht θ 0 H M (by norm_num) (by norm_num) hH hfreq' hscale.1 hscale.2
      _ _ (hb_bounded X ha'₀) (hb_bounded X hb'₀))
  have hlog : 2+Real.log Z ≤ (2+1/ε)*Z^ε := by
    have h := Real.log_le_rpow_div hp.le hε
    have hh := Real.one_le_rpow hZ hε.le
    rw [add_mul,div_mul_eq_mul_div,one_mul]; linarith
  have hpow := Real.rpow_le_rpow hxpos.le (show x≤Z by dsimp [x,Z]; linarith [Nat.cast_nonneg (α := ℝ) X])
    (show 0≤1-2*ε by linarith only [hε'])
  apply hc.trans
  change (2+Real.log Z)*(12*x^(1-2*ε)) ≤ 12*(2+1/ε)*Z^(1-ε)
  calc
    _ ≤ ((2+1/ε)*Z^ε)*(12*Z^(1-2*ε)) := by gcongr
    _ = _ := by rw [show 1-ε=ε+(1-2*ε) by ring,Real.rpow_add hp]; ring

end
end RivatSargos2001