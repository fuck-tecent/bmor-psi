import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs

/-! Uniform estimates for the two prime sets used in the Fourier average. -/
noncomputable section
namespace TFI
open Filter Finset
open scoped Topology

private lemma prime_count_bounds : ∀ᶠ X : ℕ in atTop,
    (9:ℝ)/10 * X ≤ (X.primesLE.card:ℝ) * Real.log X ∧
    (X.primesLE.card:ℝ) * Real.log X ≤ 11/10 * X := by
  have h : Tendsto (fun X : ℕ => (X.primesLE.card:ℝ) * Real.log X / X) atTop (𝓝 1) := by
    have h' := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
      (q := 1) (a := 1) (by decide)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Nat.floor_natCast, Nat.ModEq, Nat.mod_one, and_true,
      Nat.totient_one, Nat.cast_one, inv_one, Nat.primesLE_eq_filter_Ioc_zero] using h'
  filter_upwards [eventually_gt_atTop 0, h.eventually
    (Ioo_mem_nhds (by norm_num : (9:ℝ)/10 < 1) (by norm_num : (1:ℝ) < 11/10))] with X hX hX'
  have hx : 0 < (X:ℝ) := by positivity
  exact ⟨(le_div_iff₀ hx).mp hX'.1.le, (div_le_iff₀ hx).mp hX'.2.le⟩

private lemma small_primes_aux : ∀ᶠ K : ℕ in atTop,
    (K:ℝ)^78 / (100 * Real.log K) ≤ (((Icc 1 (K^78)).filter Nat.Prime).card : ℝ) := by
  have hk : Tendsto (fun K:ℕ => K^78) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hk.eventually prime_count_bounds, eventually_gt_atTop 1] with K hK h
  have hl : 0 < Real.log K := Real.log_pos (by exact_mod_cast h)
  have h₁ := hK.1
  change (9:ℝ)/10 * ↑(K^78) ≤ ((K^78).primesLE.card:ℝ) * Real.log ↑(K^78) at h₁
  rw [Nat.cast_pow, Real.log_pow] at h₁
  rw [← Nat.primesLE_eq_filter_Icc_one, div_le_iff₀ (by positivity)]
  norm_num only [Nat.cast_ofNat] at h₁
  linarith [show 0 ≤ (K:ℝ)^78 by positivity]

theorem card_Ts : ∀ᶠ K : ℕ in atTop,
    (K:ℝ)^35 / (100 * Real.log K) ≤ ((Ts K).card : ℝ) := by
  have hk : Tendsto (fun K:ℕ => K^35) atTop atTop := tendsto_pow_atTop (by decide)
  have h2k : Tendsto (fun K:ℕ => 2*K^35) atTop atTop :=
    tendsto_atTop_mono (fun K => by omega) hk
  filter_upwards [hk.eventually prime_count_bounds, h2k.eventually prime_count_bounds,
    eventually_ge_atTop 2] with K hK hK' h
  have h₀ : 0 < K := by omega
  have hl : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have h2 : Real.log 2 ≤ Real.log K :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h)
  have h₁ := hK.2
  have h₃ := hK'.1
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (by positivity : (K:ℝ)^35 ≠ 0), Real.log_pow] at h₁ h₃
  let J := (Icc (K^35) (2*K^35)).filter Nat.Prime
  have hs : (2*K^35).primesLE ⊆ (K^35).primesLE ∪ J := by
    intro p hp
    obtain ⟨hmax,hpr⟩ := Nat.mem_primesLE.mp hp
    rcases le_total p (K^35) with hp'|hp'
    · exact mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨hp',hpr⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',hmax⟩,hpr⟩))
  have hc : ((2*K^35).primesLE.card:ℝ) ≤ ((K^35).primesLE.card:ℝ) + J.card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  change _ ≤ (J.card:ℝ)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_right hc hl.le,
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (2*K^35).primesLE.card),
    show 0 ≤ (K:ℝ)^35 by positivity]

theorem card_P_small : ∀ᶠ K : ℕ in atTop, ∀ q : ℕ,
    (K:ℝ)^78 / (200 * Real.log K) ≤ (((P K q).filter (fun x => x ≤ K^78)).card:ℝ) := by
  filter_upwards [small_primes_aux, eventually_ge_atTop 400] with K hpr hk
  intro q
  have hK : 400 ≤ (K:ℝ) := by exact_mod_cast hk
  have hl : 0 < Real.log K := Real.log_pos (by linarith)
  have hpow : K^78 ≤ K^80 := Nat.pow_le_pow_right (by omega) (by decide)
  let B := (P K q).filter (fun x => x ≤ K^78)
  have hsub : (Icc 1 (K^78)).filter Nat.Prime ⊆ insert 2 (insert q B) := by
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hx
    rw [mem_insert,mem_insert]
    rcases hp.eq_two_or_odd' with h|h
    · exact Or.inl h
    by_cases he : x = q
    · exact Or.inr (Or.inl he)
    exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h₀,h₁.trans hpow⟩,hp,h,he⟩,h₁⟩))
  have hc : (((Icc 1 (K^78)).filter Nat.Prime).card : ℝ) ≤ B.card + 2 := by
    have hh := card_le_card hsub
    have h₂ := card_insert_le 2 (insert q B)
    have hq := card_insert_le q B
    exact_mod_cast (show ((Icc 1 (K^78)).filter Nat.Prime).card ≤ B.card + 2 by omega)
  have hk₂ : (K:ℝ)^2 ≤ (K:ℝ)^78 := pow_le_pow_right₀ (by linarith) (by decide)
  have hmin : 400 * Real.log K ≤ (K:ℝ)^78 := by
    nlinarith only [hk₂, hK, Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < K)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 200 * Real.log K)).mpr
  change _ ≤ (B.card:ℝ) * _
  have hmain := (div_le_iff₀ (by positivity : (0:ℝ) < 100 * Real.log K)).mp (hpr.trans hc)
  linarith only [hmain,hmin]

end TFI
