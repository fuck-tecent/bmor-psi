import Mathlib
import Conjectures.Goldbach.Gallagher1975PrimesPlusPowersOfTwoDensityOne.FourierBound
import Conjectures.Goldbach.Gallagher1975PrimesPlusPowersOfTwoDensityOne.ModelMoment

/-!
# Gallagher (1975) Primes Plus Powers of Two Density One

Proves that for every `ε > 0`, there exist `K ≥ 1` and `N0 ≥ 2` such that for all `N ≥ N0`,
at least `(1 - ε) * N` integers in `[1, N]` are representable as a prime plus at most `K`
powers of `2`.

Reuses the verified GRH Linnik-5 estimates in `Conjectures.Cuts.Taskd7633dd858178f9bdbc49612`
together with `Main`'s `LFunction_eq_zero_re`.
-/

namespace Gallagher1975

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

private def isRep (K n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∃ m : ℕ, m ≤ K ∧
    ∃ es : Fin m → ℕ, p + Finset.sum Finset.univ (fun i : Fin m => 2 ^ (es i)) = n

private def vMAvg (X K n : ℕ) : ℝ :=
  (∑ t : Fin K → Fin (Goldbach.Linnik.ell (Goldbach.Y X)),
    (ArithmeticFunction.vonMangoldt (n - Goldbach.Linnik.powSum t) : ℝ)) /
    ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ K)

private def npAvg (X K n : ℕ) : ℝ :=
  (∑ t : Fin K → Fin (Goldbach.Linnik.ell (Goldbach.Y X)),
    Goldbach.Exc.npL (n - Goldbach.Linnik.powSum t)) /
    ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ K)

private lemma sum_npAvg_le (X K : ℕ) (hX : 1 ≤ X) (hl : 0 < Goldbach.Linnik.ell (Goldbach.Y X))
    (hK2l : K * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X) < Goldbach.Y X) :
    ∑ n ∈ Finset.Icc (K * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X) + 1) (Goldbach.Y X),
      npAvg X K n ≤
      2 * Real.sqrt (Goldbach.Y X : ℝ) * Real.log (Goldbach.Y X : ℝ) := by
  set N := Goldbach.Y X
  set l := Goldbach.Linnik.ell N
  set I := Finset.Icc (K * 2 ^ l + 1) N
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlk_pos : (0 : ℝ) < (l : ℝ) ^ K := pow_pos hlR K
  have hcard_univ : ((Finset.univ : Finset (Fin K → Fin l)).card : ℝ) = (l : ℝ) ^ K := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  unfold npAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  have heach : ∀ t : Fin K → Fin l,
      ∑ n ∈ I, Goldbach.Exc.npL (n - Goldbach.Linnik.powSum t) ≤
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    intro t
    set a := Goldbach.Linnik.powSum t
    have ha_le : a ≤ K * 2 ^ l := Goldbach.LinnikAssembly.powSum_le t
    have hshift : ∑ n ∈ I, Goldbach.Exc.npL (n - a) =
        ∑ m ∈ Finset.Icc (K * 2 ^ l + 1 - a) (N - a), Goldbach.Exc.npL m := by
      refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n1 hn1 n2 hn2 heq
        have h1 := (Finset.mem_Icc.mp hn1).1
        have h2 := (Finset.mem_Icc.mp hn2).1
        omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨m + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift]
    have hsub : Finset.Icc (K * 2 ^ l + 1 - a) (N - a) ⊆ Finset.Ioc 0 N := by
      intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hN1 : 1 ≤ N := by dsimp [N, Goldbach.Y]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => Goldbach.Exc.npL_nonneg m).trans
      (Goldbach.Exc.sum_npL_le hN1)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t _ => heach t
  rw [Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
  exact (div_le_iff₀ hlk_pos).mpr (by linarith)

private lemma odd_density_one (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (1 - ε / 4) * (X : ℝ) ≤
        (((Finset.Icc 1 (2 * X)).filter (fun n => Odd n ∧ isRep K₀ n)).card : ℝ) := by
  let δ : ℝ := ε / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K₁, hK₁, hF⟩ := fourier_L2_bound δ hδ
  obtain ⟨K₂, hK₂, hM⟩ := model_L2_close_to_two δ hδ
  let K₀ : ℕ := max K₁ K₂
  have hK₀2 : 2 ≤ K₀ := le_trans hK₁ (le_max_left _ _)
  have hK₀1 : 1 ≤ K₀ := by omega
  have hev_F := hF K₀ (le_max_left _ _)
  have hev_M := hM K₀ (le_max_right _ _)
  have hev_tail := Goldbach.LinnikAssembly.tendsto_Y.eventually
    (Goldbach.LkG.tail_eventually Goldbach.lk_cutoff_of hK₀1 1)
  -- Asymptotically `K₀ * 2^l ≤ (ε / 16) * X`
  have hev_K2l : ∀ᶠ X : ℕ in atTop,
      ((K₀ * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X) : ℕ) : ℝ) ≤ (ε / 16) * (X : ℝ) := by
    have hlog := Goldbach.LinnikAssembly.eventually_log_Y_ge (Real.sqrt (2 * (K₀ : ℝ) / ε) + 1)
    have hcut := Goldbach.LinnikAssembly.tendsto_Y.eventually Goldbach.lk_cutoff_of.2.2.1
    filter_upwards [hlog, hcut, eventually_ge_atTop 2] with X hlogX hcutX hX2
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hsq : 2 * (K₀ : ℝ) / ε ≤ Real.log (Goldbach.Y X : ℝ) ^ 2 := by
      have h1 : Real.sqrt (2 * (K₀ : ℝ) / ε) ≤ Real.log (Goldbach.Y X : ℝ) := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hden_pos : 0 < 16 * Real.log (Goldbach.Y X : ℝ) ^ 2 := by
      have : 0 < 2 * (K₀ : ℝ) / ε := by positivity
      linarith
    have hK_le : (K₀ : ℝ) * (Goldbach.Y X : ℝ) / (16 * Real.log (Goldbach.Y X : ℝ) ^ 2) ≤ (ε / 16) * (X : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ε * (X : ℝ))
      have heq : ε * (X : ℝ) * (2 * (K₀ : ℝ) / ε) = (K₀ : ℝ) * (2 * (X : ℝ)) := by field_simp [hε.ne']
      unfold Goldbach.Y at hmul ⊢; push_cast at hmul ⊢
      have hrhs : ε / 16 * (X : ℝ) * (16 * Real.log (2 * (X : ℝ)) ^ 2) =
          ε * (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 2 := by ring
      linarith only [hmul, heq, hrhs]
    push_cast
    calc (K₀ : ℝ) * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X)
        ≤ (K₀ : ℝ) * ((Goldbach.Y X : ℝ) / (16 * Real.log (Goldbach.Y X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcutX (Nat.cast_nonneg K₀)
      _ = (K₀ : ℝ) * (Goldbach.Y X : ℝ) / (16 * Real.log (Goldbach.Y X : ℝ) ^ 2) := by ring
      _ ≤ (ε / 16) * (X : ℝ) := hK_le
  -- Asymptotically `4 * √(2X) * log(2X) + 2 ≤ (ε / 16) * X`
  have hev_pp : ∀ᶠ X : ℕ in atTop,
      4 * Real.sqrt (Goldbach.Y X : ℝ) * Real.log (Goldbach.Y X : ℝ) + 2 ≤ (ε / 16) * (X : ℝ) := by
    have ht : Tendsto (fun X : ℕ => Real.log (2 * (X : ℝ)) / (2 * (X : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h1 := h0.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, Real.rpow_one] using h1
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε / 256 by positivity)),
      eventually_ge_atTop (⌈64 / ε⌉₊ + 4)] with X hX hXbig
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h2 : (2 : ℝ) ≤ (ε / 32) * (X : ℝ) := by
      have h1 : 64 / ε ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈64 / ε⌉₊ ≤ X))
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 32)
      have heq : (ε / 32) * (64 / ε) = 2 := by field_simp [hε.ne']; ring
      linarith only [hmul, heq]
    have hsqrt : Real.sqrt (2 * (X : ℝ)) = (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hlog_le : Real.log (2 * (X : ℝ)) ≤ (ε / 256) * Real.sqrt (2 * (X : ℝ)) := by
      rw [hsqrt]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp hX.le
    have hmain : 4 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) ≤ (ε / 32) * (X : ℝ) := by
      calc 4 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ))
          ≤ 4 * Real.sqrt (2 * (X : ℝ)) * ((ε / 256) * Real.sqrt (2 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (ε / 64) * (Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ))) := by ring
        _ = (ε / 64) * (2 * (X : ℝ)) := by rw [Real.mul_self_sqrt (by linarith)]
        _ = (ε / 32) * (X : ℝ) := by ring
    unfold Goldbach.Y; push_cast
    linarith
  have hall := hev_F.and (hev_M.and (hev_tail.and (hev_K2l.and (hev_pp.and (eventually_ge_atTop 2)))))
  obtain ⟨X₀, hX₀⟩ := hall.exists_forall_of_atTop
  refine ⟨K₀, hK₀2, max 2 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hFX, hMX, ⟨hl1, hK2l_lt, _⟩, hK2l_eps, hpp_eps, hX2⟩ := hX₀ X (le_trans (le_max_right _ _) hX)
  set N := Goldbach.Y X
  set l := Goldbach.Linnik.ell N
  set A := K₀ * 2 ^ l
  set I := Finset.Icc (A + 1) N
  set I_odd := I.filter Odd
  have hl_pos : 0 < l := by exact_mod_cast (show (0 : ℝ) < (l : ℝ) by linarith)
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hlk_pos : (0 : ℝ) < (l : ℝ) ^ K₀ := pow_pos hlR K₀
  -- Define bad sets inside `I_odd`:
  -- `B_pp`: `npAvg X K₀ n ≥ 1/2`
  -- `B_miss`: `¬ isRep K₀ n` and `npAvg X K₀ n < 1/2`
  set B_pp := I_odd.filter (fun n => (1 / 2 : ℝ) ≤ npAvg X K₀ n)
  set B_miss := I_odd.filter (fun n => ¬ isRep K₀ n ∧ npAvg X K₀ n < 1 / 2)
  -- (1) Markov bound on `B_pp`
  have hBpp_card : (B_pp.card : ℝ) ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (B_pp.card : ℝ) ≤ ∑ n ∈ B_pp, npAvg X K₀ n := by
      have := Finset.sum_le_sum (s := B_pp) fun n hn => (Finset.mem_filter.mp hn).2
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
    have h2 : ∑ n ∈ B_pp, npAvg X K₀ n ≤ ∑ n ∈ I, npAvg X K₀ n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      · unfold npAvg; exact div_nonneg (Finset.sum_nonneg fun t _ => Goldbach.Exc.npL_nonneg _) hlk_pos.le
    have h3 := sum_npAvg_le X K₀ (by omega) hl_pos hK2l_lt
    linarith
  -- (2) L² bound on `B_miss`
  have hBmiss_card : (B_miss.card : ℝ) ≤ (ε / 8) * (X : ℝ) := by
    have heach : ∀ n ∈ B_miss, (2 : ℝ) ≤ (vMAvg X K₀ n - 2) ^ 2 := by
      intro n hn
      obtain ⟨hnI, hnotrep, hnp_lt⟩ := Finset.mem_filter.mp hn
      have hnI' := (Finset.mem_filter.mp hnI).1
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI'
      -- Since `¬ isRep K₀ n`, for every `t : Fin K₀ → Fin l`, `n - powSum t` is NOT prime!
      have hnotprime : ∀ t : Fin K₀ → Fin l, ¬ (n - Goldbach.Linnik.powSum t).Prime := by
        intro t hp
        apply hnotrep
        refine ⟨n - Goldbach.Linnik.powSum t, hp, K₀, le_rfl, fun i => (t i).val + 1, ?_⟩
        have hle : Goldbach.Linnik.powSum t ≤ A := Goldbach.LinnikAssembly.powSum_le t
        unfold Goldbach.Linnik.powSum at hle ⊢
        dsimp only
        omega
      have hv_eq : vMAvg X K₀ n = npAvg X K₀ n := by
        unfold vMAvg npAvg
        congr 1
        refine Finset.sum_congr rfl fun t _ => (Goldbach.Exc.npL_of_not_prime (hnotprime t)).symm
      rw [hv_eq]
      have hnp_nn : 0 ≤ npAvg X K₀ n := by
        unfold npAvg; exact div_nonneg (Finset.sum_nonneg fun t _ => Goldbach.Exc.npL_nonneg _) hlk_pos.le
      nlinarith
    have hsum_miss : (2 : ℝ) * (B_miss.card : ℝ) ≤ ∑ n ∈ I_odd, (vMAvg X K₀ n - 2) ^ 2 := by
      have h1 : (2 : ℝ) * (B_miss.card : ℝ) ≤ ∑ n ∈ B_miss, (vMAvg X K₀ n - 2) ^ 2 := by
        have := Finset.sum_le_sum heach
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
    have htri : ∑ n ∈ I_odd, (vMAvg X K₀ n - 2) ^ 2 ≤
        2 * (∑ n ∈ I, (diffAvg X K₀ n) ^ 2) + 2 * (∑ n ∈ I_odd, (modelAvg X K₀ n - 2) ^ 2) := by
      have hpt : ∀ n ∈ I_odd, (vMAvg X K₀ n - 2) ^ 2 ≤
          2 * (diffAvg X K₀ n) ^ 2 + 2 * (modelAvg X K₀ n - 2) ^ 2 := by
        intro n _
        have hsplit : vMAvg X K₀ n - 2 = diffAvg X K₀ n + (modelAvg X K₀ n - 2) := by
          unfold vMAvg diffAvg modelAvg
          rw [Finset.sum_sub_distrib, sub_div]; ring
        rw [hsplit]
        nlinarith [sq_nonneg (diffAvg X K₀ n - (modelAvg X K₀ n - 2))]
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have h2 : ∑ n ∈ I_odd, (diffAvg X K₀ n) ^ 2 ≤ ∑ n ∈ I, (diffAvg X K₀ n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      linarith
    have hdiff_bd := (sum_diffAvg_sq_le_integral X K₀ hl_pos hK2l_lt).trans hFX
    have hY_eq : (N : ℝ) = 2 * (X : ℝ) := by unfold N Goldbach.Y; push_cast; rfl
    change ∑ n ∈ I, (diffAvg X K₀ n) ^ 2 ≤ (ε / 32) * (N : ℝ) at hdiff_bd
    change ∑ n ∈ I_odd, (modelAvg X K₀ n - 2) ^ 2 ≤ (ε / 32) * (N : ℝ) at hMX
    rw [hY_eq] at hdiff_bd hMX
    have heqε : ε / 32 * (2 * (X : ℝ)) = ε / 16 * (X : ℝ) := by ring
    linarith only [hsum_miss, htri, hdiff_bd, hMX, heqε]
  -- (3) Count odd represented integers in `I_odd ⊆ (Icc 1 (2*X)).filter (Odd ∧ isRep)`
  have hIodd_card : (X : ℝ) - ((A : ℝ) / 2 + 1) ≤ (I_odd.card : ℝ) := by
    have hI_all : (Finset.Icc 1 (2 * X)).filter Odd ⊆ I_odd ∪ (Finset.Icc 1 A).filter Odd := by
      intro n hn
      obtain ⟨hnI, hno⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
      rw [Finset.mem_union]
      by_cases hA : n ≤ A
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hA⟩, hno⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [N, Goldbach.Y]; omega⟩, hno⟩
    have hcard_full : ((Finset.Icc 1 (2 * X)).filter Odd).card = X := by
      have hbij : ((Finset.Icc 1 (2 * X)).filter Odd) = (Finset.range X).image (fun k => 2 * k + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Nat.odd_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ho⟩; exact ⟨n / 2, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hcard_small : ((Finset.Icc 1 A).filter Odd).card ≤ A / 2 + 1 := by
      have hsub : ((Finset.Icc 1 A).filter Odd) ⊆ (Finset.range (A / 2 + 1)).image (fun k => 2 * k + 1) := by
        intro n hn
        obtain ⟨hnI, hno⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
        rw [Nat.odd_iff] at hno
        exact Finset.mem_image.mpr ⟨n / 2, Finset.mem_range.mpr (by omega), by omega⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    have hle := (Finset.card_le_card hI_all).trans (Finset.card_union_le _ _)
    rw [hcard_full] at hle
    have hleR : (X : ℝ) ≤ (I_odd.card : ℝ) + ((A / 2 : ℕ) : ℝ) + 1 := by
      have : X ≤ I_odd.card + (A / 2 + 1) := le_trans hle (Nat.add_le_add_left hcard_small _)
      exact_mod_cast (by omega : X ≤ I_odd.card + A / 2 + 1)
    have hdiv_le : ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hcover : I_odd ⊆ ((Finset.Icc 1 (2 * X)).filter (fun n => Odd n ∧ isRep K₀ n)) ∪ (B_pp ∪ B_miss) := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hrep : isRep K₀ n
    · left
      obtain ⟨hnI, hno⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [N, Goldbach.Y] at h2; omega⟩, hno, hrep⟩
    · right
      by_cases hnp : (1 / 2 : ℝ) ≤ npAvg X K₀ n
      · left; exact Finset.mem_filter.mpr ⟨hn, hnp⟩
      · right; exact Finset.mem_filter.mpr ⟨hn, hrep, not_le.mp hnp⟩
  have hcard_cov := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hcard_covR : (I_odd.card : ℝ) ≤
      (((Finset.Icc 1 (2 * X)).filter (fun n => Odd n ∧ isRep K₀ n)).card : ℝ) +
        (B_pp.card : ℝ) + (B_miss.card : ℝ) := by
    exact_mod_cast (by omega : I_odd.card ≤
      ((Finset.Icc 1 (2 * X)).filter (fun n => Odd n ∧ isRep K₀ n)).card + B_pp.card + B_miss.card)
  linarith [hIodd_card, hcard_covR, hBpp_card, hBmiss_card, hK2l_eps, hpp_eps]

private theorem gallagher_main :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, 1 ≤ K ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          (1 - ε) * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n : ℕ =>
              ∃ p : ℕ, Nat.Prime p ∧ ∃ m : ℕ, m ≤ K ∧
                ∃ es : Fin m → ℕ,
                  p + Finset.sum Finset.univ (fun i : Fin m => 2 ^ (es i)) = n)).card : ℝ) := by
  intro ε hε
  obtain ⟨K₀, hK₀, X₀, hX₀, hodd⟩ := odd_density_one ε hε
  refine ⟨K₀ + 1, by omega, max (2 * X₀ + 2) (⌈4 / ε⌉₊ + 4), le_trans (by decide : 2 ≤ 2 * 2 + 2) (le_trans (by omega) (le_max_left _ _)), ?_⟩
  intro N hN
  set X : ℕ := N / 2
  have hX : X₀ ≤ X := by
    have : 2 * X₀ + 2 ≤ N := le_trans (le_max_left _ _) hN
    dsimp [X]; omega
  have hN_big : ⌈4 / ε⌉₊ + 4 ≤ N := le_trans (le_max_right _ _) hN
  set A_odd := (Finset.Icc 1 (2 * X)).filter (fun n => Odd n ∧ isRep K₀ n)
  set A_even := A_odd.image (fun n => n + 1)
  set Target := (Finset.Icc 1 N).filter (fun n : ℕ => isRep (K₀ + 1) n)
  have hodd_sub : A_odd ⊆ Target := by
    intro n hn
    obtain ⟨hnI, _, p, hp, m, hm, es, heq⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by dsimp [X] at h2; omega⟩,
      p, hp, m, by omega, es, heq⟩
  have heven_sub : A_even ⊆ Target := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hkI, hko, p, hp, m, hm, es, heq⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hkI
    -- Since `k` is odd and `k ≤ 2 * X`, we have `k + 1 ≤ 2 * X ≤ N`!
    have hk_lt : k < 2 * X := by
      obtain ⟨r, rfl⟩ := hko; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [X] at hk_lt; omega⟩,
      p, hp, m + 1, by omega, (Fin.cons (0 : ℕ) es : Fin (m + 1) → ℕ), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, pow_zero]
    omega
  have hdisj : Disjoint A_odd A_even := by
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn2
    have ho1 := (Finset.mem_filter.mp hn1).2.1
    have ho2 := (Finset.mem_filter.mp hk).2.1
    obtain ⟨r1, hr1⟩ := ho1; obtain ⟨r2, hr2⟩ := ho2
    omega
  have hcard_even : A_even.card = A_odd.card :=
    Finset.card_image_of_injective _ (fun a b h => by omega)
  have hcard_target : 2 * A_odd.card ≤ Target.card := by
    have hu := Finset.card_le_card (Finset.union_subset hodd_sub heven_sub)
    rw [Finset.card_union_of_disjoint hdisj, hcard_even] at hu
    omega
  have hcard_targetR : 2 * (A_odd.card : ℝ) ≤ (Target.card : ℝ) := by exact_mod_cast hcard_target
  have hodd_bd := hodd X hX
  have h2X : (N : ℝ) - 1 ≤ 2 * (X : ℝ) := by
    have : N ≤ 2 * X + 1 := by dsimp [X]; omega
    have : (N : ℝ) ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h1_le : (1 : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    have h1 : 4 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / ε⌉₊ ≤ N))
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 2)
    have heq : (ε / 2) * (4 / ε) = 2 := by field_simp [hε.ne']; ring
    linarith only [hmul, heq]
  change (1 - ε) * (N : ℝ) ≤ (Target.card : ℝ)
  by_cases hε4 : 1 ≤ ε
  · have hnn : (0 : ℝ) ≤ (Target.card : ℝ) := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  · push Not at hε4
    have h14 : 0 ≤ 1 - ε / 4 := by linarith
    have hlow' : (1 - ε) * (N : ℝ) ≤ 2 * ((1 - ε / 4) * (X : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h2X h14
      nlinarith [hm, h1_le]
    exact hlow'.trans (by linarith [hodd_bd, hcard_targetR])

end

end Gallagher1975

theorem Conjectures.Goldbach.Gallagher1975PrimesPlusPowersOfTwoDensityOne : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ K : ℕ, 1 ≤ K ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N →
      (1 - ε) * (N : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∃ p : ℕ, Nat.Prime p ∧ ∃ m : ℕ, m ≤ K ∧
            ∃ es : Fin m → ℕ,
              p + Finset.sum Finset.univ (fun i : Fin m => 2 ^ (es i)) = n)).card : ℝ)) := by
  let _ := Classical.propDecidable
  convert Gallagher1975.gallagher_main
