import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type1
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1HarmanAux
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1ModClean

/-!
`Part1MinorantChar`: GRH character-sum wrappers for all three Type II sequences (`Step-1` primes,
`Leaves_T2_lo` prime-fiber products, `Leaves_T2_hi` `z`-rough numbers), plus the asymptotic dyadic
`L¹` AP-discrepancy wrapper `part1_gap1B_box_L1_bound` for Gap 1B.
-/

namespace MaynardPascadi.Part1MinorantChar

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean

noncomputable section

/-! ### 1. Asymptotic growth helpers (`log x` vs `x^ε` and `√z₀`) -/

/-- For any `C > 0`, `B ≥ 0`, `ε > 0`, eventually `C * (Real.log x) ^ B ≤ x ^ ε`. -/
theorem eventually_const_log_rpow_le_rpow (C B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ B ≤ x ^ ε := by
  have ht := (isLittleO_log_rpow_rpow_atTop B hε).tendsto_div_nhds_zero
  have hsmall := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht) (1 / (max |C| 1)) (by positivity))
  filter_upwards [hsmall, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) ((Real.le_log_iff_exp_le hxpos).mpr hxe)
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx
  have h1 : (Real.log x) ^ B ≤ x ^ ε / max |C| 1 := by
    rw [div_lt_iff₀ hxε] at hx; rw [le_div_iff₀ (by positivity)]
    have h2 : (Real.log x) ^ B * max |C| 1 ≤ (1 / max |C| 1 * x ^ ε) * max |C| 1 :=
      mul_le_mul_of_nonneg_right hx.le (by positivity)
    have hne : max |C| 1 ≠ 0 := by positivity
    have h3 : (1 / max |C| 1 * x ^ ε) * max |C| 1 = x ^ ε := by field_simp [hne]
    linarith only [h2, h3]
  have hC_le : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  calc C * (Real.log x) ^ B ≤ max |C| 1 * (Real.log x) ^ B := mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ ≤ max |C| 1 * (x ^ ε / max |C| 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = x ^ ε := by field_simp [(by positivity : max |C| 1 ≠ 0)]

/-- Standard Harman rough-sieve cutoff `z₀(x) = ⌊exp(log x / (8000 * (log log x + 10)))⌋₊`. -/
def harmanZ0 (x : ℝ) : ℕ :=
  ⌊Real.exp (Real.log x / (8000 * (Real.log (Real.log x) + 10)))⌋₊

/-- Eventually `C * (Real.log x) ^ B ≤ Real.sqrt (harmanZ0 x : ℝ)` for every `C, B`. -/
theorem eventually_const_log_rpow_le_sqrt_harmanZ0 (C B : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ B ≤ Real.sqrt (harmanZ0 x : ℝ) := by
  set K : ℝ := max B 0 + max |C| 1 + 10
  have hK_pos : 0 < K := by dsimp only [K]; linarith [le_max_right B 0, le_max_right |C| 1]
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [le_max_right B 0, le_max_right |C| 1]
  have h1 := eventually_const_log_rpow_le_rpow (64000 * K) (2 : ℝ) (1 : ℝ) (by norm_num)
  have h2 := Filter.Tendsto.eventually Real.tendsto_log_atTop h1
  filter_upwards [h2, Filter.eventually_ge_atTop (Real.exp (Real.exp 20))] with x hlog_dom hxe
  have hlog_ge : Real.exp 20 ≤ Real.log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hxe)).mpr hxe
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlog_ge
  have hlog_ge1 : 1 ≤ Real.log x := by linarith only [Real.add_one_le_exp (20 : ℝ), hlog_ge]
  have hll_ge : (20 : ℝ) ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge
  have hden_pos : 0 < 8000 * (Real.log (Real.log x) + 10) := by linarith
  have hll_add : Real.log (Real.log x) + 10 ≤ 2 * Real.log (Real.log x) := by linarith
  have hlog_dom' : 64000 * K * (Real.log (Real.log x)) ^ 2 ≤ Real.log x := by
    rw [Real.rpow_one, Real.rpow_two] at hlog_dom; exact hlog_dom
  have hexp_ge : 4 * K * Real.log (Real.log x) ≤ Real.log x / (8000 * (Real.log (Real.log x) + 10)) := by
    rw [le_div_iff₀ hden_pos]
    calc 4 * K * Real.log (Real.log x) * (8000 * (Real.log (Real.log x) + 10))
        ≤ 4 * K * Real.log (Real.log x) * (8000 * (2 * Real.log (Real.log x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll_add (by norm_num)) (by positivity)
      _ = 64000 * K * (Real.log (Real.log x)) ^ 2 := by ring
      _ ≤ Real.log x := hlog_dom'
  have hz_ge : (Real.log x) ^ (4 * K) / 2 ≤ (harmanZ0 x : ℝ) := by
    have hpow : (Real.log x) ^ (4 * K) ≤ Real.exp (Real.log x / (8000 * (Real.log (Real.log x) + 10))) := by
      rw [Real.rpow_def_of_pos hlog_pos, mul_comm]; exact Real.exp_le_exp.mpr hexp_ge
    have hge2 : (2 : ℝ) ≤ (Real.log x) ^ (4 * K) := by
      calc (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [Real.add_one_le_exp (20 : ℝ), hlog_ge]
        _ ≤ (Real.log x) ^ (4 * K) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith only [hK1])
    unfold harmanZ0
    linarith only [Nat.lt_floor_add_one (Real.exp (Real.log x / (8000 * (Real.log (Real.log x) + 10)))), hpow, hge2]
  have hsq_le : (max |C| 1 * (Real.log x) ^ (max B 0)) ^ 2 ≤ (harmanZ0 x : ℝ) := by
    have h1 : (max |C| 1) ^ 2 ≤ (Real.log x) ^ (2 * max |C| 1) := by
      have hm1 : (1 : ℝ) ≤ max |C| 1 := le_max_right _ _
      have hlin : max |C| 1 ≤ (Real.log x) ^ (max |C| 1) := by
        rw [Real.rpow_def_of_pos hlog_pos]
        have h2 : max |C| 1 ≤ Real.log (Real.log x) * max |C| 1 := by nlinarith only [hll_ge, hm1]
        linarith only [Real.add_one_le_exp (Real.log (Real.log x) * max |C| 1), h2]
      calc (max |C| 1) ^ 2 ≤ ((Real.log x) ^ (max |C| 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ = (Real.log x) ^ (2 * max |C| 1) := by rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
    have h2 : (2 : ℝ) ≤ (Real.log x) ^ (20 : ℝ) := by
      calc (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [Real.add_one_le_exp (20 : ℝ), hlog_ge]
        _ ≤ (Real.log x) ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
    have hprod : (max |C| 1 * (Real.log x) ^ (max B 0)) ^ 2 * 2 ≤ (Real.log x) ^ (4 * K) := by
      rw [mul_pow, sq ((Real.log x) ^ (max B 0)), ← Real.rpow_add hlog_pos]
      calc (max |C| 1) ^ 2 * (Real.log x) ^ (max B 0 + max B 0) * 2
          ≤ (Real.log x) ^ (2 * max |C| 1) * (Real.log x) ^ (max B 0 + max B 0) * (Real.log x) ^ (20 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by norm_num) (by positivity)
        _ = (Real.log x) ^ (2 * max |C| 1 + (max B 0 + max B 0) + 20) := by
            rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
        _ ≤ (Real.log x) ^ (4 * K) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by dsimp only [K]; linarith [le_max_right B 0, le_max_right |C| 1])
    linarith only [hprod, hz_ge]
  have hC_le : C * (Real.log x) ^ B ≤ max |C| 1 * (Real.log x) ^ (max B 0) :=
    mul_le_mul ((le_abs_self C).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_left B 0)) (by positivity) (by positivity)
  exact hC_le.trans (Real.le_sqrt_of_sq_le hsq_le)

/-! ### 2. GRH character-sum wrappers for all three Type II sequences -/

/-- GRH character bound on prime intervals `(N₁, N₂]` (`Step-1` Type II). -/
theorem grh_char_bound_prime_Icc :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → 2 ≤ f →
        ∀ (N₁ N₂ P₀ : ℕ), 2 ≤ P₀ → P₀ ≤ N₁ → N₁ ≤ N₂ →
          ‖∑ p ∈ (Finset.Icc (N₁ + 1) N₂).filter Nat.Prime, ψ (p : ZMod f)‖ ≤
            (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (N₂ : ℝ))) ^ 2 + 1) *
              ((N₂ : ℝ) / Real.sqrt (P₀ : ℝ)) := by
  obtain ⟨C_pf, hC_pf, hpf⟩ := grh_prime_fiber_char_bound
  refine ⟨C_pf, hC_pf, ?_⟩
  intro f _ ψ hprim hf2 N₁ N₂ P₀ hP0 hP0N1 hN12
  have hne1 : ψ ≠ 1 := by
    intro h1; subst h1
    have hcond : (1 : DirichletCharacter ℂ f).conductor = 1 := DirichletCharacter.conductor_one
    have hfeq : (1 : DirichletCharacter ℂ f).conductor = f := hprim
    omega
  have hbd := hpf f ψ hne1 N₂ P₀ 1 (by omega) (by omega) (by omega) le_rfl {1} (fun _ => 1)
    (fun _ => N₁) (fun _ => N₂)
    (fun r hr => by
      rw [Finset.mem_singleton.mp hr]
      exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos (by omega) (by omega)⟩)
    (fun _ _ => by simp)
    (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact ⟨by omega, by simp⟩)
  simp only [Finset.sum_singleton, one_mul, Nat.coprime_one_right_eq_true, and_true, Nat.cast_one,
    Real.log_one, mul_zero] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hφ : (Nat.totient f : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hC_pf.le)
    (sq_nonneg (Real.log (2 * (f : ℝ) * (N₂ : ℝ))))
  linarith only [h1]

/-- GRH character bound on `Leaves_T2_lo` boxes (`subsetProd S ∈ (N₁, N₂]`, `S.min' h ∈ (P₁, P₂]`,
with an arbitrary parent predicate `parPred` such as `Even` or `Odd` cardinality!). -/
theorem grh_char_bound_leaves_lo :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → 2 ≤ f →
        ∀ (z₀ Y_a Y_b Y_lo P₁ P₂ N₁ N₂ : ℕ) (parPred : Finset ℕ → Prop),
          2 ≤ z₀ → z₀ ≤ Y_a → Y_a ≤ Y_lo → z₀ ≤ N₂ →
          let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
          let S_box := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S =>
            parPred (subsetParent S) ∧
            (∀ h : S.Nonempty, P₁ < S.min' h ∧ S.min' h ≤ P₂) ∧
            Y_a < subsetProd S ∧ subsetProd S ≤ Y_lo ∧
            N₁ < subsetProd S ∧ subsetProd S ≤ N₂)
          ‖∑ n ∈ S_box.image subsetProd, ψ (n : ZMod f)‖ ≤
            (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (N₂ : ℝ))) ^ 2 + 1) *
              ((N₂ : ℝ) / Real.sqrt (z₀ : ℝ)) := by
  obtain ⟨C_pf, hC_pf, hpf⟩ := grh_prime_fiber_char_bound
  refine ⟨C_pf, hC_pf, ?_⟩
  intro f _ ψ hprim hf2 z₀ Y_a Y_b Y_lo P₁ P₂ N₁ N₂ parPred hz2 hzYa hYalo hzN2
  dsimp only
  have hne1 : ψ ≠ 1 := by
    intro h1; subst h1
    have hcond : (1 : DirichletCharacter ℂ f).conductor = 1 := DirichletCharacter.conductor_one
    have hfeq : (1 : DirichletCharacter ℂ f).conductor = f := hprim
    omega
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set S_box := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S =>
    parPred (subsetParent S) ∧
    (∀ h : S.Nonempty, P₁ < S.min' h ∧ S.min' h ≤ P₂) ∧
    Y_a < subsetProd S ∧ subsetProd S ≤ Y_lo ∧
    N₁ < subsetProd S ∧ subsetProd S ≤ N₂)
  set T_unf := P_a.powerset.filter (fun T => T.Nonempty ∧ IsUnfolded Y_a Y_b T ∧ parPred T ∧ subsetProd T ≤ N₂ / z₀)
  -- `subsetProd` is injective on `P_a.powerset` (since `P_a ⊆ primeSetUpTo Y_a`)!
  have hPa_sub : P_a ⊆ primeSetUpTo Y_a := fun p hp => by
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hpI).2⟩, hpP⟩
  have hprod_inj : Set.InjOn subsetProd (P_a.powerset : Set (Finset ℕ)) := fun S₁ h1 S₂ h2 heq =>
    setProd_injOn_powerset Y_a
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1).trans hPa_sub))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h2).trans hPa_sub)) heq
  set R_set := T_unf.image subsetProd
  -- Recover the unique parent `T ∈ T_unf` from `r ∈ R_set` via `Classical.choose`:
  let T_of : ℕ → Finset ℕ := fun r =>
    if h : ∃ T ∈ T_unf, subsetProd T = r then Classical.choose h else ∅
  have hT_of : ∀ T ∈ T_unf, T_of (subsetProd T) = T := fun T hT => by
    have hex : ∃ T' ∈ T_unf, subsetProd T' = subsetProd T := ⟨T, hT, rfl⟩
    dsimp only [T_of]; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    exact hprod_inj (Finset.mem_filter.mp hspec.1).1 (Finset.mem_filter.mp hT).1 hspec.2
  let L_fn : ℕ → ℕ := fun r => max (max z₀ P₁) (max (Y_a / r) (N₁ / r))
  let U_fn : ℕ → ℕ := fun r =>
    if h : (T_of r).Nonempty then min (min ((T_of r).min' h - 1) P₂) (min (Y_lo / r) (N₂ / r)) else 0
  -- Exact bijection between `S_box.image subsetProd` and `{(r, p) : r ∈ R_set, p ∈ (Icc (L_fn r + 1) (U_fn r)).filter Prime}`!
  have hsum_eq : (∑ n ∈ S_box.image subsetProd, ψ (n : ZMod f)) =
      ∑ r ∈ R_set, (1 : ℂ) *
        ∑ p ∈ (Finset.Icc (L_fn r + 1) (U_fn r)).filter (fun p => p.Prime ∧ Nat.Coprime (r * p) 1),
          ψ ((r * p : ℕ) : ZMod f) := by
    simp_rw [one_mul, Nat.coprime_one_right_eq_true, and_true]
    rw [(Finset.sum_sigma R_set (fun r => (Finset.Icc (L_fn r + 1) (U_fn r)).filter Nat.Prime)
      (fun x : (Σ _ : ℕ, ℕ) => ψ ((x.1 * x.2 : ℕ) : ZMod f))).symm]
    refine Finset.sum_bij (fun n hn =>
      let S := Classical.choose (Finset.mem_image.mp hn)
      ⟨subsetProd (subsetParent S), if h : S.Nonempty then S.min' h else 0⟩) ?_ ?_ ?_ ?_
    · intro n hn
      set S := Classical.choose (Finset.mem_image.mp hn)
      have hS_spec := Classical.choose_spec (Finset.mem_image.mp hn)
      have hS_box : S ∈ S_box := hS_spec.1
      obtain ⟨hS_leaf_m, hparP, hminP, hYa_lt, hYlo_le, hN1_lt, hN2_le⟩ := Finset.mem_filter.mp hS_box
      obtain ⟨hSP_m, hLeaf⟩ := Finset.mem_filter.mp hS_leaf_m
      have hSP : S ⊆ P_a := Finset.mem_powerset.mp hSP_m
      have hne : S.Nonempty := hLeaf.1
      set T := subsetParent S
      set p := S.min' hne
      have hprod_eq : subsetProd S = subsetProd T * p := by
        unfold subsetProd; dsimp only [T, p]; unfold subsetParent
        rw [dite_eq_left hne, mul_comm]; exact (Finset.mul_prod_erase S id (Finset.min'_mem S hne)).symm
      have hp_Pa : p ∈ P_a := hSP (Finset.min'_mem S hne)
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp_Pa).2
      have hp_gt_z0 : z₀ < p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_Pa).1).1; omega
      have hp_le_Ya : p ≤ Y_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_Pa).1).2
      have hT_ne : T.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : subsetProd T = 1 := by rw [hemp]; unfold subsetProd; simp
        rw [hprod_eq, this, one_mul] at hYa_lt; omega
      have hT_sub : T ⊆ P_a := fun q hq => by
        dsimp only [T] at hq; unfold subsetParent at hq; rw [dite_eq_left hne] at hq
        exact hSP (Finset.mem_of_mem_erase hq)
      have hT_prod_le : subsetProd T ≤ N₂ / z₀ := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have h1 : subsetProd T * z₀ ≤ subsetProd T * p := Nat.mul_le_mul_left _ hp_gt_z0.le
        omega
      have hT_in : T ∈ T_unf := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hT_sub, hT_ne, hLeaf.2.1, hparP, hT_prod_le⟩
      have hr_in : subsetProd T ∈ R_set := Finset.mem_image.mpr ⟨T, hT_in, rfl⟩
      have hT_pos : 0 < subsetProd T := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hT_sub hq)).2.pos
      have hp_lt_Tmin : p < T.min' hT_ne := by
        have hT_eq : T = S.erase p := by dsimp only [T, p]; unfold subsetParent; exact dite_eq_left hne
        have hmem : T.min' hT_ne ∈ S.erase p := hT_eq ▸ Finset.min'_mem T hT_ne
        exact lt_of_le_of_ne (Finset.min'_le S _ (Finset.mem_of_mem_erase hmem)) (Ne.symm (Finset.mem_erase.mp hmem).1)
      dsimp only; rw [dite_eq_left hne]
      refine Finset.mem_sigma.mpr ⟨hr_in, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp_pr⟩⟩
      · dsimp only [L_fn]
        have h1 : P₁ < p := (hminP hne).1
        have h2 : Y_a / subsetProd T < p := Nat.div_lt_of_lt_mul (by rw [← hprod_eq]; exact hYa_lt)
        have h3 : N₁ / subsetProd T < p := Nat.div_lt_of_lt_mul (by rw [← hprod_eq]; exact hN1_lt)
        dsimp only [T, p] at h1 h2 h3 hp_gt_z0
        omega
      · dsimp only [U_fn]; rw [hT_of T hT_in, dite_eq_left hT_ne]
        have h1 : p ≤ P₂ := (hminP hne).2
        have h2 : p ≤ Y_lo / subsetProd T := (Nat.le_div_iff_mul_le hT_pos).mpr (by rw [mul_comm, ← hprod_eq]; exact hYlo_le)
        have h3 : p ≤ N₂ / subsetProd T := (Nat.le_div_iff_mul_le hT_pos).mpr (by rw [mul_comm, ← hprod_eq]; exact hN2_le)
        dsimp only [T, p] at h1 h2 h3 hp_lt_Tmin ⊢
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      set S₁ := Classical.choose (Finset.mem_image.mp hn₁)
      set S₂ := Classical.choose (Finset.mem_image.mp hn₂)
      have h1 := Classical.choose_spec (Finset.mem_image.mp hn₁)
      have h2 := Classical.choose_spec (Finset.mem_image.mp hn₂)
      have hne1 : S₁.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.1
      have hne2 : S₂.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.1
      dsimp only at heq; rw [dite_eq_left hne1, dite_eq_left hne2] at heq
      have hr_eq : subsetProd (subsetParent S₁) = subsetProd (subsetParent S₂) := congrArg Sigma.fst heq
      have hp_eq : S₁.min' hne1 = S₂.min' hne2 := by
        have h := congrArg Sigma.snd heq; simpa using h
      have hprod1 : subsetProd S₁ = subsetProd (subsetParent S₁) * S₁.min' hne1 := by
        unfold subsetProd subsetParent; rw [dite_eq_left hne1, mul_comm]; exact (Finset.mul_prod_erase S₁ id (Finset.min'_mem S₁ hne1)).symm
      have hprod2 : subsetProd S₂ = subsetProd (subsetParent S₂) * S₂.min' hne2 := by
        unfold subsetProd subsetParent; rw [dite_eq_left hne2, mul_comm]; exact (Finset.mul_prod_erase S₂ id (Finset.min'_mem S₂ hne2)).symm
      rw [← h1.2, ← h2.2, hprod1, hprod2, hr_eq, hp_eq]
    · rintro ⟨r, p⟩ hrp
      obtain ⟨hr_in, hp_in⟩ := Finset.mem_sigma.mp hrp
      obtain ⟨T, hT_in, rfl⟩ := Finset.mem_image.mp hr_in
      obtain ⟨hTP_m, hT_ne, hT_unf, hT_par, _⟩ := Finset.mem_filter.mp hT_in
      have hTP : T ⊆ P_a := Finset.mem_powerset.mp hTP_m
      obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp_in
      obtain ⟨hpL, hpU⟩ := Finset.mem_Icc.mp hpI
      dsimp only [L_fn] at hpL
      dsimp only [U_fn] at hpU; rw [hT_of T hT_in, dite_eq_left hT_ne] at hpU
      have hT_pos : 0 < subsetProd T := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hTP hq)).2.pos
      have hp_lt_all : ∀ q ∈ T, p < q := fun q hq => by
        have hmin := Finset.min'_le T q hq
        have hTmin_ge2 : 2 ≤ T.min' hT_ne := (Finset.mem_filter.mp (hTP (Finset.min'_mem T hT_ne))).2.two_le
        omega
      have hp_Pa : p ∈ P_a := by
        have hle : T.min' hT_ne ≤ Y_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTP (Finset.min'_mem T hT_ne))).1).2
        have hTmin_ge2 : 2 ≤ T.min' hT_ne := (Finset.mem_filter.mp (hTP (Finset.min'_mem T hT_ne))).2.two_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_pr⟩
      set S := insert p T
      have hS_sub : S ⊆ P_a := Finset.insert_subset hp_Pa hTP
      have hpar_min := subsetParent_insert_min hp_lt_all
      have hp_notT : p ∉ T := fun h => lt_irrefl p (hp_lt_all p h)
      have hS_prod : subsetProd S = subsetProd T * p := by
        unfold subsetProd; rw [Finset.prod_insert hp_notT, mul_comm]
      have hYa_lt : Y_a < subsetProd S := by
        rw [hS_prod, mul_comm]; exact (Nat.div_lt_iff_lt_mul hT_pos).mp (by omega)
      have hYlo_le : subsetProd S ≤ Y_lo := by
        rw [hS_prod, mul_comm]; exact (Nat.le_div_iff_mul_le hT_pos).mp (by omega)
      have hN1_lt : N₁ < subsetProd S := by
        rw [hS_prod, mul_comm]; exact (Nat.div_lt_iff_lt_mul hT_pos).mp (by omega)
      have hN2_le : subsetProd S ≤ N₂ := by
        rw [hS_prod, mul_comm]; exact (Nat.le_div_iff_mul_le hT_pos).mp (by omega)
      have hnot_unf : ¬ IsUnfolded Y_a Y_b S := fun hu =>
        not_le_of_gt hYa_lt ((isUnfolded_nonempty_iff (Finset.insert_nonempty p T)).mp hu).2.1
      have hS_box : S ∈ S_box := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, Finset.insert_nonempty p T, hpar_min.1.symm ▸ hT_unf, hnot_unf⟩,
         hpar_min.1.symm ▸ hT_par,
         fun h => by rw [show S.min' h = p from hpar_min.2]; omega,
         hYa_lt, hYlo_le, hN1_lt, hN2_le⟩
      have hmem_img : subsetProd S ∈ S_box.image subsetProd := Finset.mem_image.mpr ⟨S, hS_box, rfl⟩
      refine ⟨subsetProd S, hmem_img, ?_⟩
      set S' := Classical.choose (Finset.mem_image.mp hmem_img)
      have hS'_spec := Classical.choose_spec (Finset.mem_image.mp hmem_img)
      have hS'_eq : S' = S := hprod_inj (Finset.mem_filter.mp (Finset.mem_filter.mp hS'_spec.1).1).1
        (Finset.mem_powerset.mpr hS_sub) hS'_spec.2
      dsimp only; rw [hS'_eq, dite_eq_left (Finset.insert_nonempty p T), hpar_min.1, hpar_min.2]
    · intro n hn
      set S := Classical.choose (Finset.mem_image.mp hn)
      have hS_spec := Classical.choose_spec (Finset.mem_image.mp hn)
      have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS_spec.1).1).2.1
      dsimp only; rw [dite_eq_left hne]
      have hprod : subsetProd (subsetParent S) * S.min' hne = n := by
        rw [← hS_spec.2]; unfold subsetProd subsetParent
        rw [dite_eq_left hne, mul_comm]; exact Finset.mul_prod_erase S id (Finset.min'_mem S hne)
      rw [hprod]
  rw [hsum_eq]
  have hbd := hpf f ψ hne1 N₂ z₀ 1 (by omega) (by omega) hzN2 le_rfl R_set (fun _ => 1) L_fn U_fn
    (fun r hr => by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hr
      have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hTP hq)).2.pos,
        (Finset.mem_filter.mp hT).2.2.2.2⟩)
    (fun _ _ => by simp)
    (fun r hr => by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨by dsimp only [L_fn]; omega, ?_⟩
      dsimp only [U_fn]; rw [hT_of T hT, dite_eq_left (Finset.mem_filter.mp hT).2.1]
      exact (min_le_right _ _).trans (min_le_right _ _))
  simp only [Nat.cast_one, Real.log_one, mul_zero] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hφ : (Nat.totient f : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hC_pf.le)
    (sq_nonneg (Real.log (2 * (f : ℝ) * (N₂ : ℝ))))
  linarith only [h1]

/-- GRH character bound on `z`-rough integers in `(N₁, N₂]` (`Leaves_T2_hi` Type II). -/
theorem grh_char_bound_rough_Icc :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → 2 ≤ f →
        ∀ (z₀ z N₁ N₂ : ℕ), 2 ≤ z₀ → z₀ ≤ z → z ≤ N₂ →
          ‖∑ m ∈ (Finset.Icc (N₁ + 1) N₂).filter (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z < p),
              ψ (m : ZMod f)‖ ≤
            (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (N₂ : ℝ))) ^ 2 + 1) *
              ((N₂ : ℝ) / Real.sqrt (z₀ : ℝ)) := by
  obtain ⟨C_pf, hC_pf, hpf⟩ := grh_prime_fiber_char_bound
  refine ⟨C_pf, hC_pf, ?_⟩
  intro f _ ψ hprim hf2 z₀ z N₁ N₂ hz2 hz0z hzN2
  have hne1 : ψ ≠ 1 := by
    intro h1; subst h1
    have hcond : (1 : DirichletCharacter ℂ f).conductor = 1 := DirichletCharacter.conductor_one
    have hfeq : (1 : DirichletCharacter ℂ f).conductor = f := hprim
    omega
  set M_set := (Finset.Icc (N₁ + 1) N₂).filter (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z < p)
  set R_set := (Finset.Icc 1 (N₂ / z₀)).filter (fun r => ∀ q ∈ r.primeFactors, z < q)
  let maxP : ℕ → ℕ := fun r => if h : r.primeFactors.Nonempty then r.primeFactors.max' h else 0
  let L_fn : ℕ → ℕ := fun r => max (max z (maxP r - 1)) (N₁ / r)
  let U_fn : ℕ → ℕ := fun r => N₂ / r
  -- Unique factorization `m = r * p` with `p = maxP m` (largest prime factor of `m`)!
  have hsum_eq : (∑ m ∈ M_set, ψ (m : ZMod f)) =
      ∑ r ∈ R_set, (1 : ℂ) *
        ∑ p ∈ (Finset.Icc (L_fn r + 1) (U_fn r)).filter (fun p => p.Prime ∧ Nat.Coprime (r * p) 1),
          ψ ((r * p : ℕ) : ZMod f) := by
    simp_rw [one_mul, Nat.coprime_one_right_eq_true, and_true]
    rw [(Finset.sum_sigma R_set (fun r => (Finset.Icc (L_fn r + 1) (U_fn r)).filter Nat.Prime)
      (fun x : (Σ _ : ℕ, ℕ) => ψ ((x.1 * x.2 : ℕ) : ZMod f))).symm]
    refine Finset.sum_bij (fun m _ => ⟨m / maxP m, maxP m⟩) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmI, hm2, hm_rough⟩ := Finset.mem_filter.mp hm
      have hne_pf : m.primeFactors.Nonempty := by
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
      have hp_mem : maxP m ∈ m.primeFactors := by dsimp only [maxP]; rw [dite_eq_left hne_pf]; exact Finset.max'_mem _ _
      obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
      have hp_gt : z < maxP m := hm_rough _ hp_mem
      set r := m / maxP m
      have hrm : r * maxP m = m := Nat.div_mul_cancel hp_dvd
      have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
      have hr_le : r ≤ N₂ / z₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have h1 : r * z₀ ≤ r * maxP m := Nat.mul_le_mul_left r (by omega)
        have := (Finset.mem_Icc.mp hmI).2; omega)
      have hr_rough : ∀ q ∈ r.primeFactors, z < q := fun q hq => by
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        exact hm_rough q (Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd), by omega⟩)
      have hmaxP_r : maxP r ≤ maxP m := by
        dsimp only [maxP]; split_ifs with hne_r
        · have hq := Finset.max'_mem _ hne_r
          obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          have hqm : r.primeFactors.max' hne_r ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd), by omega⟩
          exact Finset.le_max' _ _ hqm
        · exact Nat.zero_le _
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hr_le⟩, hr_rough⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp_pr⟩⟩
      · dsimp only [L_fn]
        have h1 : N₁ / r < maxP m := Nat.div_lt_of_lt_mul (by rw [hrm]; exact (Finset.mem_Icc.mp hmI).1)
        omega
      · dsimp only [U_fn]
        exact (Nat.le_div_iff_mul_le hr1).mpr (by rw [mul_comm, hrm]; exact (Finset.mem_Icc.mp hmI).2)
    · intro m₁ hm₁ m₂ hm₂ heq
      have hne1 : m₁.primeFactors.Nonempty := by
        have hm2 := (Finset.mem_filter.mp hm₁).2.1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m₁ ≠ 1)
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
      have hne2 : m₂.primeFactors.Nonempty := by
        have hm2 := (Finset.mem_filter.mp hm₂).2.1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m₂ ≠ 1)
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
      have hd1 : maxP m₁ ∣ m₁ := (Nat.mem_primeFactors.mp (by dsimp only [maxP]; rw [dite_eq_left hne1]; exact Finset.max'_mem _ _)).2.1
      have hd2 : maxP m₂ ∣ m₂ := (Nat.mem_primeFactors.mp (by dsimp only [maxP]; rw [dite_eq_left hne2]; exact Finset.max'_mem _ _)).2.1
      have hr_eq : m₁ / maxP m₁ = m₂ / maxP m₂ := congrArg Sigma.fst heq
      have hp_eq : maxP m₁ = maxP m₂ := by simpa using congrArg Sigma.snd heq
      rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hr_eq, hp_eq]
    · rintro ⟨r, p⟩ hrp
      obtain ⟨hr_in, hp_in⟩ := Finset.mem_sigma.mp hrp
      obtain ⟨hrI, hr_rough⟩ := Finset.mem_filter.mp hr_in
      obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp_in
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
      have hpL := (Finset.mem_Icc.mp hpI).1
      have hpU := (Finset.mem_Icc.mp hpI).2
      dsimp only [L_fn] at hpL; dsimp only [U_fn] at hpU
      have hp_gt_z : z < p := by omega
      have hmaxP_eq : maxP (r * p) = p := by
        have hp_mem : p ∈ (r * p).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_left p r, Nat.mul_ne_zero (by omega) hp_pr.ne_zero⟩
        have hne_pf : (r * p).primeFactors.Nonempty := ⟨p, hp_mem⟩
        dsimp only [maxP]; rw [dite_eq_left hne_pf]
        refine le_antisymm (Finset.max'_le _ _ _ fun q hq => ?_) (Finset.le_max' _ _ hp_mem)
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        rcases hqp.dvd_mul.mp hqd with hqr | hqpp
        · have hne_r : r.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqr, by omega⟩⟩
          have hle_mr : q ≤ maxP r := by
            dsimp only [maxP]; rw [dite_eq_left hne_r]
            exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hqp, hqr, by omega⟩)
          have hmr2 : 2 ≤ maxP r := (Nat.mem_primeFactors.mp (by dsimp only [maxP]; rw [dite_eq_left hne_r]; exact Finset.max'_mem _ _)).1.two_le
          omega
        · exact ((Nat.prime_dvd_prime_iff_eq hqp hp_pr).mp hqpp).le
      have hrp_in : r * p ∈ M_set := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hr1).mp (by omega)
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hpU
        · have := hp_pr.two_le; nlinarith only [hr1, this]
        · intro q hq
          obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          rcases hqp.dvd_mul.mp hqd with hqr | hqpp
          · exact hr_rough q (Nat.mem_primeFactors.mpr ⟨hqp, hqr, Nat.ne_of_gt hr1⟩)
          · rw [(Nat.prime_dvd_prime_iff_eq hqp hp_pr).mp hqpp]; exact hp_gt_z
      refine ⟨r * p, hrp_in, ?_⟩
      rw [hmaxP_eq, Nat.mul_div_cancel _ hp_pr.pos]
    · intro m hm
      have hne_pf : m.primeFactors.Nonempty := by
        have hm2 := (Finset.mem_filter.mp hm).2.1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
      have hd : maxP m ∣ m := (Nat.mem_primeFactors.mp (by dsimp only [maxP]; rw [dite_eq_left hne_pf]; exact Finset.max'_mem _ _)).2.1
      dsimp only; rw [Nat.div_mul_cancel hd]
  rw [hsum_eq]
  have hbd := hpf f ψ hne1 N₂ z₀ 1 (by omega) (by omega) (by omega) le_rfl R_set (fun _ => 1) L_fn U_fn
    (fun r hr => (Finset.mem_filter.mp hr).1)
    (fun _ _ => by simp)
    (fun r _ => ⟨by dsimp only [L_fn]; omega, le_rfl⟩)
  simp only [Nat.cast_one, Real.log_one, mul_zero] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hφ : (Nat.totient f : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hC_pf.le)
    (sq_nonneg (Real.log (2 * (f : ℝ) * (N₂ : ℝ))))
  linarith only [h1]


/-! ### 3. Asymptotic dyadic `L¹` AP-discrepancy wrapper for Gap 1B (Type I smooth) -/

set_option maxHeartbeats 800000 in
/-- Asymptotic wrapper around `part1_type1_smooth_bound`: for any `0 < δ ≤ 1e-8`, `A > 0`,
every clean dyadic `(D, R)` and Gap 1B box `(P, K)` satisfies
`‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)‖ ≤ x / (x^{1/100} * (log x)^{A + 15})`! -/
theorem part1_gap1B_box_L1_bound (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R L K_cap : ℕ) (K P : ℝ)
        (D_set P_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
        (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ),
        1 ≤ D → 1 ≤ R → 1 ≤ L →
        x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 ≤ (D : ℝ) →
        (D : ℝ) ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24) →
        x ^ ((1 : ℝ) / 2 - 2 * δ) / 4 ≤ (D : ℝ) * (R : ℝ) →
        (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) →
        x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 ≤ P →
        P ≤ 2 * x ^ ((1 : ℝ) / 2 + 5 * δ) →
        x ^ ((47 : ℝ) / 100) ≤ K →
        P * K ≤ 16 * x →
        ⌈3 * K⌉₊ ≤ K_cap →
        (∀ p ∈ P_set, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, Nat.Coprime (Int.natAbs (a d r)) (d * r) ∧ ‖c d r‖ ≤ 1) →
        ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)‖ ≤
          x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15)) := by
  obtain ⟨C_T1, hC_T1, hT1_thm⟩ := part1_type1_smooth_bound
  obtain ⟨C_bd, hC_bd, hDbd_rpow⟩ := card_divisors_le_rpow ((1 : ℝ) / 1000) (by norm_num)
  have hpoly_ev := eventually_const_log_rpow_le_rpow
    (max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10)) (10 * A + 100) ((1 : ℝ) / 1000) (by norm_num)
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 10000 ≤ x ∧
      max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) * (Real.log x) ^ (10 * A + 100) ≤ x ^ ((1 : ℝ) / 1000) :=
    (Filter.eventually_ge_atTop (Real.exp 10000)).and hpoly_ev
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₀ 10000, le_max_right _ _, ?_⟩
  intro x hx
  obtain ⟨hxe, hpoly⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (10000 : ℝ), hxe]
  have hlogx : 10000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hx1000_big : (10 ^ 10 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
    have h1 : (10 ^ 10 : ℝ) ≤ max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) := le_max_right _ _
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ (10 * A + 100) := Real.one_le_rpow hlog1 (by positivity)
    have h3 : (10 ^ 10 : ℝ) ≤ max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) * (Real.log x) ^ (10 * A + 100) := by
      simpa only [mul_one] using mul_le_mul h1 h2 zero_le_one (by positivity)
    exact h3.trans hpoly
  have hcrush : ∀ (c1 : ℝ), 0 ≤ c1 → c1 ≤ 10 ^ 10 → ∀ (e1 : ℝ), e1 ≤ 10 * A + 100 →
      c1 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4 * (Real.log x) ^ e1 ≤ x ^ ((1 : ℝ) / 1000) := fun c1 hc1 hc1le e1 he1 => by
    have h1 : c1 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4 ≤ max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1le (by positivity)) (by positivity)).trans (le_max_left _ _)
    have h2 : (Real.log x) ^ e1 ≤ (Real.log x) ^ (10 * A + 100) := Real.rpow_le_rpow_of_exponent_le hlog1 he1
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hpoly
  intro D R L K_cap K P D_set P_set R_set a c hD hR hL hDlo hDhi hDRlo hDRhi hPlo hPhi hKlo hPK hKcap hPset hDsub hRsub hac
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKlo
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hPlo
  set T_trunc : ℝ := x ^ ((1 : ℝ) / 200)
  set D_bd : ℝ := C_bd * (x ^ (2 : ℝ)) ^ ((1 : ℝ) / 1000)
  set H : ℕ := ⌈(4 * (D : ℝ) * (R : ℝ) / K) * T_trunc⌉₊
  have hTpos : 0 < T_trunc := by dsimp only [T_trunc]; positivity
  have hT1 : 1 ≤ T_trunc := Real.one_le_rpow hx1 (by norm_num)
  have hDbd_eq : D_bd = C_bd * x ^ ((1 : ℝ) / 500) := by
    dsimp only [D_bd]; rw [← Real.rpow_mul hxpos.le]; congr 2; norm_num
  have hDbd1 : 1 ≤ D_bd := by
    have h1 := hDbd_rpow 1 le_rfl; simp at h1
    rw [hDbd_eq]
    calc (1 : ℝ) ≤ C_bd := h1
      _ = C_bd * 1 := (mul_one _).symm
      _ ≤ C_bd * x ^ ((1 : ℝ) / 500) := mul_le_mul_of_nonneg_left (Real.one_le_rpow hx1 (by norm_num)) hC_bd.le
  have hR_le : (R : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 10 - 4 * δ) := by
    have h1 : (x ^ ((2 : ℝ) / 5 + 5 * δ) / 2) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) :=
      (mul_le_mul_of_nonneg_right hDlo (Nat.cast_nonneg _)).trans hDRhi
    have hsplit : x ^ ((1 : ℝ) / 2 + δ) = x ^ ((2 : ℝ) / 5 + 5 * δ) * x ^ ((1 : ℝ) / 10 - 4 * δ) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hpos := Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 5 + 5 * δ)
    nlinarith only [h1, hsplit, hpos]
  have hD_rpow_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7 + (1 : ℝ) / 1000) := by
    refine hDhi.trans ?_
    have hlogD : (Real.log x) ^ (6 * A + 24) ≤ x ^ ((1 : ℝ) / 1000) := by
      have h1 : (1 : ℝ) ≤ max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) :=
        (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans (le_max_right _ _)
      have h2 : (Real.log x) ^ (6 * A + 24) ≤ (Real.log x) ^ (10 * A + 100) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      have h3 : (Real.log x) ^ (6 * A + 24) ≤ max (10 ^ 10 * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) (10 ^ 10) * (Real.log x) ^ (10 * A + 100) := by
        simpa only [one_mul] using mul_le_mul h1 h2 (by positivity) (by positivity)
      exact h3.trans hpoly
    calc x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24)
        ≤ x ^ ((3 : ℝ) / 7) * x ^ ((1 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hlogD (by positivity)
      _ = x ^ ((3 : ℝ) / 7 + (1 : ℝ) / 1000) := (Real.rpow_add hxpos _ _).symm
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 (by norm_num)).trans hKlo
  have hP1 : 1 ≤ P := by
    have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := by
      calc (2 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by linarith only [hx1000_big]
        _ ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith only [h1, hPlo]
  have hK_hi : K ≤ 32 * x ^ ((1 : ℝ) / 2 + 5 * δ) := by
    have h1 : (x ^ ((1 : ℝ) / 2 - 5 * δ) / 2) * K ≤ 16 * x :=
      (mul_le_mul_of_nonneg_right hPlo hKpos.le).trans hPK
    have hsplit : x = x ^ ((1 : ℝ) / 2 - 5 * δ) * x ^ ((1 : ℝ) / 2 + 5 * δ) := by
      rw [← Real.rpow_add hxpos]; ring_nf; exact (Real.rpow_one x).symm
    have hpos := Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 2 - 5 * δ)
    nlinarith only [h1, hsplit, hpos]
  have hH_arg_ge1 : 1 ≤ (4 * (D : ℝ) * (R : ℝ) / K) * T_trunc := by
    rw [div_mul_eq_mul_div, one_le_div hKpos]
    calc K ≤ 32 * x ^ ((1 : ℝ) / 2 + 5 * δ) := hK_hi
      _ ≤ x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 + 5 * δ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hx1000_big]) (by positivity)
      _ = x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 1000 + 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 200 - 2 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (4 * (x ^ ((1 : ℝ) / 2 - 2 * δ) / 4)) * T_trunc := by
          dsimp only [T_trunc]
          calc x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 200 - 2 * δ)
              = x ^ ((1 : ℝ) / 2 - 2 * δ) * x ^ ((1 : ℝ) / 200) := by rw [← Real.rpow_add hxpos]; congr 1; ring
            _ = (4 * (x ^ ((1 : ℝ) / 2 - 2 * δ) / 4)) * x ^ ((1 : ℝ) / 200) := by ring
      _ ≤ 4 * ((D : ℝ) * (R : ℝ)) * T_trunc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDRlo (by norm_num)) hTpos.le
      _ = 4 * (D : ℝ) * (R : ℝ) * T_trunc := by ring
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    intro hz; have hle := Nat.le_ceil ((4 * (D : ℝ) * (R : ℝ) / K) * T_trunc)
    dsimp only [H] at hz; rw [hz] at hle; norm_num at hle; linarith only [hle, hH_arg_ge1])
  have hH_le : (H : ℝ) ≤ 8 * ((D : ℝ) * (R : ℝ) / K) * T_trunc := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 * (D : ℝ) * (R : ℝ) / K) * T_trunc)
    have h8 : 8 * ((D : ℝ) * (R : ℝ) / K) * T_trunc = 2 * ((4 * (D : ℝ) * (R : ℝ) / K) * T_trunc) := by ring
    dsimp only [H]; linarith only [hlt, hH_arg_ge1, h8]
  have hH_le_D : H ≤ D := by
    have hreal : (H : ℝ) ≤ (D : ℝ) := by
      calc (H : ℝ) ≤ 8 * ((D : ℝ) * (R : ℝ) / K) * T_trunc := hH_le
        _ ≤ 8 * (x ^ ((1 : ℝ) / 2 + δ) / x ^ ((47 : ℝ) / 100)) * x ^ ((1 : ℝ) / 200) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hDRhi (by positivity) hKlo) (by norm_num)) hTpos.le
        _ = 8 * x ^ ((35 : ℝ) / 1000 + δ) := by
            rw [← Real.rpow_sub hxpos, mul_assoc 8, ← Real.rpow_add hxpos]; congr 2; ring
        _ = (16 * x ^ ((35 : ℝ) / 1000 + δ)) / 2 := by ring
        _ ≤ (x ^ ((1 : ℝ) / 1000) * x ^ ((35 : ℝ) / 1000 + δ)) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx1000_big]) (by positivity)) (by norm_num)
        _ = x ^ ((36 : ℝ) / 1000 + δ) / 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
        _ ≤ (D : ℝ) := hDlo
    exact_mod_cast hreal
  have hPDR : P ≤ 2 * (D : ℝ) * (R : ℝ) * T_trunc := by
    calc P ≤ 2 * x ^ ((1 : ℝ) / 2 + 5 * δ) := hPhi
      _ = (4 * x ^ ((1 : ℝ) / 2 + 5 * δ)) / 2 := by ring
      _ ≤ (x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 + 5 * δ)) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx1000_big]) (by positivity)) (by norm_num)
      _ = x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 1000 + 5 * δ) / 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 200 - 2 * δ) / 2 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
      _ = 2 * (x ^ ((1 : ℝ) / 2 - 2 * δ) / 4) * T_trunc := by
          dsimp only [T_trunc]
          calc x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 200 - 2 * δ) / 2
              = (x ^ ((1 : ℝ) / 2 - 2 * δ) * x ^ ((1 : ℝ) / 200)) / 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
            _ = 2 * (x ^ ((1 : ℝ) / 2 - 2 * δ) / 4) * x ^ ((1 : ℝ) / 200) := by ring
      _ ≤ 2 * ((D : ℝ) * (R : ℝ)) * T_trunc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDRlo (by norm_num)) hTpos.le
      _ = 2 * (D : ℝ) * (R : ℝ) * T_trunc := by ring
  have hτ : ∀ n : ℕ, 1 ≤ n → n ≤ max (8 * D * R ^ 2) H → (n.divisors.card : ℝ) ≤ D_bd := by
    intro n hn1 hnle
    refine (hDbd_rpow n hn1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) ?_ (by norm_num)) hC_bd.le)
    have hD_x : (D : ℝ) ≤ x := hD_rpow_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
    have hR2_x : 8 * (R : ℝ) ^ 2 ≤ x := by
      calc 8 * (R : ℝ) ^ 2 ≤ 8 * (2 * x ^ ((1 : ℝ) / 10 - 4 * δ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRpos.le hR_le 2) (by norm_num)
        _ = 32 * x ^ ((1 : ℝ) / 5 - 8 * δ) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 5 - 8 * δ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hx1000_big]) (by positivity)
        _ = x ^ ((201 : ℝ) / 1000 - 8 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have h8DR2 : ((8 * D * R ^ 2 : ℕ) : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hcast : ((8 * D * R ^ 2 : ℕ) : ℝ) = (D : ℝ) * (8 * (R : ℝ) ^ 2) := by push_cast; ring
      rw [hcast, pow_two x]; exact mul_le_mul hD_x hR2_x (by positivity) hxpos.le
    have hH_x2 : (H : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : (H : ℝ) ≤ (D : ℝ) := by exact_mod_cast hH_le_D
      have h2 : x ≤ x ^ 2 := by nlinarith only [hx1]
      exact h1.trans (hD_x.trans h2)
    have hcast_n : (n : ℝ) ≤ max ((8 * D * R ^ 2 : ℕ) : ℝ) (H : ℝ) := by
      have : (n : ℝ) ≤ ((max (8 * D * R ^ 2) H : ℕ) : ℝ) := by exact_mod_cast hnle
      simpa [Nat.cast_max] using this
    exact hcast_n.trans (max_le h8DR2 hH_x2)
  -- Apply `part1_type1_smooth_bound`!
  have hmain := hT1_thm D R L K_cap H K P T_trunc D_bd D_set P_set R_set a c
    hD hR hL hH_ge1 hK1 hP1 hT1 hDbd1 hKcap hPset hDsub hRsub hac hτ hH_le_D (Nat.le_ceil _) hPDR
  -- Rewrite target `V := x / (x^{1/100} * (Real.log x)^{A + 15}) = x^{99/100} / (Real.log x)^{A + 15}`
  set V : ℝ := x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15))
  have hV_eq : V = x ^ ((99 : ℝ) / 100) / (Real.log x) ^ (A + 15) := by
    dsimp only [V]
    rw [div_mul_eq_div_div]
    congr 1
    calc x / x ^ ((1 : ℝ) / 100) = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 100) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - (1 : ℝ) / 100) := (Real.rpow_sub hxpos _ _).symm
      _ = x ^ ((99 : ℝ) / 100) := by norm_num
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  have hCT1_ge1 : (1 : ℝ) ≤ (C_T1 + 1) ^ 2 := one_le_pow₀ (by linarith only [hC_T1])
  have hCbd_ge1 : (1 : ℝ) ≤ (C_bd + 1) ^ 4 := one_le_pow₀ (by linarith only [hC_bd])
  have hCT1_le : C_T1 ≤ (C_T1 + 1) ^ 2 := by nlinarith only [hC_T1]
  have hCbd2_le : C_bd ^ 2 ≤ (C_bd + 1) ^ 4 :=
    (pow_le_pow_left₀ hC_bd.le (by linarith) 2).trans (pow_le_pow_right₀ (by linarith only [hC_bd]) (by norm_num))
  have hCbd4_le : C_bd ^ 4 ≤ (C_bd + 1) ^ 4 := pow_le_pow_left₀ hC_bd.le (by linarith) 4
  -- Bound Term 1: `C_T1 * (P * D_bd^2) ≤ V / 3`
  have hT1_bd : C_T1 * (P * D_bd ^ 2) ≤ V / 3 := by
    rw [hV_eq, div_div, le_div_iff₀ (by positivity)]
    have hDbd2 : D_bd ^ 2 = C_bd ^ 2 * x ^ ((2 : ℝ) / 500) := by
      rw [hDbd_eq, mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; congr 2; push_cast; norm_num
    rw [hDbd2]
    have hrew : C_T1 * (P * (C_bd ^ 2 * x ^ ((2 : ℝ) / 500))) * ((Real.log x) ^ (A + 15) * 3) =
        (3 * C_T1 * C_bd ^ 2 * (Real.log x) ^ (A + 15)) * (P * x ^ ((2 : ℝ) / 500)) := by ring
    rw [hrew]
    have h1 : 6 * C_T1 * C_bd ^ 2 * (Real.log x) ^ (A + 15) ≤ x ^ ((1 : ℝ) / 1000) :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hCT1_le, hCbd2_le, hC_T1, hC_bd]) (by positivity)).trans
        (hcrush 6 (by norm_num) (by norm_num) (A + 15) (by linarith))
    calc _ ≤ (3 * C_T1 * C_bd ^ 2 * (Real.log x) ^ (A + 15)) * ((2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) * x ^ ((2 : ℝ) / 500)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPhi (by positivity)) (by positivity)
      _ = (6 * C_T1 * C_bd ^ 2 * (Real.log x) ^ (A + 15)) * x ^ ((1 : ℝ) / 2 + (2 : ℝ) / 500 + 5 * δ) := by
          rw [mul_assoc 2, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 + (2 : ℝ) / 500 + 5 * δ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ^ ((505 : ℝ) / 1000 + 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ ((99 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- Bound Term 2: `C_T1 * (P * D * R * T_trunc⁻¹ ^ 199) ≤ V / 3`
  have hT2_bd : C_T1 * (P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199) ≤ V / 3 := by
    rw [hV_eq, div_div, le_div_iff₀ (by positivity)]
    have hT199 : T_trunc⁻¹ ^ 199 = x ^ (-(199 : ℝ) / 200) := by
      dsimp only [T_trunc]; rw [← Real.rpow_neg hxpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; norm_num
    rw [hT199]
    have h1 : 6 * C_T1 * (Real.log x) ^ (A + 15) ≤ x ^ ((1 : ℝ) / 1000) :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hCT1_le, hCbd_ge1, hC_T1]) (by positivity)).trans
        (hcrush 6 (by norm_num) (by norm_num) (A + 15) (by linarith))
    have hPDR_bd : P * ((D : ℝ) * (R : ℝ)) ≤ 2 * x ^ ((1 : ℝ) + 6 * δ) := by
      calc P * ((D : ℝ) * (R : ℝ)) ≤ (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) * x ^ ((1 : ℝ) / 2 + δ) :=
            mul_le_mul hPhi hDRhi (by positivity) (by positivity)
        _ = 2 * x ^ ((1 : ℝ) + 6 * δ) := by rw [mul_assoc 2, ← Real.rpow_add hxpos]; exact congrArg (2 * ·) (congrArg (x ^ ·) (by ring))
    calc C_T1 * (P * (D : ℝ) * (R : ℝ) * x ^ (-(199 : ℝ) / 200)) * ((Real.log x) ^ (A + 15) * 3)
        = (3 * C_T1 * (Real.log x) ^ (A + 15)) * (P * ((D : ℝ) * (R : ℝ))) * x ^ (-(199 : ℝ) / 200) := by ring
      _ ≤ (3 * C_T1 * (Real.log x) ^ (A + 15)) * (2 * x ^ ((1 : ℝ) + 6 * δ)) * x ^ (-(199 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPDR_bd (by positivity)) (by positivity)
      _ = (6 * C_T1 * (Real.log x) ^ (A + 15)) * (x ^ ((1 : ℝ) + 6 * δ) * x ^ (-(199 : ℝ) / 200)) := by ring
      _ ≤ x ^ ((1 : ℝ) / 1000) * (x ^ ((1 : ℝ) + 6 * δ) * x ^ (-(199 : ℝ) / 200)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ^ ((6 : ℝ) / 1000 + 6 * δ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; exact congrArg (x ^ ·) (by ring)
      _ ≤ x ^ ((99 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- Bound Term 3 (the square root): show `C_T1^2 * (Sub1 + Sub2 + Sub3) ≤ (V / 3)^2`!
  set Sub1 : ℝ := (D : ℝ) * P * (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4)
  set Sub2 : ℝ := (D : ℝ) * P * ((D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
    (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2)))
  set Sub3 : ℝ := (D : ℝ) * P * ((D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
    ((D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199))
  have hSub_sum : C_T1 ^ 2 * (Sub1 + Sub2 + Sub3) ≤ (V / 3) ^ 2 := by
    have hVsq : (V / 3) ^ 2 = x ^ ((198 : ℝ) / 100) / (((Real.log x) ^ (A + 15)) ^ 2 * 9) := by
      rw [hV_eq, div_div, div_pow, mul_pow, ← Real.rpow_natCast (x ^ ((99 : ℝ) / 100)), ← Real.rpow_mul hxpos.le]
      exact congrArg₂ (· / ·) (congrArg (x ^ ·) (by push_cast; norm_num)) (by norm_num)
    have hlog2A : ((Real.log x) ^ (A + 15)) ^ 2 = (Real.log x) ^ (2 * A + 30) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    have hCT1_sq : C_T1 ^ 2 ≤ (C_T1 + 1) ^ 2 := pow_le_pow_left₀ hC_T1.le (by linarith) 2
    -- Sub1 ≤ (V / 3)^2 / 3
    have hS1 : C_T1 ^ 2 * Sub1 ≤ (V / 3) ^ 2 / 3 := by
      rw [hVsq, div_div, le_div_iff₀ (by positivity)]
      have hSub1_le : Sub1 ≤ 8 * (P * K) * P * (D : ℝ) * T_trunc * D_bd ^ 4 := by
        dsimp only [Sub1]
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH_le (by positivity : 0 ≤ P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2))
          (by positivity : 0 ≤ D_bd ^ 4)) (by positivity : 0 ≤ (D : ℝ) * P)
        refine hstep.trans_eq ?_
        field_simp [hDpos.ne', hRpos.ne', hKpos.ne']
      have hDbd4 : D_bd ^ 4 = C_bd ^ 4 * x ^ ((4 : ℝ) / 500) := by
        rw [hDbd_eq, mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; congr 2; push_cast; norm_num
      have hpoly1 : 27 * 256 * C_T1 ^ 2 * C_bd ^ 4 * (Real.log x) ^ (2 * A + 30) ≤ x ^ ((1 : ℝ) / 1000) := by
        have hcoeff : 27 * 256 * C_T1 ^ 2 * C_bd ^ 4 ≤ (27 * 256) * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4 := by
          calc 27 * 256 * C_T1 ^ 2 * C_bd ^ 4 = (27 * 256) * (C_T1 ^ 2 * C_bd ^ 4) := by ring
            _ ≤ (27 * 256) * ((C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hCT1_sq hCbd4_le (by positivity) (by positivity)) (by norm_num)
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans
          (hcrush (27 * 256) (by norm_num) (by norm_num) (2 * A + 30) (by linarith))
      calc C_T1 ^ 2 * Sub1 * (((Real.log x) ^ (A + 15)) ^ 2 * 9 * 3)
          ≤ C_T1 ^ 2 * (8 * (P * K) * P * (D : ℝ) * T_trunc * (C_bd ^ 4 * x ^ ((4 : ℝ) / 500))) *
              ((Real.log x) ^ (2 * A + 30) * 27) := by
              rw [hlog2A, ← hDbd4]
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSub1_le (sq_nonneg C_T1)) (by positivity : 0 ≤ (Real.log x) ^ (2 * A + 30) * 27)
              linarith only [h1]
        _ ≤ C_T1 ^ 2 * (8 * (16 * x) * (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) * x ^ ((3 : ℝ) / 7 + (1 : ℝ) / 1000) *
              x ^ ((1 : ℝ) / 200) * (C_bd ^ 4 * x ^ ((4 : ℝ) / 500))) * ((Real.log x) ^ (2 * A + 30) * 27) := by
              dsimp only [T_trunc]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPK (by norm_num)) hPhi hPpos.le (by positivity))
                  hD_rpow_hi hDpos.le (by positivity)) (by positivity)) (by positivity)) (sq_nonneg C_T1)) (by positivity)
        _ = (27 * 256 * C_T1 ^ 2 * C_bd ^ 4 * (Real.log x) ^ (2 * A + 30)) *
              (x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((3 : ℝ) / 7 + (1 : ℝ) / 1000) *
                x ^ ((1 : ℝ) / 200) * x ^ ((4 : ℝ) / 500)) := by rw [Real.rpow_one]; ring
        _ ≤ x ^ ((1 : ℝ) / 1000) * (x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((3 : ℝ) / 7 + (1 : ℝ) / 1000) *
              x ^ ((1 : ℝ) / 200) * x ^ ((4 : ℝ) / 500)) := mul_le_mul_of_nonneg_right hpoly1 (by positivity)
        _ = x ^ ((1 : ℝ) / 1000 + 1 + (1 : ℝ) / 2 + 5 * δ + (3 : ℝ) / 7 + (1 : ℝ) / 1000 + (1 : ℝ) / 200 + (4 : ℝ) / 500) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
              congr 1; ring
        _ ≤ x ^ ((198 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    -- Sub2 ≤ (V / 3)^2 / 3
    have hS2 : C_T1 ^ 2 * Sub2 ≤ (V / 3) ^ 2 / 3 := by
      rw [hVsq, div_div, le_div_iff₀ (by positivity)]
      have hsqDR2 : Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) = Real.sqrt (D : ℝ) * (R : ℝ) := by
        rw [Real.sqrt_mul hDpos.le, Real.sqrt_sq hRpos.le]
      have hSub2_le : Sub2 ≤ 64 * P * ((D : ℝ) * (R : ℝ)) ^ 2 * Real.sqrt (D : ℝ) * (R : ℝ) * T_trunc ^ 3 * D_bd ^ 2 := by
        dsimp only [Sub2]
        rw [hsqDR2]
        have hHsq := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHsq (by positivity : 0 ≤ (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2))
          (by positivity : 0 ≤ D_bd ^ 2 * T_trunc * (Real.sqrt (D : ℝ) * (R : ℝ)))) (by positivity : 0 ≤ (D : ℝ) * P)
        refine hstep.trans_eq ?_
        field_simp [hDpos.ne', hRpos.ne', hKpos.ne']; ring
      have hsqD_hi : Real.sqrt (D : ℝ) ≤ x ^ ((3 : ℝ) / 14 + (1 : ℝ) / 2000) := by
        rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
        exact hD_rpow_hi.trans_eq (by congr 1; push_cast; norm_num)
      have hDR2_hi : ((D : ℝ) * (R : ℝ)) ^ 2 ≤ x ^ ((1 : ℝ) + 2 * δ) := by
        refine (pow_le_pow_left₀ (by positivity) hDRhi 2).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      have hT3 : T_trunc ^ 3 = x ^ ((3 : ℝ) / 200) := by
        dsimp only [T_trunc]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; norm_num
      have hDbd2 : D_bd ^ 2 = C_bd ^ 2 * x ^ ((2 : ℝ) / 500) := by
        rw [hDbd_eq, mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; congr 2; push_cast; norm_num
      have hpoly2 : 27 * 256 * C_T1 ^ 2 * C_bd ^ 2 * (Real.log x) ^ (2 * A + 30) ≤ x ^ ((1 : ℝ) / 1000) := by
        have hcoeff : 27 * 256 * C_T1 ^ 2 * C_bd ^ 2 ≤ (27 * 256) * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4 := by
          calc 27 * 256 * C_T1 ^ 2 * C_bd ^ 2 = (27 * 256) * (C_T1 ^ 2 * C_bd ^ 2) := by ring
            _ ≤ (27 * 256) * ((C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hCT1_sq hCbd2_le (by positivity) (by positivity)) (by norm_num)
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans
          (hcrush (27 * 256) (by norm_num) (by norm_num) (2 * A + 30) (by linarith))
      calc C_T1 ^ 2 * Sub2 * (((Real.log x) ^ (A + 15)) ^ 2 * 9 * 3)
          ≤ C_T1 ^ 2 * (64 * P * ((D : ℝ) * (R : ℝ)) ^ 2 * Real.sqrt (D : ℝ) * (R : ℝ) * x ^ ((3 : ℝ) / 200) *
              (C_bd ^ 2 * x ^ ((2 : ℝ) / 500))) * ((Real.log x) ^ (2 * A + 30) * 27) := by
              rw [hlog2A, ← hT3, ← hDbd2]
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSub2_le (sq_nonneg C_T1)) (by positivity : 0 ≤ (Real.log x) ^ (2 * A + 30) * 27)
              linarith only [h1]
        _ ≤ C_T1 ^ 2 * (64 * (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) * x ^ ((1 : ℝ) + 2 * δ) * x ^ ((3 : ℝ) / 14 + (1 : ℝ) / 2000) *
              (2 * x ^ ((1 : ℝ) / 10 - 4 * δ)) * x ^ ((3 : ℝ) / 200) * (C_bd ^ 2 * x ^ ((2 : ℝ) / 500))) *
              ((Real.log x) ^ (2 * A + 30) * 27) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPhi (by norm_num)) hDR2_hi (by positivity) (by positivity))
                  hsqD_hi (Real.sqrt_nonneg _) (by positivity)) hR_le hRpos.le (by positivity))
                (by positivity)) (by positivity)) (sq_nonneg C_T1)) (by positivity)
        _ = (27 * 256 * C_T1 ^ 2 * C_bd ^ 2 * (Real.log x) ^ (2 * A + 30)) *
              (x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((1 : ℝ) + 2 * δ) * x ^ ((3 : ℝ) / 14 + (1 : ℝ) / 2000) *
                x ^ ((1 : ℝ) / 10 - 4 * δ) * x ^ ((3 : ℝ) / 200) * x ^ ((2 : ℝ) / 500)) := by ring
        _ ≤ x ^ ((1 : ℝ) / 1000) * (x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((1 : ℝ) + 2 * δ) * x ^ ((3 : ℝ) / 14 + (1 : ℝ) / 2000) *
              x ^ ((1 : ℝ) / 10 - 4 * δ) * x ^ ((3 : ℝ) / 200) * x ^ ((2 : ℝ) / 500)) := mul_le_mul_of_nonneg_right hpoly2 (by positivity)
        _ = x ^ ((1 : ℝ) / 1000 + (1 : ℝ) / 2 + 5 * δ + 1 + 2 * δ + (3 : ℝ) / 14 + (1 : ℝ) / 2000 +
              (1 : ℝ) / 10 - 4 * δ + (3 : ℝ) / 200 + (2 : ℝ) / 500) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
                ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ ((198 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    -- Sub3 ≤ (V / 3)^2 / 3
    have hS3 : C_T1 ^ 2 * Sub3 ≤ (V / 3) ^ 2 / 3 := by
      rw [hVsq, div_div, le_div_iff₀ (by positivity)]
      have hSub3_le : Sub3 ≤ 64 * P * ((D : ℝ) * (R : ℝ)) ^ 3 * (R : ℝ) * (T_trunc ^ 2 * T_trunc⁻¹ ^ 199) := by
        dsimp only [Sub3]
        have hHsq := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHsq (by positivity : 0 ≤ (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2))
          (by positivity : 0 ≤ (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) (by positivity : 0 ≤ (D : ℝ) * P)
        refine hstep.trans_eq ?_
        field_simp [hDpos.ne', hRpos.ne', hKpos.ne']; ring
      have hDR3_hi : ((D : ℝ) * (R : ℝ)) ^ 3 ≤ x ^ ((3 : ℝ) / 2 + 3 * δ) := by
        refine (pow_le_pow_left₀ (by positivity) hDRhi 3).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      have hTm197 : T_trunc ^ 2 * T_trunc⁻¹ ^ 199 = x ^ (-(197 : ℝ) / 200) := by
        dsimp only [T_trunc]
        rw [← Real.rpow_neg hxpos.le, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le,
          ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
        congr 1; push_cast; norm_num
      have hpoly3 : 27 * 256 * C_T1 ^ 2 * (Real.log x) ^ (2 * A + 30) ≤ x ^ ((1 : ℝ) / 1000) := by
        have hcoeff : 27 * 256 * C_T1 ^ 2 ≤ (27 * 256) * (C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4 := by
          calc 27 * 256 * C_T1 ^ 2 = (27 * 256) * (C_T1 ^ 2 * 1) := by ring
            _ ≤ (27 * 256) * ((C_T1 + 1) ^ 2 * (C_bd + 1) ^ 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hCT1_sq hCbd_ge1 zero_le_one (by positivity)) (by norm_num)
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans
          (hcrush (27 * 256) (by norm_num) (by norm_num) (2 * A + 30) (by linarith))
      calc C_T1 ^ 2 * Sub3 * (((Real.log x) ^ (A + 15)) ^ 2 * 9 * 3)
          ≤ C_T1 ^ 2 * (64 * P * ((D : ℝ) * (R : ℝ)) ^ 3 * (R : ℝ) * x ^ (-(197 : ℝ) / 200)) *
              ((Real.log x) ^ (2 * A + 30) * 27) := by
              rw [hlog2A, ← hTm197]
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSub3_le (sq_nonneg C_T1)) (by positivity : 0 ≤ (Real.log x) ^ (2 * A + 30) * 27)
              linarith only [h1]
        _ ≤ C_T1 ^ 2 * (64 * (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) * x ^ ((3 : ℝ) / 2 + 3 * δ) *
              (2 * x ^ ((1 : ℝ) / 10 - 4 * δ)) * x ^ (-(197 : ℝ) / 200)) * ((Real.log x) ^ (2 * A + 30) * 27) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPhi (by norm_num)) hDR3_hi (by positivity) (by positivity))
                  hR_le hRpos.le (by positivity)) (by positivity)) (sq_nonneg C_T1)) (by positivity)
        _ = (27 * 256 * C_T1 ^ 2 * (Real.log x) ^ (2 * A + 30)) *
              (x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((3 : ℝ) / 2 + 3 * δ) * x ^ ((1 : ℝ) / 10 - 4 * δ) * x ^ (-(197 : ℝ) / 200)) := by ring
        _ ≤ x ^ ((1 : ℝ) / 1000) * (x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((3 : ℝ) / 2 + 3 * δ) *
              x ^ ((1 : ℝ) / 10 - 4 * δ) * x ^ (-(197 : ℝ) / 200)) := mul_le_mul_of_nonneg_right hpoly3 (by positivity)
        _ = x ^ ((1 : ℝ) / 1000 + (1 : ℝ) / 2 + 5 * δ + (3 : ℝ) / 2 + 3 * δ + (1 : ℝ) / 10 - 4 * δ - (197 : ℝ) / 200) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
              exact congrArg (x ^ ·) (by ring)
        _ ≤ x ^ ((198 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith only [hS1, hS2, hS3]
  have hT3_bd : C_T1 * Real.sqrt ((D : ℝ) * P *
      (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
        (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
          (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
            (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199))) ≤ V / 3 := by
    have hrew : (D : ℝ) * P *
        (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
          (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
            (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
              (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) = Sub1 + Sub2 + Sub3 := by
      dsimp only [Sub1, Sub2, Sub3]; ring
    rw [hrew]
    have hsq_eq : (C_T1 * Real.sqrt (Sub1 + Sub2 + Sub3)) ^ 2 = C_T1 ^ 2 * (Sub1 + Sub2 + Sub3) := by
      rw [mul_pow, Real.sq_sqrt (by dsimp only [Sub1, Sub2, Sub3]; positivity)]
    nlinarith only [hSub_sum, hsq_eq, hV_pos, (by positivity : 0 ≤ C_T1 * Real.sqrt (Sub1 + Sub2 + Sub3))]
  refine hmain.trans ?_
  linarith only [hT1_bd, hT2_bd, hT3_bd]

end
end MaynardPascadi.Part1MinorantChar
