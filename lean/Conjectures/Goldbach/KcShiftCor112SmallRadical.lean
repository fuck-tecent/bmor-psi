import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2

/-!
# Corollary 1.12 (small radical) of Karalis--Cleveland (v4)

Derives the unconditional lower bound for primes `p ≤ x` with `p - N = a * q`
(`a` squarefree product of 7 primes `< (log x)^C`, `q` prime, `q ∤ a`)
for all even `0 < |N| ≤ x^(2/5)` with `rad(|N|) ≤ (log x)^A`
directly from `Conjectures.Goldbach.KcShiftThm111LargeShiftV2`.
-/

namespace KcShiftCor112SmallRadicalProof

open Finset Filter Topology
open scoped BigOperators Classical

private lemma rpow_log_div_rpow_tendsto (E α : ℝ) (hα : 0 < α) :
    Tendsto (fun x : ℝ => (Real.log x) ^ E / x ^ α) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop E hα).tendsto_div_nhds_zero

private lemma sum_two_seven_pow_fin7 (B : ℝ) :
    ∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B = ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3 := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  ring

private lemma mult7_props {B x : ℝ} (hB : 2 ≤ B) (hx : Real.exp 10 ≤ x) {a : ℕ}
    (ha : ∃ f : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (f i)) ∧
      (∀ i : Fin 7, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧
      a = ∏ i : Fin 7, f i) :
    Squarefree a ∧ a.primeFactors.card = 7 ∧ 1 ≤ a ∧
    (∀ r ∈ a.primeFactors, (r : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (6 : ℕ) * B)) ∧
    (a : ℝ) ≤ (Real.log x) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := by
  obtain ⟨f, hpr, hbd, rfl⟩ := ha
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx
  have hL10 : (10 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL1 : (1 : ℝ) < Real.log x := by linarith
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hmono : StrictMono f := by
    intro i j hij
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have h7pow : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ (7 : ℝ) ^ (j : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hij_nat
    have hexp : 2 * (7 : ℝ) ^ (i : ℕ) * B < (7 : ℝ) ^ (j : ℕ) * B := by
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (i : ℕ) := by positivity
      rw [pow_succ] at h7pow
      nlinarith
    have hltR : (f i : ℝ) < (f j : ℝ) :=
      lt_of_le_of_lt (hbd i).2 (lt_trans (Real.rpow_lt_rpow_of_exponent_lt hL1 hexp) (hbd j).1)
    exact_mod_cast hltR
  have hinj : Function.Injective f := hmono.injective
  have hsf : Squarefree (∏ i : Fin 7, f i) :=
    KcT111.fm_squarefree_prod_primes Finset.univ f (fun i _ => hpr i) (fun i _ j _ h => hinj h)
  have hpf : (∏ i : Fin 7, f i).primeFactors = Finset.univ.image f :=
    KcT111.ct_primeFactors_prod_fin f hinj hpr
  have hcard : (∏ i : Fin 7, f i).primeFactors.card = 7 := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hpos : 1 ≤ ∏ i : Fin 7, f i :=
    Finset.one_le_prod' fun i _ => (hpr i).one_lt.le
  have hr_bd : ∀ r ∈ (∏ i : Fin 7, f i).primeFactors,
      (r : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (6 : ℕ) * B) := by
    intro r hr
    rw [hpf, Finset.mem_image] at hr
    obtain ⟨i, -, rfl⟩ := hr
    have hi6 : (i : ℕ) ≤ 6 := by omega
    have h7le : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hi6
    exact (hbd i).2.trans (Real.rpow_le_rpow_of_exponent_le hL1.le (by nlinarith))
  have ha_bd : ((∏ i : Fin 7, f i : ℕ) : ℝ) ≤ (Real.log x) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := by
    rw [Nat.cast_prod]
    calc ∏ i : Fin 7, (f i : ℝ)
        ≤ ∏ i : Fin 7, (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hbd i).2)
      _ = (Real.log x) ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          (Real.rpow_sum_of_pos hL0 _ _).symm
      _ = (Real.log x) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := by rw [sum_two_seven_pow_fin7 B]
  exact ⟨hsf, hcard, hpos, hr_bd, ha_bd⟩

private lemma S_ge_one (N : ℤ) :
    (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have h := KcT111.Sa_ge_one N 1
  simpa [KcShiftP71.Sa, KcShiftP71.Ser] using h

end KcShiftCor112SmallRadicalProof

open Finset Filter Topology KcShiftCor112SmallRadicalProof
open scoped BigOperators Classical

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.KcShiftCor112SmallRadical : (∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ (2 / 5 : ℝ) → (∏ p ∈ N.natAbs.primeFactors, (p : ℝ)) ≤ (Real.log x) ^ A →
    ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ a q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ) ∧ Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧ ∀ r ∈ a.primeFactors, (r : ℝ) < (Real.log x) ^ C) (Classical.decPred _) (Finset.range (Nat.floor x + 1))).card : ℝ) ≥ x / (20 * (Real.log x) ^ 2)) := by
  have hThm := Conjectures.Goldbach.KcShiftThm111LargeShiftV2
  dsimp only at hThm
  obtain ⟨B₅, hB₅, ζ, hζ1, hζ2, A₀, hA₀, hMain⟩ :=
    hThm 0 (1 / 8) (2 / 5) le_rfl (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num)
  obtain ⟨C₁, hC₁, x₁, hx₁, ⟨hEst, hMass⟩, hBad⟩ := hMain B₅ le_rfl
  obtain ⟨x₂, hx₂, hMass₂⟩ := hMass (1 / 10 : ℝ) (by norm_num)
  set C_bd : ℝ := 2 * (7 : ℝ) ^ (6 : ℕ) * B₅
  set E_exp : ℝ := ((7 : ℝ) ^ (7 : ℕ) - 1) * B₅ / 3
  refine ⟨C_bd + 1, by dsimp [C_bd]; linarith, fun A hA => ?_⟩
  obtain ⟨x₃, hx₃, hBad₃⟩ := hBad A hA
  have hev : ∀ᶠ x : ℝ in atTop,
      x₂ ≤ x ∧ x₃ ≤ x ∧ Real.exp 100 ≤ x ∧
      x ^ (4 / 5 : ℝ) ≤ x / 100 ∧
      x ^ (2 / 5 : ℝ) ≤ x ^ (4 / 5 : ℝ) / 2 ∧
      C₁ * (Real.log x) ^ (-(1 / 8 : ℝ)) ≤ 1 / 1000 ∧
      (Real.log x) ^ (E_exp + C_bd) / x ^ (4 / 5 : ℝ) < 1 / 4 := by
    have ht1 : Tendsto (fun x : ℝ => x ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht2 : Tendsto (fun x : ℝ => x ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht3 : Tendsto (fun x : ℝ => C₁ * (Real.log x) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp Real.tendsto_log_atTop).const_mul C₁
    have ht4 := rpow_log_div_rpow_tendsto (E_exp + C_bd) (4 / 5 : ℝ) (by norm_num)
    filter_upwards [
      eventually_ge_atTop (max (max x₂ x₃) (Real.exp 100)),
      ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
      ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    ] with x hx h1 h2 h3 h4
    have hx_e100 : Real.exp 100 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx_e100
    have h45 : x ^ (4 / 5 : ℝ) ≤ x / 100 := by
      have heq : x ^ (4 / 5 : ℝ) = x * x ^ (-(1 / 5 : ℝ)) := by
        conv_lhs => rw [show (4 / 5 : ℝ) = 1 + -(1 / 5 : ℝ) by norm_num, Real.rpow_add hx0, Real.rpow_one]
      rw [heq]; nlinarith
    have h25 : x ^ (2 / 5 : ℝ) ≤ x ^ (4 / 5 : ℝ) / 2 := by
      have heq : x ^ (2 / 5 : ℝ) = x ^ (4 / 5 : ℝ) * x ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hx0]; norm_num
      have hp : 0 < x ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hx0 _
      rw [heq]; nlinarith
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hx),
      (le_max_right _ _).trans ((le_max_left _ _).trans hx),
      hx_e100, h45, h25, h3.le, h4⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨max x₀ 3, le_max_right _ _, fun x hx N hN hNe hNle hrad => ?_⟩
  obtain ⟨hx₂', hx₃', hx_e100, hx45, hx25, hC1L, hlog_div⟩ := hx₀ x ((le_max_left _ _).trans hx)
  have hx₁' : x₁ ≤ x := hx₂.trans hx₂'
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx_e100
  have hx_e10 : Real.exp 10 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx_e100
  have hL100 : (100 : ℝ) ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx_e100
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  have hNx : (N.natAbs : ℝ) ≤ x := by
    have hp : 0 ≤ x ^ (4 / 5 : ℝ) := Real.rpow_nonneg hx0.le _
    linarith
  have hnotbad := (hBad₃ x hx₃').2.1 N.natAbs hN1 hNx hrad
  set u : ℝ := x ^ (4 / 5 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hx0.le _
  have hux : u ≤ x := by linarith
  have hRw_est := (hEst x hx₁' N hN hNe hNle hnotbad).2.1 u x hu0 hux le_rfl
  have hMass_est := hMass₂ x hx₂' N hN hNe hNle hnotbad
  set mult7 := fun (a : ℕ) => ∃ f : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (f i)) ∧
    (∀ i : Fin 7, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B₅) < (f i : ℝ) ∧
      (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B₅)) ∧
    a = ∏ i : Fin 7, f i
  set mset7 := @Finset.filter ℕ mult7 (Classical.decPred mult7)
    (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B₅ / 3)) + 1))
  set msetN7 := mset7.filter (fun a => Nat.Coprime a N.natAbs)
  set SN : ℝ := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  set SaN := fun (a : ℕ) => SN * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  set RwN := fun (a : ℕ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
    ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  have hSN1 : (1 : ℝ) ≤ SN := S_ge_one N
  -- Lower bound on `∑ a ∈ msetN7, RwN a`
  have hRw_lower : (6 / 100 : ℝ) * x ≤ ∑ a ∈ msetN7, RwN a := by
    have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog2_7 : (75 / 1000 : ℝ) ≤ (Real.log 2) ^ (7 : ℕ) := by
      calc (75 / 1000 : ℝ) ≤ (693 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ (Real.log 2) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog2.le 7
    have hmass_ge : (9 / 10 : ℝ) * ((Real.log 2) ^ (7 : ℕ) * SN) ≤ ∑ a ∈ msetN7, SaN a / (a : ℝ) := by
      have hl := (abs_le.mp hMass_est).1
      linarith
    have hmass_num : (675 / 10000 : ℝ) ≤ ∑ a ∈ msetN7, SaN a / (a : ℝ) := by
      have h1 : (75 / 1000 : ℝ) ≤ (Real.log 2) ^ (7 : ℕ) * SN := by nlinarith
      linarith
    have hxu : (99 / 100 : ℝ) * x ≤ x - u := by linarith
    have herr := (abs_le.mp hRw_est).1
    have hLerr : C₁ * x * (Real.log x) ^ (-(0 : ℝ) - 1 / 8) ≤ (1 / 1000 : ℝ) * x := by
      rw [show -(0 : ℝ) - 1 / 8 = -(1 / 8 : ℝ) by norm_num]
      nlinarith
    have hmain_lb : (99 / 100 : ℝ) * x * (675 / 10000 : ℝ) ≤ (x - u) * ∑ a ∈ msetN7, SaN a / (a : ℝ) :=
      mul_le_mul hxu hmass_num (by norm_num) (by linarith)
    linarith
  -- Upper bound on `∑ a ∈ msetN7, RwN a` via unique `(a, q)` per prime `p ∈ G`
  set G := @Finset.filter ℕ
    (fun p : ℕ => Nat.Prime p ∧ ∃ a q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ) ∧
      Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧
      ∀ r ∈ a.primeFactors, (r : ℝ) < (Real.log x) ^ (C_bd + 1))
    (Classical.decPred _) (Finset.range (Nat.floor x + 1))
  have hq_big : ∀ a ∈ msetN7, ∀ p q : ℕ, u ≤ (p : ℝ) → (p : ℤ) - N = (a : ℤ) * (q : ℤ) →
      (Real.log x) ^ C_bd < (q : ℝ) := by
    intro a ha p q hup heq
    have ha_props := mult7_props hB₅ hx_e10 (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_props.2.2.1
    have hpn_ge : u / 2 ≤ (a : ℝ) * (q : ℝ) := by
      have h1 : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast heq
      have hN_abs : (N : ℝ) ≤ (N.natAbs : ℝ) := by
        simpa using (Int.cast_le (R := ℝ)).mpr (show N ≤ (N.natAbs : ℤ) by omega)
      linarith only [h1, hN_abs, hup, hNle, hx25]
    have hprod_lt : (Real.log x) ^ E_exp * (Real.log x) ^ C_bd < u / 4 := by
      rw [← Real.rpow_add hL0]
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hlog_div |> fun h => by linarith
    have ha_le : (a : ℝ) ≤ (Real.log x) ^ E_exp := ha_props.2.2.2.2
    have hCbd_pos : 0 < (Real.log x) ^ C_bd := Real.rpow_pos_of_pos hL0 _
    nlinarith
  have hlog_upper : Real.log (x + (N.natAbs : ℝ)) ≤ (101 / 100 : ℝ) * Real.log x := by
    have hle2x : x + (N.natAbs : ℝ) ≤ 2 * x := by linarith
    have h1 : Real.log (x + (N.natAbs : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) hle2x
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hRw_upper : ∑ a ∈ msetN7, RwN a ≤ (G.card : ℝ) * ((101 / 100 : ℝ) * (Real.log x) ^ 2) := by
    set R := Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1)
    have hswap : ∑ a ∈ msetN7, RwN a = ∑ p ∈ R, ∑ a ∈ msetN7, ∑ q ∈ R,
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
      dsimp only [RwN]; rw [Finset.sum_comm]
    rw [hswap]
    have hG_sub : G ⊆ R := by
      intro p hp
      simp only [G, Finset.mem_filter] at hp
      have hp' := Finset.mem_range.mp hp.1
      have hfl : Nat.floor x ≤ Nat.floor (x + (N.natAbs : ℝ)) :=
        Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs])
      exact Finset.mem_range.mpr (by omega)
    have hper_p : ∀ p ∈ R,
        ∑ a ∈ msetN7, ∑ q ∈ R,
          (if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
           then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        if p ∈ G then (101 / 100 : ℝ) * (Real.log x) ^ 2 else 0 := by
      intro p _
      by_cases hex : ∃ a ∈ msetN7, ∃ q ∈ R,
          Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)
      · obtain ⟨a₀, ha₀, q₀, hq₀, hp_pr, hq₀_pr, hup, hpx, heq₀⟩ := hex
        have ha₀_props := mult7_props hB₅ hx_e10 (Finset.mem_filter.mp (Finset.mem_filter.mp ha₀).1).2
        have hq₀_gt := hq_big a₀ ha₀ p q₀ hup heq₀
        have hq₀_ndvd : ¬ (q₀ ∣ a₀) := by
          intro hdvd
          have ha₀1 : 1 ≤ a₀ := ha₀_props.2.2.1
          have hmem : q₀ ∈ a₀.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq₀_pr, hdvd, by omega⟩
          linarith [ha₀_props.2.2.2.1 q₀ hmem]
        have hpG : p ∈ G := by
          simp only [G, Finset.mem_filter]
          refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpx)),
            hp_pr, a₀, q₀, hq₀_pr, heq₀, ha₀_props.1, ha₀_props.2.1, hq₀_ndvd, fun r hr => ?_⟩
          exact (ha₀_props.2.2.2.1 r hr).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hL1 (by linarith))
        rw [if_pos hpG]
        have huniq : ∀ a ∈ msetN7, ∀ q ∈ R,
            (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) →
            a = a₀ ∧ q = q₀ := by
          intro a ha q _ ⟨_, hq_pr, _, _, heq⟩
          have ha_props := mult7_props hB₅ hx_e10 (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hmulZ : (a : ℤ) * (q : ℤ) = (a₀ : ℤ) * (q₀ : ℤ) := heq.symm.trans heq₀
          have hmulN : a * q = a₀ * q₀ := by exact_mod_cast hmulZ
          have hq₀_dvd : q₀ ∣ a * q := ⟨a₀, by rw [hmulN, mul_comm]⟩
          have hq_eq : q = q₀ := by
            rcases hq₀_pr.dvd_mul.mp hq₀_dvd with hda | hdq
            · exfalso
              have ha1 : 1 ≤ a := ha_props.2.2.1
              have hmem : q₀ ∈ a.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq₀_pr, hda, by omega⟩
              linarith [ha_props.2.2.2.1 q₀ hmem]
            · exact ((Nat.prime_dvd_prime_iff_eq hq₀_pr hq_pr).mp hdq).symm
          subst hq_eq
          exact ⟨Nat.eq_of_mul_eq_mul_right hq_pr.pos hmulN, rfl⟩
        have hcollapse : ∑ a ∈ msetN7, ∑ q ∈ R,
            (if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
             then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
            Real.log (p : ℝ) * Real.log (q₀ : ℝ) := by
          rw [Finset.sum_eq_single a₀]
          · rw [Finset.sum_eq_single q₀]
            · exact if_pos ⟨hp_pr, hq₀_pr, hup, hpx, heq₀⟩
            · intro q hq hne
              exact if_neg fun h => hne (huniq a₀ ha₀ q hq h).2
            · intro h; exact absurd hq₀ h
          · intro a ha hne
            refine Finset.sum_eq_zero fun q hq => if_neg fun h => hne (huniq a ha q hq h).1
          · intro h; exact absurd ha₀ h
        rw [hcollapse]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
        have hq₀1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_lt.le
        have hq₀_le : (q₀ : ℝ) ≤ x + (N.natAbs : ℝ) := by
          have ha1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_props.2.2.1
          have h1 : (p : ℝ) - (N : ℝ) = (a₀ : ℝ) * (q₀ : ℝ) := by exact_mod_cast heq₀
          have hN_abs : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
            simpa using (Int.cast_le (R := ℝ)).mpr (show -N ≤ (N.natAbs : ℤ) by omega)
          nlinarith only [ha1, h1, hN_abs, hpx, hq₀1]
        have hlp : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hpx
        have hlq : Real.log (q₀ : ℝ) ≤ (101 / 100 : ℝ) * Real.log x :=
          (Real.log_le_log (by linarith) hq₀_le).trans hlog_upper
        have hlq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hq₀1
        calc Real.log (p : ℝ) * Real.log (q₀ : ℝ)
            ≤ Real.log x * ((101 / 100 : ℝ) * Real.log x) := mul_le_mul hlp hlq hlq_nn hL0.le
          _ = (101 / 100 : ℝ) * (Real.log x) ^ 2 := by ring
      · have hzero : ∑ a ∈ msetN7, ∑ q ∈ R,
            (if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
             then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun q hq =>
            if_neg fun h => hex ⟨a, ha, q, hq, h⟩
        rw [hzero]; split_ifs <;> positivity
    calc ∑ p ∈ R, ∑ a ∈ msetN7, ∑ q ∈ R, _
        ≤ ∑ p ∈ R, (if p ∈ G then (101 / 100 : ℝ) * (Real.log x) ^ 2 else 0) :=
          Finset.sum_le_sum hper_p
      _ = ∑ p ∈ G, ((101 / 100 : ℝ) * (Real.log x) ^ 2) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hG_sub]
      _ = (G.card : ℝ) * ((101 / 100 : ℝ) * (Real.log x) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  change (G.card : ℝ) ≥ x / (20 * (Real.log x) ^ 2)
  rw [ge_iff_le, div_le_iff₀ (by positivity)]
  nlinarith only [hRw_lower, hRw_upper, hx0, hL0]
