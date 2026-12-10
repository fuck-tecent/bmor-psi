import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Prop148
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Cor149Core

/-!
# Theorem 1.13 (shifts up to `x / 2000`, sharp `6 + 4 (D + γ) < k`)

Assembles all four uniform-in-`N` assertions of `Conjectures.Goldbach.KcShiftLargeShiftSmallRadical`
from the sharp size-`x` engine (`KcShift148.prop148_main` + `KcShiftCor149Proof.assembled_cor149`)
together with a uniform-in-`N` lower bound on `(msetN k B x N).card` for all `0 < |N| ≤ x`.
-/

namespace KcShiftThm113Proof

open scoped BigOperators
open Finset Filter

private noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |theta y - y| ≤
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - theta y ∧ ψ - theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |theta y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show theta y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (theta y) ψ y).trans (by linarith only [hgap, hψ])

private lemma eventually_theta_error :
    ∃ T : ℝ, 100 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have hlog : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ 2 ≤ (1 / 10 : ℝ) * y ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 10), eventually_ge_atTop (1 : ℝ)] with y hy h1
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log y)),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hy
  have ht : ∀ᶠ y : ℝ in atTop, (100 : ℝ) ≤ y ∧ |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop (100 : ℝ)] with y hpow h100
    have h73 : (73.2 : ℝ) ≤ y := by linarith
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy]
      have := Real.exp_one_lt_d9
      linarith
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith only [hL]
    have hLy : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith only [hL]
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h; exact h
    have h13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y) ^ 2
    have hb₁ : J / (8 * Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3 * J :=
      mul_le_mul hlog4 (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
    have hb₃ : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * J := by
      dsimp [J]
      calc 2 * y ^ (1 / 3 : ℝ) * Real.log y = 2 * (y ^ (1 / 3 : ℝ) * Real.log y) := by ring
        _ ≤ 2 * (Real.sqrt y * (Real.log y) ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    have hle : 6 * J ≤ y ^ (3 / 4 : ℝ) := by
      calc 6 * J ≤ 10 * J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ = Real.sqrt y * (10 * (Real.log y) ^ 2) := by dsimp [J]; ring
        _ ≤ Real.sqrt y * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = y ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    refine ⟨h100, (theta_input y h73).trans ?_⟩
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith only [hb₁, hb₂, hb₃, hle]
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht
  exact ⟨max 100 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

private lemma band_card_lower : ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ y →
    let Pf := (Finset.Icc 1 (Nat.ceil (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2)
    y ^ 2 ≤ 2 * Real.log (y ^ 2) * (Pf.card : ℝ) := by
  obtain ⟨T, hT100, hTheta⟩ := eventually_theta_error
  refine ⟨max T 100, le_max_right _ _, ?_⟩
  intro y hy Pf
  have hyT : T ≤ y := le_trans (le_max_left _ _) hy
  have hy100 : 100 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy2T : T ≤ y ^ 2 := by nlinarith only [hyT, hy100]
  have hth1 := hTheta y hyT
  have hth2 := hTheta (y ^ 2) hy2T
  have hsub : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by nlinarith only [hy100]))⟩, hp.2⟩
  have hPf_eq : Pf = (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [Pf, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpP, hlo, hhi⟩
      refine ⟨⟨⟨hp1, Nat.le_floor hhi⟩, hpP⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      exact not_le.mpr hlo ((Nat.le_floor_iff hy0.le).mp hle)
    · rintro ⟨⟨⟨hp1, hle2⟩, hpP⟩, hnot⟩
      have hhi : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff (by positivity)).mp hle2
      have hlo : y < (p : ℝ) := by
        by_contra h
        push Not at h
        exact hnot ⟨⟨hp1, Nat.le_floor h⟩, hpP⟩
      refine ⟨⟨hp1, ?_⟩, hpP, hlo, hhi⟩
      exact_mod_cast hhi.trans (Nat.le_ceil _)
  have hsum_eq : ∑ p ∈ Pf, Real.log (p : ℝ) = theta (y ^ 2) - theta y := by
    unfold theta
    rw [hPf_eq]
    linarith [Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub]
  have hsum_le : ∑ p ∈ Pf, Real.log (p : ℝ) ≤ (Pf.card : ℝ) * Real.log (y ^ 2) := by
    calc ∑ p ∈ Pf, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Pf, Real.log (y ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := (mem_filter.mp hp).2
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h.1.pos
          exact Real.log_le_log hp0 h.2.2
      _ = (Pf.card : ℝ) * Real.log (y ^ 2) := by simp
  have hy34_le : y ^ (3 / 4 : ℝ) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hy2_34_le : (y ^ 2) ^ (3 / 4 : ℝ) ≤ y ^ 2 / 4 := by
    have heq : (y ^ 2) ^ (3 / 4 : ℝ) = y ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
      congr 1; push_cast; norm_num
    rw [heq]
    have hsqrt : 4 ≤ y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : Real.sqrt (16 : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hmul : 4 * y ^ (3 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hy0.le _)
    have hadd : y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) = y ^ 2 := by
      rw [← Real.rpow_add hy0, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
    linarith only [hmul, hadd]
  have hdiff_ge : y ^ 2 / 2 ≤ theta (y ^ 2) - theta y := by
    have h1 := (abs_le.mp hth1).2
    have h2 := (abs_le.mp hth2).1
    nlinarith only [h1, h2, hy34_le, hy2_34_le, hy100]
  linarith only [hsum_eq, hsum_le, hdiff_ge]

private lemma Sa_ge_one (N : ℤ) (a : ℕ) :
    (1 : ℝ) ≤ (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
      (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hT := KcLem72Hunt.twin_convergence.2
  unfold KcLem72Hunt.twin at hT
  have hpf_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro n
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact le_rfl
  have hS1 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hm := mul_le_mul hT (hpf_ge1 N.natAbs) (by norm_num) (by linarith)
    linarith
  have ha1 := hpf_ge1 a
  nlinarith only [hS1, ha1]

private lemma sum_seven_pow_Icc (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ((7 : ℝ) ^ k - 1) / 6 := by
  have hbij : ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ∑ i ∈ Finset.range k, (7 : ℝ) ^ i := by
    refine Finset.sum_nbij (fun i => i - 1)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i hi j hj h => by dsimp only at h; have := Finset.mem_Icc.mp hi; have := Finset.mem_Icc.mp hj; omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by dsimp only; omega⟩)
      (fun _ _ => rfl)
  rw [hbij, geom_sum_eq (by norm_num : (7 : ℝ) ≠ 1)]
  ring

private lemma rpow_neg_mul_log_sq_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => (Real.log L) ^ 2 * L ^ (-α)) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hα).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.rpow_ofNat, Real.rpow_neg hL.le, div_eq_mul_inv]

private lemma msetN_eq_Aset {k : ℕ} (hk : 1 ≤ k) {B x : ℝ} (hB : 2 ≤ B) (hx : Real.exp 4 ≤ x)
    (N : ℤ) :
    let L := Real.log x
    let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
    let mult := fun (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
    let mset := @Finset.filter ℕ mult (Classical.decPred mult)
      (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ k - 1) * B / 3)) + 1))
    let msetN := mset.filter (fun a => Nat.Coprime a N.natAbs)
    let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
    let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA
    msetN = Aset := by
  classical
  intro L lam mult mset msetN P inA Aset
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hL4 : 4 ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hexp_lam : ∀ i : Fin k, Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
    intro i; dsimp [lam]
    rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hexp_2lam : ∀ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i; dsimp [lam]
    rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hexp_2lamk : Real.exp (2 * lam k) = L ^ (2 * (7 : ℝ) ^ (k - 1) * B) := by
    dsimp [lam]; rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hexp_sum : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
    have hsum : ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L := by
      have hfac : ∑ i ∈ Finset.Icc 1 k, lam i =
          (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp [lam]; ring
      rw [hfac, sum_seven_pow_Icc]; ring
    rw [hsum, Real.rpow_def_of_pos hL0]; congr 1; ring
  have hmemP : ∀ (i : Fin k) (p : ℕ), p ∈ P i ↔ Nat.Prime p ∧
      L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧ (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ∧
      ¬ (p ∣ N.natAbs) := by
    intro i p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, hexp_lam, hexp_2lam, hexp_2lamk]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hle : L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤ L ^ (2 * (7 : ℝ) ^ (k - 1) * B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith only [hpow, hB])
      exact_mod_cast (h.2.2.1.trans hle).trans (Nat.le_ceil _)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemP i p).mp hpi
    have hj := (hmemP j p).mp hpj
    have hgap : ∀ a b : ℕ, a < b → 2 * (7 : ℝ) ^ a * B ≤ (7 : ℝ) ^ b * B := by
      intro a b hab
      have hp : (7 : ℝ) ^ (a + 1) ≤ (7 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at hp
      have : (0 : ℝ) < (7 : ℝ) ^ a := by positivity
      nlinarith only [hp, hB, this]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith only [hi.2.2.1, hj.2.1, this]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith only [hj.2.2.1, hi.2.1, this]
  ext a
  simp only [msetN, mset, mult, Aset, inA, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    hexp_sum]
  constructor
  · rintro ⟨⟨hlt, f, hfp, hfI, rfl⟩, hcop⟩
    have hfP : ∀ i : Fin k, f i ∈ P i := fun i => by
      refine (hmemP i (f i)).mpr ⟨hfp i, (hfI i).1, (hfI i).2, ?_⟩
      intro hdvd
      have hdiv_prod : f i ∣ ∏ j : Fin k, f j := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      have h1 : f i ∣ Nat.gcd (∏ j : Fin k, f j) N.natAbs := Nat.dvd_gcd hdiv_prod hdvd
      rw [hcop.gcd_eq_one] at h1
      exact (hfp i).not_dvd_one h1
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f hfP
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      KcLem72Hunt.primeFactors_prod_fin f hinj hfp
    have hsq : Squarefree (∏ i : Fin k, f i) := by
      have hsub : ∀ s : Finset (Fin k), Squarefree (∏ i ∈ s, f i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi]
          refine (Nat.squarefree_mul ?_).mpr ⟨(hfp i).squarefree, ih⟩
          exact Nat.Coprime.prod_right fun j hj =>
            (Nat.coprime_primes (hfp i) (hfp j)).mpr (fun h => hi (hinj h ▸ hj))
      exact hsub Finset.univ
    refine ⟨⟨Finset.one_le_prod fun i _ => (hfp i).one_le, Nat.lt_succ_iff.mp hlt⟩, hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      have hfilt : (∏ j : Fin k, f j).primeFactors.filter (fun ℓ => ℓ ∈ P i) = {f i} := by
        ext p
        rw [hpf, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, _, rfl⟩, hpPi⟩
          by_cases hji : j = i
          · rw [hji]
          · exfalso; exact Finset.disjoint_left.mp (hdisj j i hji) (hfP j) hpPi
        · rintro rfl; exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hfP i⟩
      rw [hfilt, Finset.card_singleton]
  · rintro ⟨⟨_, hle⟩, hsq, hcard, hone⟩
    have hex : ∀ i : Fin k, ∃ y, a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {y} :=
      fun i => Finset.card_eq_one.mp (hone i)
    choose f hf using hex
    have hfmem : ∀ i : Fin k, f i ∈ a.primeFactors ∧ f i ∈ P i := fun i => by
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp this
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f (fun i => (hfmem i).2)
    have himg : Finset.univ.image f = a.primeFactors := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact (hfmem i).1
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
    have ha_eq : a = ∏ i : Fin k, f i := by
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [← himg, Finset.prod_image (f := fun p : ℕ => p) (fun i _ j _ h => hinj h)] at hprod
      exact hprod.symm
    have hcop : Nat.Coprime a N.natAbs := by
      rw [ha_eq]
      exact Nat.Coprime.prod_left fun i _ =>
        ((hmemP i (f i)).mp (hfmem i).2).1.coprime_iff_not_dvd.mpr
          ((hmemP i (f i)).mp (hfmem i).2).2.2.2
    refine ⟨⟨Nat.lt_succ_of_le hle, f, fun i => ((hmemP i (f i)).mp (hfmem i).2).1,
      fun i => ⟨((hmemP i (f i)).mp (hfmem i).2).2.1, ((hmemP i (f i)).mp (hfmem i).2).2.2.1⟩,
      ha_eq⟩, hcop⟩

private lemma msetN_card_lower {k : ℕ} {B : ℝ} (hB : 2 ≤ B) :
    ∃ x_c : ℝ, Real.exp 4 ≤ x_c ∧ ∀ x : ℝ, x_c ≤ x →
      ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x →
        let L := Real.log x
        let mult := fun (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
          (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
            (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
        let mset := @Finset.filter ℕ mult (Classical.decPred mult)
          (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ k - 1) * B / 3)) + 1))
        let msetN := mset.filter (fun a => Nat.Coprime a N.natAbs)
        L ^ (((7 : ℝ) ^ k - 1) * B / 3) ≤
          (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k * (msetN.card : ℝ) := by
  classical
  obtain ⟨T₀, hT₀, hband⟩ := band_card_lower
  have hlog3 : ∀ᶠ L : ℝ in atTop, 16 * (7 : ℝ) ^ k * B * Real.log L ≤ L ^ (3 : ℝ) := by
    have hKpos : 0 < 16 * (7 : ℝ) ^ k * B := by positivity
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3)).bound
      (show (0 : ℝ) < 1 / (16 * (7 : ℝ) ^ k * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL hKpos.le
    have hcan : 16 * (7 : ℝ) ^ k * B * (1 / (16 * (7 : ℝ) ^ k * B) * L ^ (3 : ℝ)) = L ^ (3 : ℝ) := by
      field_simp [hKpos.ne']
    linarith only [hmul, hcan]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hlog3
  refine ⟨max (max (Real.exp 4) (Real.exp T₀)) (Real.exp T₁),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro x hx N hN hNx L mult mset msetN
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxeT : Real.exp T₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxeT1 : Real.exp T₁ ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hLT : T₀ ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hxeT
  have hLT1 : T₁ ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hxeT1
  have hL4 : 4 ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hxe4
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_log3 : 16 * (7 : ℝ) ^ k * B * Real.log L ≤ L ^ (3 : ℝ) := hT₁ L hLT1
  have hcard_pf : (N.natAbs.primeFactors.card : ℝ) ≤ 2 * L := by
    have h2pow : 2 ^ N.natAbs.primeFactors.card ≤ N.natAbs := by
      have hle1 : ∏ p ∈ N.natAbs.primeFactors, p ≤ N.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) (Nat.prod_primeFactors_dvd N.natAbs)
      have hle2 : 2 ^ N.natAbs.primeFactors.card ≤ ∏ p ∈ N.natAbs.primeFactors, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      exact hle2.trans hle1
    have h2r : (2 : ℝ) ^ N.natAbs.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) hNx
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ N.natAbs.primeFactors.card) h2r
    rw [Real.log_pow] at hlog
    change (N.natAbs.primeFactors.card : ℝ) * Real.log 2 ≤ L at hlog
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [hlog, hlog2_lo, Nat.cast_nonneg (α := ℝ) N.natAbs.primeFactors.card]
  let Pi : Fin k → Finset ℕ := fun i =>
    (Finset.Icc 1 (Nat.ceil (L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)))).filter
      (fun p : ℕ => Nat.Prime p ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
        (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B))
  let PiN : Fin k → Finset ℕ := fun i => (Pi i).filter (fun p => ¬ (p ∣ N.natAbs))
  have hmemPi : ∀ (i : Fin k) (p : ℕ), p ∈ Pi i ↔ Nat.Prime p ∧
      L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧ (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i p
    simp only [Pi, mem_filter, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨⟨h.1.one_le, Nat.cast_le.mp (h.2.2.trans (Nat.le_ceil _))⟩, h⟩
  have hmemPiN : ∀ (i : Fin k) (p : ℕ), p ∈ PiN i ↔ p ∈ Pi i ∧ ¬ (p ∣ N.natAbs) := by
    intro i p; simp only [PiN, mem_filter]
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (PiN i) (PiN j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemPi i p).mp ((hmemPiN i p).mp hpi).1
    have hj := (hmemPi j p).mp ((hmemPiN j p).mp hpj).1
    have hgap : ∀ a b : ℕ, a < b → 2 * (7 : ℝ) ^ a * B ≤ (7 : ℝ) ^ b * B := by
      intro a b hab
      have hp : (7 : ℝ) ^ (a + 1) ≤ (7 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at hp
      have : (0 : ℝ) < (7 : ℝ) ^ a := by positivity
      nlinarith only [hp, hB, this]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith only [hi.2.2, hj.2.1, this]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith only [hj.2.2, hi.2.1, this]
  have hsub : (Fintype.piFinset PiN).image (fun f => ∏ i : Fin k, f i) ⊆ msetN := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    have hfiN := fun i => (hmemPiN i (f i)).mp (Fintype.mem_piFinset.mp hf i)
    have hfi := fun i => (hmemPi i (f i)).mp (hfiN i).1
    simp only [msetN, mset, mult, mem_filter, mem_range]
    refine ⟨⟨?_, f, fun i => (hfi i).1, fun i => (hfi i).2, rfl⟩, ?_⟩
    · apply Nat.lt_succ_of_le
      have hb : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((f i : ℕ) : ℝ) ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfi i).2.2)
          _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
          _ = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
                ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
              ring
      exact_mod_cast hb.trans (Nat.le_ceil _)
    · exact Nat.Coprime.prod_left fun i _ =>
        (hfi i).1.coprime_iff_not_dvd.mpr (hfiN i).2
  have hprodinj : Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i)
      (Fintype.piFinset PiN : Set (Fin k → ℕ)) := by
    intro f hf f' hf' heq
    have hmemf : ∀ i, f i ∈ PiN i := Fintype.mem_piFinset.mp hf
    have hmemf' : ∀ i, f' i ∈ PiN i := Fintype.mem_piFinset.mp hf'
    have hinj := KcLem72Hunt.pi_injective PiN hdisj f hmemf
    have hinj' := KcLem72Hunt.pi_injective PiN hdisj f' hmemf'
    have hpf := KcLem72Hunt.primeFactors_prod_fin f hinj
      (fun i => ((hmemPi i (f i)).mp ((hmemPiN i (f i)).mp (hmemf i)).1).1)
    have hpf' := KcLem72Hunt.primeFactors_prod_fin f' hinj'
      (fun i => ((hmemPi i (f' i)).mp ((hmemPiN i (f' i)).mp (hmemf' i)).1).1)
    dsimp only at heq
    have himg : Finset.univ.image f = Finset.univ.image f' := by rw [← hpf, ← hpf', heq]
    funext i
    have hmi : f i ∈ Finset.univ.image f' := by
      rw [← himg]; exact mem_image_of_mem f (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.mp hmi
    by_cases hij : i = j
    · subst hij; exact hj.symm
    · exfalso
      have h1 := hmemf i
      have h2 := hmemf' j
      rw [hj] at h2
      exact Finset.disjoint_left.mp (hdisj i j hij) h1 h2
  have hcard_ge : (∏ i : Fin k, ((PiN i).card : ℝ)) ≤ (msetN.card : ℝ) := by
    have hnat : ∏ i : Fin k, (PiN i).card ≤ msetN.card := by
      calc ∏ i : Fin k, (PiN i).card = (Fintype.piFinset PiN).card := (Fintype.card_piFinset PiN).symm
        _ = ((Fintype.piFinset PiN).image (fun f => ∏ i : Fin k, f i)).card :=
            (Finset.card_image_of_injOn hprodinj).symm
        _ ≤ msetN.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hband_i : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤
      (8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((PiN i).card : ℝ) := by
    intro i
    let y := L ^ ((7 : ℝ) ^ (i : ℕ) * B)
    have h7i_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
    have hexp_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by nlinarith only [h7i_ge1, hB]
    have hyT : T₀ ≤ y := by
      have : L ≤ y := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1
      linarith
    have hy2 : y ^ 2 = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      dsimp [y]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    have hb := hband y hyT
    dsimp only at hb
    rw [hy2, Real.log_rpow hL0 _] at hb
    have hEq : 2 * (2 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) =
        (4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by ring
    have hPi_lo : L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤
        (4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by linarith only [hb, hEq]
    have hdiff_sub : Pi i \ PiN i ⊆ N.natAbs.primeFactors := by
      intro p hp
      obtain ⟨hpi, hnot⟩ := Finset.mem_sdiff.mp hp
      have hpP := ((hmemPi i p).mp hpi).1
      have hdvd : p ∣ N.natAbs := by
        by_contra hnd; exact hnot ((hmemPiN i p).mpr ⟨hpi, hnd⟩)
      exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, Int.natAbs_ne_zero.mpr hN⟩
    have hdiff_card : ((Pi i \ PiN i).card : ℝ) ≤ 2 * L :=
      le_trans (by exact_mod_cast Finset.card_le_card hdiff_sub) hcard_pf
    have hcard_split : ((Pi i).card : ℝ) = ((PiN i).card : ℝ) + ((Pi i \ PiN i).card : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p => ¬ (p ∣ N.natAbs)) (Pi i))
      have hnatR : ((Pi i \ PiN i).card : ℝ) + ((PiN i).card : ℝ) = ((Pi i).card : ℝ) := by
        exact_mod_cast hnat
      linarith only [hnatR]
    have h7ik : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_of_lt i.isLt)
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hfac_le : 4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L * (2 * L) ≤ L ^ (4 : ℝ) / 2 := by
      have h1 : 4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L * (2 * L) ≤
          (16 * (7 : ℝ) ^ k * B * Real.log L) * L / 2 := by
        have hstep : 8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L * L ≤ 8 * (7 : ℝ) ^ k * B * Real.log L * L := by
          have hnn : 0 ≤ 8 * B * Real.log L * L := by positivity
          have hm := mul_le_mul_of_nonneg_right h7ik hnn
          linarith only [hm]
        linarith only [hstep]
      have h2 : (16 * (7 : ℝ) ^ k * B * Real.log L) * L ≤ L ^ (3 : ℝ) * L :=
        mul_le_mul_of_nonneg_right hL_log3 hL0.le
      have h3 : L ^ (3 : ℝ) * L = L ^ (4 : ℝ) := by
        rw [← Real.rpow_add_one hL0.ne', show (3 : ℝ) + 1 = (4 : ℝ) by norm_num]
      calc 4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L * (2 * L)
          ≤ (16 * (7 : ℝ) ^ k * B * Real.log L) * L / 2 := h1
        _ ≤ (L ^ (3 : ℝ) * L) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
        _ = L ^ (4 : ℝ) / 2 := by rw [h3]
    have hL4_le : L ^ (4 : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith only [h7i_ge1, hB])
    have hdiff_mul : (4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i \ PiN i).card : ℝ) ≤
        L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_card
        (show 0 ≤ 4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L by positivity)
      linarith only [h1, hfac_le, hL4_le]
    rw [hcard_split, mul_add] at hPi_lo
    linarith only [hPi_lo, hdiff_mul]
  have hprod_lo : L ^ (((7 : ℝ) ^ k - 1) * B / 3) ≤
      ∏ i : Fin k, ((8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((PiN i).card : ℝ)) := by
    have hlhs : L ^ (((7 : ℝ) ^ k - 1) * B / 3) = ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [← Real.rpow_sum_of_pos hL0]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
        ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
      ring
    rw [hlhs]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg hL0.le _) (fun i _ => hband_i i)
  have hprod_rw : ∏ i : Fin k, ((8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((PiN i).card : ℝ)) =
      (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
        (∏ i : Fin k, ((PiN i).card : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hpref_nn : 0 ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k := by
    have h1 : 0 ≤ ∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Finset.prod_nonneg fun i _ => by positivity
    positivity
  calc L ^ (((7 : ℝ) ^ k - 1) * B / 3)
      ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
          (∏ i : Fin k, ((PiN i).card : ℝ)) := by rwa [← hprod_rw]
    _ ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k * (msetN.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_ge hpref_nn

set_option maxHeartbeats 1200000 in
theorem thm113_main : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B₆ : ℝ, 2 ≤ B₆ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ∀ B : ℝ, B₆ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
      ((∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 2000 → ¬ bad x ζ A₀ N.natAbs →
          (∀ u v : ℕ → ℝ, (∀ a ∈ msetN k B x N, 1000 * (N.natAbs : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
            ∑ a ∈ msetN k B x N, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
          (∀ u v : ℝ, 1000 * (N.natAbs : ℝ) ≤ u → u ≤ v → v ≤ x →
            |∑ a ∈ msetN k B x N, Rw x N a u v - (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
          (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
            ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
            ∀ a ∈ msetN k B x N, a ∉ E → ∀ u v : ℝ, 1000 * (N.natAbs : ℝ) ≤ u → u ≤ v → v ≤ x →
              |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - γ / 2) * Sa N a * x / (a : ℝ))) ∧
       (∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 2000 → ¬ bad x ζ A₀ N.natAbs →
          |∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) - (Real.log 2) ^ k * S N| ≤ ε * (Real.log 2) ^ k * S N))) := by
  classical
  intro mult mset S Sa Rw msetN bad D γ hD hγ k hk_gt
  have hk_gt6 : (6 : ℝ) < (k : ℝ) := by linarith only [hk_gt, hD, hγ]
  have hk7 : 7 ≤ k := by
    have : 6 < k := by exact_mod_cast hk_gt6
    omega
  have hk1 : 1 ≤ k := by omega
  have hk7R : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  let Δ : ℝ := (k : ℝ) - (6 + 4 * (D + γ))
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith only [hk_gt]
  let η : ℝ := min (1 / 200) (Δ / (100 * ((k : ℝ) + 10)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hΔ (by positivity))
  have hη_le1 : η ≤ 1 / 200 := min_le_left _ _
  have hη_le2 : η ≤ Δ / (100 * ((k : ℝ) + 10)) := min_le_right _ _
  have h100η : 100 * ((k : ℝ) + 10) * η ≤ Δ := by
    have hpos : (0 : ℝ) < 100 * ((k : ℝ) + 10) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hη_le2 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    exact hmul
  let θ₂ : ℝ := η
  let ζ : ℝ := 1 - η
  let ι : ℝ := 1 - 4 * η
  let ϱ : ℝ := 1 - 2 * η
  let Cpar : ℝ := η
  let Epar : ℝ := 5 + 2 * (D + γ) + 2 * η
  have hθ₂0 : 0 < θ₂ := hη_pos
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; linarith only [hη_le1]
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; linarith only [hη_le1]
  have hζ1 : ζ < 1 := by dsimp [ζ]; linarith only [hη_pos]
  have hζ99 : 99 / 100 ≤ ζ := by dsimp [ζ]; linarith only [hη_le1]
  have hζ56 : 5 / 6 ≤ ζ := by linarith only [hζ99]
  have hι0 : 0 < ι := by dsimp [ι]; linarith only [hη_le1]
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; linarith only [hη_pos]
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; linarith only [hη_pos]
  have hCp0 : 0 < Cpar := hη_pos
  have hEp0 : 0 < Epar := by dsimp [Epar]; linarith only [hD, hγ, hη_pos]
  let F : ℝ := Epar + 4 * Cpar - 2 * ζ
  have hF_eq : F = 3 + 2 * (D + γ) + 8 * η := by dsimp [F, Epar, Cpar, ζ]; ring
  have hF0 : F > 0 := by linarith only [hF_eq, hD, hγ, hη_pos]
  have h2F : 2 * F < ι * (k : ℝ) := by
    have hdiff : ι * (k : ℝ) - 2 * F = Δ - (4 * (k : ℝ) + 16) * η := by
      dsimp [ι, Δ]; rw [hF_eq]; ring
    have h4k : (4 * (k : ℝ) + 16) * η < 100 * ((k : ℝ) + 10) * η := by
      nlinarith only [hk7R, hη_pos]
    linarith only [hdiff, h4k, h100η]
  have hFϱ : F + ϱ < ι * (k : ℝ) := by
    have hlt : F + ϱ < 2 * F := by dsimp [ϱ]; linarith only [hF_eq, hD, hγ, hη_pos]
    linarith only [hlt, h2F]
  let t : ℝ := F + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F))
  let A₀ : ℝ := t + 1
  let c₀ : ℝ := 2 * (k : ℝ) + 3 * A₀ + 1
  let Es : ℝ := Epar + 9 * A₀ + 1
  let D₁ : ℝ := (Es + 2 * A₀ + 4 * Cpar + 3) / 2
  let B₀ : ℝ := max (max (50 * (2 * (k : ℝ) * ι + (Epar + 1) + 4 * Cpar + 3 * A₀ + 3))
      (200 * (2 * t + 2 * c₀ + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)))
    (1000 * (8 * D₁ + 4 * (k : ℝ) + 5))
  have ht0 : 0 < t := by
    have hm : 0 < min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F) :=
      lt_min (by linarith only [h2F]) (by linarith only [hFϱ])
    have hm2 : 0 < min (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F)) :=
      lt_min one_pos (by linarith only [hm])
    dsimp [t]; linarith only [hF0, hm2]
  have hA₀0 : 0 < A₀ := by dsimp [A₀]; linarith only [ht0]
  let B₆ : ℝ := max 2 B₀
  refine ⟨B₆, le_max_left 2 B₀, ζ, hζ99, hζ1, A₀, hA₀0, ?_⟩
  intro B hB
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₀) hB
  have hB₀B : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  obtain ⟨C₀, hC₀, x_cor, hx_cor3, hCor149⟩ :=
    KcShiftCor149Proof.assembled_cor149 KcShift148.prop148_main
      θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hζ56 hι0 hθιϱ hϱ1
      Cpar Epar hCp0 hEp0 hF0 k hk1 h2F hFϱ (D + γ + 1) (by linarith only [hD, hγ])
  obtain ⟨x_c, hx_c4, hcard_lo⟩ := msetN_card_lower (k := k) hB2
  let K_scl : ℝ := (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7k_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hK_scl_pos : 0 < K_scl := by
    dsimp [K_scl]
    have hnum : 0 ≤ ((7 : ℝ) ^ k - 1) * B / 6 := by nlinarith only [h7k_ge1, hB2]
    have hdiv : 0 ≤ (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 := div_nonneg hnum hlog2_pos.le
    linarith only [hdiv]
  have h7km1_pos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by
    have : (0 : ℝ) < (7 : ℝ) ^ (k - 1) := by positivity
    nlinarith only [this, hB2]
  have hev_lamk : ∀ᶠ L : ℝ in atTop, (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL h7km1_pos.le
    have hcan : (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [h7km1_pos.ne']
    linarith only [hmul, hcan]
  have hev_err1 : ∀ᶠ L : ℝ in atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) ≤ 1 / 2 := by
    have ht := (rpow_neg_mul_log_sq_tendsto (show 0 < 2 * η by linarith only [hη_pos])).const_mul
      (C₀ * K_scl)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL
    linarith only [hL]
  have hev_err2 : ∀ᶠ L : ℝ in atTop, C₀ * L ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    have ht : Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop one_pos).const_mul C₀
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL
    linarith only [hL]
  have hev_Lx := Real.tendsto_log_atTop.eventually
    ((eventually_ge_atTop (Real.exp 1)).and (hev_lamk.and (hev_err1.and hev_err2)))
  obtain ⟨x_ev, hx_ev⟩ := eventually_atTop.mp hev_Lx
  let K_card : ℝ := ∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)
  have hK_card_pos : 0 < K_card := Finset.prod_pos fun i _ => by positivity
  let C : ℝ := max 1 K_card
  have hC1 : 1 ≤ C := le_max_left 1 K_card
  have hC_pos : 0 < C := by linarith only [hC1]
  have hKC : K_card ≤ C := le_max_right 1 K_card
  let x₀ : ℝ := max (max x_cor x_c) (max x_ev (Real.exp 4))
  have hx₀3 : 3 ≤ x₀ := le_trans hx_cor3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, x₀, hx₀3, ?_, ?_⟩
  · intro x hx N hN hNe hN2000 hnb
    have hx_cor' : x_cor ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx_c' : x_c ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx_ev' : x_ev ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
    have hN1000 : (N.natAbs : ℝ) ≤ x / 1000 := by linarith only [hN2000, hxpos]
    have hNx : (N.natAbs : ℝ) ≤ x := by linarith only [hN2000, hxpos]
    obtain ⟨hLe1, hlamk_le, herr1, herr2⟩ := hx_ev x hx_ev'
    let L : ℝ := Real.log x
    have hL4 : 4 ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]; exact hxe4
    have hL0 : 0 < L := by linarith only [hL4]
    have hL1 : 1 ≤ L := by linarith only [hL4]
    have hlogL1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe1
    let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
    have hlam1 : B₀ * Real.log L ≤ lam 1 := by
      dsimp [lam]; simp only [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hB₀B (by linarith only [hlogL1])
    have hlam_step : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
      intro i hi1 hik
      dsimp [lam]
      have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ']
      rw [hi_eq]; exact le_of_eq (by ring)
    have hAset_eq := msetN_eq_Aset hk1 hB2 hxe4 N
    have hcor := hCor149 x hx_cor' N hN hNe hN1000 hnb lam hlam1 hlamk_le hlam_step
    dsimp only at hcor hAset_eq
    have hScl_le : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) ≤ K_scl * Real.log L := by
      have hsum_eq : ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L := by
        have hfac : ∑ i ∈ Finset.Icc 1 k, lam i =
            (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp [lam]; ring
        rw [hfac, sum_seven_pow_Icc]; ring
      rw [hsum_eq]; dsimp [K_scl]
      have h1 : (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L / Real.log 2 =
          (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 * Real.log L := by ring
      rw [h1]; nlinarith only [hlogL1]
    have hPart1_unit : ∀ u v : ℕ → ℝ,
        (∀ a ∈ msetN k B x N, 1000 * (N.natAbs : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
        ∑ a ∈ msetN k B x N, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤
          x * L ^ (-D - γ) := by
      intro u v huv
      have hc1 := hcor.1 u v (by rw [← hAset_eq]; exact huv)
      rw [← hAset_eq] at hc1
      have hexp1 : (5 / 2 : ℝ) - Cpar - Epar / 2 = (-D - γ) + -(2 * η) := by
        dsimp [Cpar, Epar]; ring
      have hexp2 : -(D + γ + 1) = (-D - γ) + -(1 : ℝ) := by ring
      have hpow1 : L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) = L ^ (-D - γ) * L ^ (-(2 * η)) := by
        rw [hexp1, Real.rpow_add hL0]
      have hpow2 : L ^ (-(D + γ + 1)) = L ^ (-D - γ) * L ^ (-(1 : ℝ)) := by
        rw [hexp2, Real.rpow_add hL0]
      rw [hpow1, hpow2] at hc1
      have hterm1 : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
          (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L ≤
          (x * L ^ (-D - γ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) := by
        have hnn : 0 ≤ x * (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L := by positivity
        calc ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
              (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L
            = ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) *
              (x * (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L) := by ring
          _ ≤ (K_scl * Real.log L) * (x * (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L) :=
              mul_le_mul_of_nonneg_right hScl_le hnn
          _ = (x * L ^ (-D - γ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) := by ring
      have hcomb : C₀ * (((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
            (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L +
            x * (L ^ (-D - γ) * L ^ (-(1 : ℝ)))) ≤
          (x * L ^ (-D - γ)) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) +
            C₀ * L ^ (-(1 : ℝ))) := by
        have hadd : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
              (L ^ (-D - γ) * L ^ (-(2 * η))) * Real.log L +
              x * (L ^ (-D - γ) * L ^ (-(1 : ℝ))) ≤
            (x * L ^ (-D - γ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) +
              x * (L ^ (-D - γ) * L ^ (-(1 : ℝ))) := by linarith only [hterm1]
        have hmul := mul_le_mul_of_nonneg_left hadd hC₀.le
        linarith only [hmul]
      have hsum1 : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(2 * η)))) + C₀ * L ^ (-(1 : ℝ)) ≤ 1 := by
        linarith only [herr1, herr2]
      have hfinal := mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ x * L ^ (-D - γ) by positivity)
      rw [mul_one] at hfinal
      exact le_trans hc1 (le_trans hcomb hfinal)
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      have h1 := hPart1_unit u v huv
      have hnn : 0 ≤ x * L ^ (-D - γ) := by positivity
      have h2 := mul_le_mul_of_nonneg_right hC1 hnn
      linarith only [h1, h2]
    · intro u v hu huv hv
      have h1 := hPart1_unit (fun _ => u) (fun _ => v) (fun _ _ => ⟨hu, huv, hv⟩)
      have htri : |∑ a ∈ msetN k B x N, Rw x N a u v -
            (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)| ≤
          ∑ a ∈ msetN k B x N, |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| := by
        have heq : (∑ a ∈ msetN k B x N, Rw x N a u v) -
              (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) =
            ∑ a ∈ msetN k B x N, (Rw x N a u v - Sa N a * (v - u) / (a : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_; ring
        rw [heq]
        exact Finset.abs_sum_le_sum_abs _ _
      have hnn : 0 ≤ x * L ^ (-D - γ) := by positivity
      have h2 := mul_le_mul_of_nonneg_right hC1 hnn
      linarith only [htri, h1, h2]
    · let badA : ℕ → Prop := fun a =>
        ∃ u v : ℝ, 1000 * (N.natAbs : ℝ) ≤ u ∧ u ≤ v ∧ v ≤ x ∧
          L ^ (-D - γ / 2) * Sa N a * x / (a : ℝ) < |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)|
      let E : Finset ℕ := (msetN k B x N).filter badA
      have hE_sub : E ⊆ msetN k B x N := Finset.filter_subset _ _
      let M : ℝ := ((7 : ℝ) ^ k - 1) * B / 3
      have hmset_bounds : ∀ a ∈ msetN k B x N, 1 ≤ a ∧ (a : ℝ) ≤ L ^ M := by
        intro a ha
        have ham : a ∈ mset k B x := (Finset.mem_filter.mp ha).1
        obtain ⟨f, hfp, hfI, rfl⟩ := (Finset.mem_filter.mp ham).2
        refine ⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
            ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
          _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
          _ = L ^ M := by
              congr 1; dsimp [M]
              rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
                ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
              ring
      let uE : ℕ → ℝ := fun a => if h : badA a then Classical.choose h else x
      let vE : ℕ → ℝ := fun a => if h : badA a then Classical.choose (Classical.choose_spec h) else x
      have huvE : ∀ a ∈ msetN k B x N, 1000 * (N.natAbs : ℝ) ≤ uE a ∧ uE a ≤ vE a ∧ vE a ≤ x := by
        intro a _
        dsimp [uE, vE]
        split_ifs with h
        · obtain ⟨h1, h2, h3, _⟩ := Classical.choose_spec (Classical.choose_spec h)
          exact ⟨h1, h2, h3⟩
        · exact ⟨by linarith only [hN2000, hxpos], le_rfl, le_rfl⟩
      have hE_recip : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ L ^ (-(γ / 2)) := by
        have hmarkov : L ^ (-D - γ / 2) * x * (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ x * L ^ (-D - γ) := by
          rw [Finset.mul_sum]
          calc ∑ a ∈ E, L ^ (-D - γ / 2) * x * (1 / (a : ℝ))
              ≤ ∑ a ∈ E, |Rw x N a (uE a) (vE a) - Sa N a * (vE a - uE a) / (a : ℝ)| := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hbad : badA a := (Finset.mem_filter.mp ha).2
                have hspec := Classical.choose_spec (Classical.choose_spec hbad)
                have hlt : L ^ (-D - γ / 2) * Sa N a * x / (a : ℝ) <
                    |Rw x N a (uE a) (vE a) - Sa N a * (vE a - uE a) / (a : ℝ)| := by
                  simpa only [uE, vE, dite_eq_left hbad] using hspec.2.2.2
                have hSa1 : (1 : ℝ) ≤ Sa N a := Sa_ge_one N a
                have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hmset_bounds a (hE_sub ha)).1
                have hcmp : L ^ (-D - γ / 2) * x * (1 / (a : ℝ)) ≤
                    L ^ (-D - γ / 2) * Sa N a * x / (a : ℝ) := by
                  have h1 : x * (1 / (a : ℝ)) ≤ Sa N a * x / (a : ℝ) := by
                    have he1 : x * (1 / (a : ℝ)) = 1 * (x / (a : ℝ)) := by ring
                    have he2 : Sa N a * x / (a : ℝ) = Sa N a * (x / (a : ℝ)) := by ring
                    nlinarith only [hSa1, show 0 ≤ x / (a : ℝ) by positivity, he1, he2]
                  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le (-D - γ / 2))
                  have he3 : L ^ (-D - γ / 2) * (Sa N a * x / (a : ℝ)) =
                      L ^ (-D - γ / 2) * Sa N a * x / (a : ℝ) := by ring
                  linarith only [h2, he3]
                linarith only [hcmp, hlt]
            _ ≤ ∑ a ∈ msetN k B x N, |Rw x N a (uE a) (vE a) - Sa N a * (vE a - uE a) / (a : ℝ)| :=
                Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => abs_nonneg _)
            _ ≤ x * L ^ (-D - γ) := hPart1_unit uE vE huvE
        have hpos : 0 < L ^ (-D - γ / 2) * x := by positivity
        have hmul_eq : L ^ (-D - γ / 2) * x * L ^ (-(γ / 2)) = x * L ^ (-D - γ) := by
          have hpow : L ^ (-D - γ / 2) * L ^ (-(γ / 2)) = L ^ (-D - γ) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
          calc L ^ (-D - γ / 2) * x * L ^ (-(γ / 2))
              = x * (L ^ (-D - γ / 2) * L ^ (-(γ / 2))) := by ring
            _ = x * L ^ (-D - γ) := by rw [hpow]
        nlinarith only [hmarkov, hpos, hmul_eq]
      have hE_card : (E.card : ℝ) ≤ K_card * (Real.log L) ^ k * L ^ (-(γ / 2)) *
          ((msetN k B x N).card : ℝ) := by
        have hcard_div : (E.card : ℝ) / L ^ M ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
          calc (E.card : ℝ) / L ^ M = ∑ _a ∈ E, (1 : ℝ) / L ^ M := by simp [div_eq_mul_inv]
            _ ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hb := hmset_bounds a (hE_sub ha)
                exact one_div_le_one_div_of_le (by exact_mod_cast hb.1) hb.2
        have hLM_pos : 0 < L ^ M := Real.rpow_pos_of_pos hL0 M
        have hE_le_LM : (E.card : ℝ) ≤ L ^ M * L ^ (-(γ / 2)) := by
          have h2 := (div_le_iff₀ hLM_pos).mp (le_trans hcard_div hE_recip)
          linarith only [h2]
        have hclo := hcard_lo x hx_c' N hN hNx
        dsimp only at hclo
        have hstep := mul_le_mul_of_nonneg_right hclo (Real.rpow_nonneg hL0.le (-(γ / 2)))
        have hring : K_card * (Real.log L) ^ k * ((msetN k B x N).card : ℝ) * L ^ (-(γ / 2)) =
            K_card * (Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ) := by ring
        exact le_trans hE_le_LM (by linarith only [hstep, hring])
      refine ⟨E, hE_sub, ?_, ?_, ?_⟩
      · have hnn : 0 ≤ L ^ (-(γ / 2)) := Real.rpow_nonneg hL0.le _
        nlinarith only [hE_recip, hC1, hnn]
      · have hnn : 0 ≤ (Real.log L) ^ k * L ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hKC hnn
        linarith only [hE_card, hmul]
      · intro a ha haE u v hu huv hv
        by_contra hlt
        push Not at hlt
        exact haE (Finset.mem_filter.mpr ⟨ha, u, v, hu, huv, hv, hlt⟩)
  · intro ε hε
    let x₁ : ℝ := max x₀ (Real.exp (Real.exp (C₀ / ε)))
    refine ⟨x₁, le_max_left _ _, ?_⟩
    intro x hx N hN hNe hN2000 hnb
    have hx0' : x₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx_eps : Real.exp (Real.exp (C₀ / ε)) ≤ x := le_trans (le_max_right _ _) hx
    have hx_cor' : x_cor ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0'
    have hx_ev' : x_ev ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0'
    have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0'
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
    have hN1000 : (N.natAbs : ℝ) ≤ x / 1000 := by linarith only [hN2000, hxpos]
    obtain ⟨hLe1, hlamk_le, _, _⟩ := hx_ev x hx_ev'
    let L : ℝ := Real.log x
    have hL4 : 4 ≤ L := by rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]; exact hxe4
    have hL0 : 0 < L := by linarith only [hL4]
    have hlogL1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe1
    have hlogL_pos : 0 < Real.log L := by linarith only [hlogL1]
    have hL_eps : Real.exp (C₀ / ε) ≤ L := by
      rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]; exact hx_eps
    have hlogL_eps : C₀ / ε ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL0]; exact hL_eps
    have hC0_div : C₀ / Real.log L ≤ ε := by
      rw [div_le_iff₀ hlogL_pos]
      have h1 := (div_le_iff₀ hε).mp hlogL_eps
      linarith only [h1]
    let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
    have hlam1 : B₀ * Real.log L ≤ lam 1 := by
      dsimp [lam]; simp only [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hB₀B (by linarith only [hlogL1])
    have hlam_step : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
      intro i hi1 hik
      dsimp [lam]
      have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ']
      rw [hi_eq]; exact le_of_eq (by ring)
    have hAset_eq := msetN_eq_Aset hk1 hB2 hxe4 N
    have hcor2 := (hCor149 x hx_cor' N hN hNe hN1000 hnb lam hlam1 hlamk_le hlam_step).2.1
    dsimp only at hcor2 hAset_eq
    rw [← hAset_eq] at hcor2
    have hSN1 : 1 ≤ S N := by
      have h1 := Sa_ge_one N 1
      simpa only [Nat.primeFactors_one, Finset.prod_empty, mul_one] using h1
    have hRHS_nn : 0 ≤ (Real.log 2) ^ k * S N := by positivity
    have hmul := mul_le_mul_of_nonneg_right hC0_div hRHS_nn
    have hring : C₀ / Real.log L * ((Real.log 2) ^ k * S N) =
        C₀ * (Real.log 2) ^ k * S N / Real.log L := by ring
    linarith only [hcor2, hmul, hring]

end KcShiftThm113Proof
