import Mathlib
import Conjectures.TriangleLogSaving.Pc01
import Conjectures.TriangleLogSaving.D05a
import Conjectures.TriangleLogSaving.Pc08
import Conjectures.TriangleLogSaving.D02dV2
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

namespace Conjectures.TriangleLogSaving.Pc04Aux

open MeasureTheory Set Finset
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

noncomputable section

def mult (y : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)

def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

def Fset (x : ℝ) (S : Finset ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S,
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)

lemma mult_eq_ord (y : ℝ) : mult y = AM110Seed.ord y := rfl

lemma Fset_nonneg (x : ℝ) (S : Finset ℝ) : 0 ≤ Fset x S := by
  obtain ⟨⟨_, _, hP⟩, _⟩ := Conjectures.TriangleLogSaving.Pc08
  let e : S ≃ Fin S.card := S.equivFin
  let yv : Fin S.card → ℝ := fun i => (e.symm i : ℝ)
  let av : Fin S.card → ℝ := fun i => (mult (yv i) : ℝ)
  have hnn := (hP S.card yv av (Real.log x)).2.1
  have heq : Fset x S =
      ∑ i : Fin S.card, ∑ j : Fin S.card,
        av i * av j * (4 / (4 + (yv i - yv j) ^ 2)) * Real.cos ((yv i - yv j) * Real.log x) := by
    unfold Fset
    rw [← Finset.sum_coe_sort S, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort S, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [yv, av]
    push_cast
    ring
  rw [heq]
  exact hnn

lemma full_filter_eq {U1 U2 t : ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full (Set.Ioc 0 U1) Γ1) (h2 : full (Set.Ioc 0 U2) Γ2)
    (ht1 : t ≤ U1) (ht2 : t ≤ U2) :
    Γ1.filter (fun y => y ≤ t) = Γ2.filter (fun y => y ≤ t) := by
  ext y
  simp only [Finset.mem_filter, h1 y, h2 y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨⟨h0, hle.trans ht2⟩, hm⟩, hle⟩
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨⟨h0, hle.trans ht1⟩, hm⟩, hle⟩

lemma full_filter_full {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    full (Set.Ioc 0 t) (Γ.filter (fun y => y ≤ t)) := by
  intro y
  simp only [Finset.mem_filter, hΓ y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨h0, hle⟩, hm⟩
  · rintro ⟨⟨h0, hle⟩, hm⟩
    exact ⟨⟨⟨h0, hle.trans ht⟩, hm⟩, hle⟩

lemma dyadic_layer_cake {r : ℝ} {K : ℕ} (_hr0 : 0 ≤ r) (hrK : r ≤ (2 : ℝ) ^ K) :
    r ≤ 1 + ∑ m ∈ Finset.range K, if (2 : ℝ) ^ m < r then (2 : ℝ) ^ (m + 1) else 0 := by
  induction K with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hrK ⊢
    exact hrK
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : r ≤ (2 : ℝ) ^ K
    · have h1 := ih hle
      have hnn : 0 ≤ (if (2 : ℝ) ^ K < r then (2 : ℝ) ^ (K + 1) else 0) := by
        split_ifs <;> positivity
      linarith
    · have hgt : (2 : ℝ) ^ K < r := lt_of_not_ge hle
      rw [ite_eq_left hgt]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range K,
          if (2 : ℝ) ^ m < r then (2 : ℝ) ^ (m + 1) else 0 :=
        Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
      linarith

lemma geom_half_sum_le (K : ℕ) : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith [show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) by ring]

lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

lemma geom_sqrt2_sum_le (K : ℕ) :
    ∑ m ∈ Finset.range K, (Real.sqrt 2) ^ m ≤ 4 * Real.sqrt ((2 : ℝ) ^ K) := by
  have hsq2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
    have h1 : (5 / 4 : ℝ) ^ 2 < 2 := by norm_num
    have h2 : (5 / 4 : ℝ) = Real.sqrt ((5 / 4 : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  have hne : Real.sqrt 2 ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hpow : (Real.sqrt 2) ^ K = Real.sqrt ((2 : ℝ) ^ K) := (sqrt_two_pow K).symm
  rw [hpow]
  have hden : (1 / 4 : ℝ) < Real.sqrt 2 - 1 := by linarith
  have hnum : Real.sqrt ((2 : ℝ) ^ K) - 1 ≤ Real.sqrt ((2 : ℝ) ^ K) := by linarith
  calc
    (Real.sqrt ((2 : ℝ) ^ K) - 1) / (Real.sqrt 2 - 1)
      ≤ Real.sqrt ((2 : ℝ) ^ K) / (Real.sqrt 2 - 1) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ Real.sqrt ((2 : ℝ) ^ K) / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hden.le
    _ = 4 * Real.sqrt ((2 : ℝ) ^ K) := by ring

lemma log_ge_two {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h16 : Real.exp 2 ≤ x := by nlinarith [Real.exp_pos 1]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr h16

lemma two_pow_le_of_le_floor_logb {U : ℝ} (hU : 1 ≤ U) {m : ℕ} (hm : m ≤ ⌊Real.logb 2 U⌋₊) :
    (2 : ℝ) ^ m ≤ U := by
  have h1 : (m : ℝ) ≤ Real.logb 2 U :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.logb_nonneg (by norm_num) hU))
  have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) h1
  rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2

/-! ### Wrapper for D02dV2 (Part 1 → Part 2 bridge and interval integrability) -/

def F_finsum (x T : ℝ) : ℝ :=
  ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
    (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
      ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
    else 0)
  else 0

lemma F_finsum_eq_Fset {x U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    F_finsum x t = Fset x (Γ.filter (fun y => y ≤ t)) := by
  let S := Γ.filter (fun y => y ≤ t)
  have hS : full (Set.Ioc 0 t) S := full_filter_full hΓ ht
  unfold F_finsum Fset
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_left (show 0 < y ∧ y ≤ t from ((hS y).mp hy).1)]
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [ite_eq_left (show 0 < z ∧ z ≤ t from ((hS z).mp hz).1)]
      ring
    · intro z hz
      change (if 0 < z ∧ z ≤ t then _ else 0) ≠ 0 at hz
      by_cases hm : mult z = 0
      · simp [hm] at hz
      by_cases hc : 0 < z ∧ z ≤ t
      · exact (hS z).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
      · simp [hc] at hz
  · intro y hy
    rw [Function.mem_support] at hy
    by_cases hm : mult y = 0
    · simp [hm] at hy
    by_cases hc : 0 < y ∧ y ≤ t
    · exact (hS y).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
    · simp [hc] at hy

def levelsFn (x : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)

def AFn (x : ℝ) : ℝ := ∑ m ∈ levelsFn x,
  (F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
    ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2)

lemma d02d_clean (hRH : RiemannHypothesis) :
    (∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
    (∀ x : ℝ, 2 ≤ x → ∀ m ∈ levelsFn x,
      IntervalIntegrable (fun t => F_finsum x t / t ^ 2)
        MeasureTheory.volume ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) ∧
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        ∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r),
          ((N : ℝ) / (2 : ℝ) ^ r) *
            (AFn ((N : ℝ) / (2 : ℝ) ^ r) + AFn (2 * ((N : ℝ) / (2 : ℝ) ^ r)))) := by
  exact Conjectures.TriangleLogSaving.D02dV2 hRH

lemma dyadic_small_sum_le (N : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (∑ r ∈ (Finset.range N).filter
      (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X),
      (N : ℝ) / (2 : ℝ) ^ r) ≤ 2 * X := by
  let S := (Finset.range N).filter
    (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X)
  by_cases hne : S.Nonempty
  · let r0 := S.min' hne
    have hr0_lt : (N : ℝ) / (2 : ℝ) ^ r0 < X :=
      (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.2
    have hterm : ∀ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ X * (1 / 2 : ℝ) ^ (r - r0) := by
      intro r hr
      have hr0_le : r0 ≤ r := Finset.min'_le S r hr
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ r0 * (2 : ℝ) ^ (r - r0) := by
        rw [← pow_add, Nat.add_sub_of_le hr0_le]
      rw [hpow, ← div_div, div_eq_mul_one_div, one_div_pow]
      exact mul_le_mul_of_nonneg_right hr0_lt.le (by positivity)
    have hinj : Set.InjOn (fun r => r - r0) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.min'_le S a ha
      have hb' := Finset.min'_le S b hb
      omega
    let K := (S.image (fun r => r - r0)).sup id + 1
    have hsub : S.image (fun r => r - r0) ⊆ Finset.range K := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc
      ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r
        ≤ ∑ r ∈ S, X * (1 / 2 : ℝ) ^ (r - r0) := Finset.sum_le_sum hterm
      _ = X * ∑ r ∈ S, (1 / 2 : ℝ) ^ (r - r0) := (Finset.mul_sum ..).symm
      _ = X * ∑ k ∈ S.image (fun r => r - r0), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
      _ ≤ X * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hX
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le K) hX
      _ = 2 * X := by ring
  · change ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ 2 * X
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

lemma pc04_part1
    (hCount :
      RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full' (Set.Ioc 0 x) Γ ∧
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult' y * mult' z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      let R := fun j : ℕ => F ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
      ∀ u : ℝ, 1 ≤ u →
       let B := M.filter (fun j => u < R j)
       (B.card : ℝ) ≤ C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)))
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
        let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
          (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
        (∑ m ∈ M, (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)) ≤
          C * (Real.log x) ^ 2 := by
  obtain ⟨Ccnt, hCcnt, hCnt⟩ := hCount hRH
  obtain ⟨Cp1, hCp1, hPc01⟩ := Conjectures.TriangleLogSaving.Pc01 hRH
  obtain ⟨Cd05, hCd05, hD05⟩ := Conjectures.TriangleLogSaving.D05a
  obtain ⟨Ctriv, hCtriv, hTriv⟩ := F_trivial_upper hRH
  obtain ⟨Cmont, hCmont, hMont⟩ := montgomery_F_upper hRH
  obtain ⟨_, hIntD02, _⟩ := d02d_clean hRH
  let Ctop : ℝ := max 1 (4 * Ctriv)
  have hCtop_ge1 : 1 ≤ Ctop := le_max_left _ _
  have hCtop_ge4 : 4 * Ctriv ≤ Ctop := le_max_right _ _
  let Cmid : ℝ := 3 + Ccnt * (4 + 8 * Real.sqrt (2 * Ctop))
  have hCmid_pos : 0 < Cmid := by dsimp only [Cmid]; positivity
  let Ctot : ℝ := Cd05 * (4 * Ctriv + Cmont) + (2 * Cmid + Cp1)
  refine ⟨Ctot, by dsimp only [Ctot]; positivity, fun x hx Γ hΓ => ?_⟩
  set L : ℝ := Real.log x
  have hL_ge2 : 2 ≤ L := log_ge_two hx
  have hL_pos : 0 < L := by linarith
  let Lmax : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊
  let F : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t))
  let Fend : ℕ → ℝ := fun m => F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
  let Iblock : ℕ → ℝ := fun m =>
    ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2
  have h2m_le : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m ≤ 2 * x ^ 2 := fun m hm =>
    two_pow_le_of_le_floor_logb (by nlinarith) hm
  have hMall_eq : (Finset.range (Lmax + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) =
      Finset.range (Lmax + 1) :=
    Finset.filter_true_of_mem fun m hm => h2m_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  change (∑ m ∈ (Finset.range (Lmax + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2),
      (Fend m + Iblock m)) ≤ Ctot * L ^ 2
  rw [hMall_eq]
  -- Integrability of F t / t^2 on Icc (2^m) (2^(m+1)) for all m ≤ Lmax
  have hIcc_int : ∀ m : ℕ, m ≤ Lmax →
      IntegrableOn (fun t : ℝ => F t / t ^ 2) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) := by
    intro m hm
    have hm_mem : m ∈ levelsFn x := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hint := hIntD02 x (by linarith) m hm_mem
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hioc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
    have hicc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hioc
    have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
      rw [pow_succ]; linarith [h2m_le m hm]
    refine hicc.congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only [F]
    rw [F_finsum_eq_Fset hΓ (ht.2.trans h2m1_le)]
  -- Split range (Lmax + 1) into outer (handled by D05a) and middle (handled by hCount + Pc01)
  classical
  let pOuter : ℕ → Prop := fun m => (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) ∨ x ≤ (2 : ℝ) ^ m
  let Mouter := (Finset.range (Lmax + 1)).filter pOuter
  let Mmid := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  have hcomp_eq : (Finset.range (Lmax + 1)).filter (fun m => ¬ pOuter m) = Mmid := by
    ext m
    simp only [Mmid, pOuter, Finset.mem_filter, Finset.mem_range, not_or, not_lt, not_le]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog : (m : ℝ) < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_natCast]
        exact hhi
      have hfl : m ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor hlog.le
      omega
    · rintro ⟨hm, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog_le : Real.logb 2 x ≤ Real.logb 2 (2 * x ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
      have hfl_le : ⌊Real.logb 2 x⌋₊ ≤ Lmax := Nat.floor_mono hlog_le
      omega
  -- Part A: Outer blocks via D05a + F_trivial_upper + montgomery_F_upper
  have hOuter : ∑ m ∈ Mouter, (Fend m + Iblock m) ≤ Cd05 * (4 * Ctriv + Cmont) * L ^ 2 := by
    have hnn_all : ∀ m : ℕ, m ≤ Lmax → 0 ≤ Fend m ∧ 0 ≤ Iblock m := by
      intro m _
      refine ⟨div_nonneg (Fset_nonneg x _) (by positivity), ?_⟩
      exact setIntegral_nonneg measurableSet_Icc fun t _ =>
        div_nonneg (Fset_nonneg x _) (sq_nonneg t)
    have hlo_all : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) →
        Fend m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 ∧
        Iblock m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro m hm _
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) →
          F t ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by
        intro t ht1 ht2
        have ht_ge1 : (1 : ℝ) ≤ t := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ht1
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        have hb := hTriv x t (Γ.filter (fun y => y ≤ t)) ht_ge1 hfull_t
        have hlog_le : Real.log (2 * t) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          have h2t : 2 * t ≤ (2 : ℝ) ^ (m + 2) := by
            rw [pow_succ]; linarith
          have hl2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc
            Real.log (2 * t) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
              Real.log_le_log (by positivity) h2t
            _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
            _ ≤ ((m + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (by positivity)
            _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
          linarith [show (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 = 4 * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
        calc
          F t ≤ Ctriv * t * (Real.log (2 * t)) ^ 2 := hb
          _ ≤ Ctriv * t * (4 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by ring
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        exact h1
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / t := by field_simp [htpos.ne']
            _ ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hhi_all : ∀ m : ℕ, m ≤ Lmax → x ≤ (2 : ℝ) ^ m →
        Fend m ≤ Cmont * L ∧ Iblock m ≤ Cmont * L := by
      intro m hm hxm
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) → F t ≤ Cmont * t * L := by
        intro t ht1 ht2
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        exact hMont x t (by linarith) (hxm.trans ht1) (by linarith [sq_nonneg x]) _ hfull_t
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        linarith
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := Cmont * L / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (Cmont * t * L) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = Cmont * L / t := by field_simp [htpos.ne']
            _ ≤ Cmont * L / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = Cmont * L := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hd := hD05 x (4 * Ctriv) Cmont Fend Iblock (by linarith) (by positivity) hCmont.le
      hnn_all hlo_all hhi_all
    convert hd using 1
  -- Part B: Middle block endpoints E via dyadic layer-cake + hCount
  have hE_mid : ∑ j ∈ Mmid, Fend j ≤ Cmid * L ^ 2 := by
    obtain ⟨Γc, hΓc, hBcnt⟩ := hCnt x hx
    let R : ℕ → ℝ := fun j => F ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * L)
    have hR_eq_cnt : ∀ j ∈ Mmid,
        R j = Fset x (Γc.filter (fun y => y ≤ (2 : ℝ) ^ j)) / ((2 : ℝ) ^ j * L) := by
      intro j hj
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      dsimp only [R, F]
      rw [full_filter_eq hΓ hΓc (by nlinarith [h2j_lt]) h2j_lt.le]
    have hB_le : ∀ u : ℝ, 1 ≤ u →
        ((Mmid.filter (fun j => u < R j)).card : ℝ) ≤
          Ccnt * (L / u ^ 2 + Real.sqrt (L / u)) := by
      intro u hu
      have hflt : Mmid.filter (fun j => u < R j) =
          Mmid.filter (fun j => u < Fset x (Γc.filter (fun y => y ≤ (2 : ℝ) ^ j)) / ((2 : ℝ) ^ j * L)) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hgt⟩; exact ⟨hj, (hR_eq_cnt j hj) ▸ hgt⟩
        · rintro ⟨hj, hgt⟩; exact ⟨hj, (hR_eq_cnt j hj).symm ▸ hgt⟩
      rw [hflt]
      exact hBcnt u hu
    have hR_le_top : ∀ j ∈ Mmid, 0 ≤ R j ∧ R j ≤ Ctop * L := by
      intro j hj
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      refine ⟨div_nonneg (Fset_nonneg x _) (by positivity), ?_⟩
      have hfull_j := full_filter_full hΓ (by nlinarith [h2j_lt] : (2 : ℝ) ^ j ≤ 4 * x ^ 2)
      have hb := hTriv x ((2 : ℝ) ^ j) (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) h2j_ge1 hfull_j
      have hlog2 : Real.log (2 * (2 : ℝ) ^ j) ≤ 2 * L := by
        have h1 : 2 * (2 : ℝ) ^ j ≤ x ^ 2 := by nlinarith
        calc
          Real.log (2 * (2 : ℝ) ^ j) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
      have hsq : (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤ 4 * L ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2 2
        linarith [show (2 * L) ^ 2 = 4 * L ^ 2 by ring]
      dsimp only [R]
      rw [div_le_iff₀ (by positivity)]
      calc
        F ((2 : ℝ) ^ j) ≤ Ctriv * (2 : ℝ) ^ j * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 := hb
        _ ≤ Ctriv * (2 : ℝ) ^ j * (4 * L ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 * Ctriv) * L * ((2 : ℝ) ^ j * L) := by ring
        _ ≤ Ctop * L * ((2 : ℝ) ^ j * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtop_ge4 hL_pos.le) (by positivity)
    let K : ℕ := ⌊Real.logb 2 (Ctop * L)⌋₊ + 1
    have hCL_ge1 : 1 ≤ Ctop * L := by nlinarith
    have h2K_ge : Ctop * L ≤ (2 : ℝ) ^ K := by
      have hlt : Real.logb 2 (Ctop * L) < (K : ℝ) := by
        dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hlt.le
      rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    have h2K_le : (2 : ℝ) ^ K ≤ 2 * Ctop * L := by
      dsimp only [K]
      rw [pow_succ]
      have h1 := two_pow_le_of_le_floor_logb hCL_ge1 le_rfl
      linarith
    have hMmid_card : (Mmid.card : ℝ) ≤ 3 * L := by
      have hsub : Mmid ⊆ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := Finset.filter_subset _ _
      have hc : (Mmid.card : ℝ) ≤ (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
        have h := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        exact_mod_cast h
      have hlogb : Real.logb 2 x ≤ 2 * L := by
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith
      have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x :=
        Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
      linarith
    have hsum_R : ∑ j ∈ Mmid, R j ≤ Cmid * L := by
      have hpt_lc : ∀ j ∈ Mmid,
          R j ≤ 1 + ∑ m ∈ Finset.range K, if (2 : ℝ) ^ m < R j then (2 : ℝ) ^ (m + 1) else 0 := by
        intro j hj
        obtain ⟨hr0, hr1⟩ := hR_le_top j hj
        exact dyadic_layer_cake hr0 (hr1.trans h2K_ge)
      have hswap :
          (∑ j ∈ Mmid, ∑ m ∈ Finset.range K, if (2 : ℝ) ^ m < R j then (2 : ℝ) ^ (m + 1) else 0) =
          ∑ m ∈ Finset.range K,
            (2 : ℝ) ^ (m + 1) * ((Mmid.filter (fun j => (2 : ℝ) ^ m < R j)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum1 : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * (L / ((2 : ℝ) ^ m) ^ 2) ≤ 4 * L := by
        have heq : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * (L / ((2 : ℝ) ^ m) ^ 2) =
            (2 * L) * ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          rw [pow_succ, one_div_pow]
          field_simp [h2m]
        rw [heq]
        nlinarith [geom_half_sum_le K]
      have hsum2 : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * Real.sqrt (L / (2 : ℝ) ^ m) ≤
          8 * Real.sqrt (2 * Ctop) * L := by
        have heq : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * Real.sqrt (L / (2 : ℝ) ^ m) =
            (2 * Real.sqrt L) * ∑ m ∈ Finset.range K, (Real.sqrt 2) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Real.sqrt_div hL_pos.le, sqrt_two_pow m]
          have hsq_sq : (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m = (2 : ℝ) ^ m := by
            rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
          have hsq_ne : (Real.sqrt 2) ^ m ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [hsq_ne]
          rw [sq, hsq_sq]
        rw [heq]
        have hsqK : Real.sqrt ((2 : ℝ) ^ K) ≤ Real.sqrt (2 * Ctop) * Real.sqrt L := by
          rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Ctop)]
          exact Real.sqrt_le_sqrt h2K_le
        calc
          (2 * Real.sqrt L) * ∑ m ∈ Finset.range K, (Real.sqrt 2) ^ m
            ≤ (2 * Real.sqrt L) * (4 * Real.sqrt ((2 : ℝ) ^ K)) :=
              mul_le_mul_of_nonneg_left (geom_sqrt2_sum_le K) (by positivity)
          _ ≤ (2 * Real.sqrt L) * (4 * (Real.sqrt (2 * Ctop) * Real.sqrt L)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsqK (by norm_num)) (by positivity)
          _ = 8 * Real.sqrt (2 * Ctop) * (Real.sqrt L * Real.sqrt L) := by ring
          _ = 8 * Real.sqrt (2 * Ctop) * L := by rw [Real.mul_self_sqrt hL_pos.le]
      calc
        ∑ j ∈ Mmid, R j
          ≤ ∑ j ∈ Mmid, (1 + ∑ m ∈ Finset.range K, if (2 : ℝ) ^ m < R j then (2 : ℝ) ^ (m + 1) else 0) :=
            Finset.sum_le_sum hpt_lc
        _ = (Mmid.card : ℝ) + ∑ m ∈ Finset.range K,
              (2 : ℝ) ^ (m + 1) * ((Mmid.filter (fun j => (2 : ℝ) ^ m < R j)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hswap]
        _ ≤ 3 * L + ∑ m ∈ Finset.range K,
              (2 : ℝ) ^ (m + 1) * (Ccnt * (L / ((2 : ℝ) ^ m) ^ 2 + Real.sqrt (L / (2 : ℝ) ^ m))) := by
            refine add_le_add hMmid_card (Finset.sum_le_sum fun m _ => ?_)
            exact mul_le_mul_of_nonneg_left
              (hB_le ((2 : ℝ) ^ m) (one_le_pow₀ (by norm_num))) (by positivity)
        _ = 3 * L + Ccnt * ((∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * (L / ((2 : ℝ) ^ m) ^ 2)) +
              ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + 1) * Real.sqrt (L / (2 : ℝ) ^ m)) := by
            congr 1
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 3 * L + Ccnt * (4 * L + 8 * Real.sqrt (2 * Ctop) * L) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hCcnt.le)
        _ = Cmid * L := by dsimp only [Cmid]; ring
    have hE_eq : ∑ j ∈ Mmid, Fend j = L * ∑ j ∈ Mmid, R j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Fend, R]
      field_simp [hL_pos.ne']
    rw [hE_eq]
    calc
      L * ∑ j ∈ Mmid, R j ≤ L * (Cmid * L) := mul_le_mul_of_nonneg_left hsum_R hL_pos.le
      _ = Cmid * L ^ 2 := by ring
  -- Part C: Middle block integrals I via Pc01
  have hI_mid : ∑ j ∈ Mmid, Iblock j ≤ (Cmid + Cp1) * L ^ 2 := by
    obtain ⟨Γ1, hΓ1, _, _, hI_le⟩ := hPc01 x hx
    have hE_eq : ∑ j ∈ Mmid, Fset x (Γ1.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j =
        ∑ j ∈ Mmid, Fend j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      dsimp only [Fend, F]
      rw [full_filter_eq hΓ1 hΓ (by linarith) (by nlinarith)]
    have hI_eq : ∑ j ∈ Mmid,
        (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          Fset x (Γ1.filter (fun y => y ≤ t)) / t ^ 2) =
        ∑ j ∈ Mmid, Iblock j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ 2 * x := by rw [pow_succ]; linarith
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [F]
      rw [full_filter_eq hΓ1 hΓ (ht.2.trans h2j1) (ht.2.trans (by nlinarith))]
    have hI_pc : ∑ j ∈ Mmid, Iblock j ≤ (∑ j ∈ Mmid, Fend j) + Cp1 * L ^ 2 := by
      rw [← hI_eq, ← hE_eq]
      exact hI_le
    linarith [hE_mid]
  -- Combine outer and middle
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Lmax + 1)) pOuter, hcomp_eq]
  have hMid_sum : ∑ j ∈ Mmid, (Fend j + Iblock j) =
      (∑ j ∈ Mmid, Fend j) + ∑ j ∈ Mmid, Iblock j := Finset.sum_add_distrib
  rw [hMid_sum]
  dsimp only [Ctot]
  linarith

lemma pc04_part2 (hRH : RiemannHypothesis) {C0 : ℝ} (hC0 : 0 < C0)
    (hP1 : ∀ x : ℝ, 16 ≤ x → ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
      let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
        (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
      (∑ m ∈ M, (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m +
        ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
          Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)) ≤
        C0 * (Real.log x) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨hFull, hIntD02, Cd, hCd, hD02⟩ := d02d_clean hRH
  obtain ⟨Ctriv, hCtriv, hTriv⟩ := F_trivial_upper hRH
  have hA_large : ∀ x : ℝ, 16 ≤ x → AFn x ≤ C0 * (Real.log x) ^ 2 := by
    intro x hx
    obtain ⟨Γ, hΓ⟩ := hFull (4 * x ^ 2) (by positivity)
    have hb := hP1 x hx Γ hΓ
    dsimp only at hb
    have hM_eq : (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
        (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) = levelsFn x := by
      unfold levelsFn
      exact Finset.filter_true_of_mem fun m hm =>
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [hM_eq] at hb
    have heq : AFn x = ∑ m ∈ levelsFn x,
        (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) := by
      unfold AFn
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 :=
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by rw [pow_succ]; linarith
      have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      have h1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m =
          Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m := by
        rw [F_finsum_eq_Fset hΓ (by linarith [sq_nonneg x])]
      have h2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) =
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 := by
        rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [F_finsum_eq_Fset hΓ (ht.2.trans h2m1_le)]
      rw [h1, h2]
    rw [heq]
    exact hb
  -- Uniform constant bound on AFn x for 2 ≤ x ≤ 32 using F_trivial_upper
  let U0 : ℝ := 4 * (32 : ℝ) ^ 2
  let M0 : ℝ := Ctriv * U0 * (Real.log (2 * U0)) ^ 2
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0, U0]; positivity
  let K0 : ℕ := ⌊Real.logb 2 (2 * (32 : ℝ) ^ 2)⌋₊ + 1
  let B0 : ℝ := 2 * (K0 : ℝ) * M0
  have hB0_nn : 0 ≤ B0 := by positivity
  have hA_small : ∀ x : ℝ, 2 ≤ x → x ≤ 32 → AFn x ≤ B0 := by
    intro x hx2 hx32
    obtain ⟨Γ, hΓ⟩ := hFull U0 (by dsimp only [U0]; norm_num)
    have hF_le_M0 : ∀ t : ℝ, 1 ≤ t → t ≤ U0 → F_finsum x t ≤ M0 := by
      intro t ht1 htU
      rw [F_finsum_eq_Fset hΓ htU]
      have hb := hTriv x t (Γ.filter (fun y => y ≤ t)) ht1 (full_filter_full hΓ htU)
      have hlog : Real.log (2 * t) ≤ Real.log (2 * U0) :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq : (Real.log (2 * t)) ^ 2 ≤ (Real.log (2 * U0)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      dsimp only [M0]
      exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left htU hCtriv.le) hsq (sq_nonneg _) (by positivity))
    have hsub_lev : levelsFn x ⊆ Finset.range K0 := by
      unfold levelsFn
      refine Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have hterm_le : ∀ m ∈ levelsFn x,
        F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
          (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ 2 * M0 := by
      intro m hm
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 :=
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ U0 := by
        rw [pow_succ]; dsimp only [U0]; nlinarith
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      have hF1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤ M0 :=
        (div_le_div_of_nonneg_right (hF_le_M0 ((2 : ℝ) ^ m) h2m_ge1 (hle2.trans h2m1_le))
          (by positivity)).trans (div_le_self hM0_nn h2m_ge1)
      have hF2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ M0 := by
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            F_finsum x t / t ^ 2 ≤ M0 / ((2 : ℝ) ^ m) ^ 2 := by
          intro t ht
          have ht1 : 1 ≤ t := h2m_ge1.trans ht.1
          have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
          exact (div_le_div_of_nonneg_right (hF_le_M0 t ht1 (ht.2.trans h2m1_le)) (sq_nonneg t)).trans
            (div_le_div_of_nonneg_left hM0_nn (by positivity) hsq)
        have hmono := intervalIntegral.integral_mono_on hle2 (hIntD02 x hx2 m hm)
          intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hval : ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * (M0 / ((2 : ℝ) ^ m) ^ 2) =
            M0 / (2 : ℝ) ^ m := by
          have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
          rw [pow_succ]; field_simp [hne]; ring
        rw [hval] at hmono
        exact hmono.trans (div_le_self hM0_nn h2m_ge1)
      linarith
    calc
      AFn x ≤ ∑ _m ∈ levelsFn x, (2 * M0) := Finset.sum_le_sum hterm_le
      _ = ((levelsFn x).card : ℝ) * (2 * M0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K0 : ℝ) * (2 * M0) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hsub_lev).trans_eq (Finset.card_range K0)
      _ = B0 := by dsimp only [B0]; ring
  refine ⟨Cd * (1 + 16 * C0 + 128 * B0), by positivity, fun N hN2 => ?_⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := hlog2.trans (Real.log_le_log zero_lt_two hN2r)
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hNr_pos.ne']
    linarith [Real.log_le_log zero_lt_two hN2r]
  have hS_eq : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1) :=
    Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
  rw [hS_eq]
  let Xr : ℕ → ℝ := fun r => (N : ℝ) / (2 : ℝ) ^ r
  let Rall := (Finset.range N).filter (fun r => 2 ≤ Xr r)
  let Rbig := Rall.filter (fun r => 16 ≤ Xr r)
  let Rsm := Rall.filter (fun r => ¬ (16 ≤ Xr r))
  have hsum_big : (∑ r ∈ Rbig, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤
      16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hterm : ∀ r ∈ Rbig,
        Xr r * (AFn (Xr r) + AFn (2 * Xr r)) ≤ Xr r * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := by
      intro r hr
      have hge16 : 16 ≤ Xr r := (Finset.mem_filter.mp hr).2
      have hXr_pos : 0 < Xr r := by linarith
      have hXr_leN : Xr r ≤ (N : ℝ) := by
        dsimp only [Xr]; exact div_le_self hNr_pos.le (one_le_pow₀ (by norm_num))
      have hlog1 : Real.log (Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log hXr_pos (by linarith)).trans hlog2N
      have hlog2r : Real.log (2 * Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log (by linarith) (by linarith)).trans hlog2N
      have hsq1 : (Real.log (Xr r)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 2
        linarith [show (2 * Real.log (N : ℝ)) ^ 2 = 4 * (Real.log (N : ℝ)) ^ 2 by ring]
      have hsq2 : (Real.log (2 * Xr r)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2r 2
        linarith [show (2 * Real.log (N : ℝ)) ^ 2 = 4 * (Real.log (N : ℝ)) ^ 2 by ring]
      have h1 := hA_large (Xr r) hge16
      have h2 := hA_large (2 * Xr r) (by linarith)
      exact mul_le_mul_of_nonneg_left (by nlinarith) hXr_pos.le
    have hsum_Xr : (∑ r ∈ Rbig, Xr r) ≤ 2 * (N : ℝ) := by
      have hsub : Rbig ⊆ Finset.range N := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        ∑ r ∈ Rbig, Xr r ≤ ∑ r ∈ Finset.range N, Xr r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [Xr]; positivity
        _ = (N : ℝ) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by
              dsimp only [Xr]; rw [one_div_pow, one_div, div_eq_mul_inv]
        _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le N) hNr_pos.le
        _ = 2 * (N : ℝ) := by ring
    calc
      ∑ r ∈ Rbig, Xr r * (AFn (Xr r) + AFn (2 * Xr r))
        ≤ ∑ r ∈ Rbig, Xr r * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rbig, Xr r) * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := (Finset.sum_mul ..).symm
      _ ≤ (2 * (N : ℝ)) * (8 * C0 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_Xr (by positivity)
      _ = 16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum_sm : (∑ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤ 64 * B0 := by
    have hterm : ∀ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r)) ≤ Xr r * (2 * B0) := by
      intro r hr
      obtain ⟨hrAll, hnot⟩ := Finset.mem_filter.mp hr
      have hge2 : 2 ≤ Xr r := (Finset.mem_filter.mp hrAll).2
      have hlt16 : Xr r < 16 := lt_of_not_ge hnot
      have h1 := hA_small (Xr r) hge2 (by linarith)
      have h2 := hA_small (2 * Xr r) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hRsm_eq : Rsm = (Finset.range N).filter (fun r => 2 ≤ Xr r ∧ Xr r < 16) := by
      ext r
      simp only [Rsm, Rall, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, lt_of_not_ge h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, not_le_of_gt h3⟩
    calc
      ∑ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r))
        ≤ ∑ r ∈ Rsm, Xr r * (2 * B0) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rsm, Xr r) * (2 * B0) := (Finset.sum_mul ..).symm
      _ ≤ (2 * 16) * (2 * B0) := by
          rw [hRsm_eq]
          exact mul_le_mul_of_nonneg_right (dyadic_small_sum_le N 16 (by norm_num)) (by positivity)
      _ = 64 * B0 := by ring
  have hsum_all : (∑ r ∈ Rall, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤
      16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + 64 * B0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Rall (fun r => 16 ≤ Xr r)]
    linarith
  have h64 : 64 * B0 ≤ 128 * B0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h1 : (1 / 2 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hD := hD02 N hN2
  calc
    |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)|
      ≤ Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
          ∑ r ∈ Rall, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) := hD
    _ ≤ Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
          (16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            128 * B0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCd.le
    _ = Cd * (1 + 16 * C0 + 128 * B0) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

end

end Conjectures.TriangleLogSaving.Pc04Aux

theorem Conjectures.TriangleLogSaving.Pc04 : ((
  RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
    ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
  ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
  let F : ℝ → ℝ := fun t =>
    let S := Γ.filter (fun y => y ≤ t)
    ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
      (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
  let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
  let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
  ∀ u : ℝ, 1 ≤ u →
   let B := M.filter (fun j => u < R j)
   (B.card:ℝ) ≤ C*(Real.log x / u^2 + Real.sqrt (Real.log x / u))
) →
(
  (
    RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
        ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
          let F : ℝ → ℝ := fun t =>
            let S := Γ.filter (fun y => y ≤ t)
            ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
              (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
          let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
            (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
          (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
            ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤
            C * (Real.log x) ^ 2
  ) ∧
  (
    RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  intro hCount
  refine ⟨fun hRH => Conjectures.TriangleLogSaving.Pc04Aux.pc04_part1 hCount hRH, fun hRH => ?_⟩
  obtain ⟨C0, hC0, hP1⟩ := Conjectures.TriangleLogSaving.Pc04Aux.pc04_part1 hCount hRH
  exact Conjectures.TriangleLogSaving.Pc04Aux.pc04_part2 hRH hC0 hP1
