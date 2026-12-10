import Mathlib


/- Adapted from lixiang90, AnalyticNumberTheory (Apache-2.0). -/
noncomputable section
open Finset Filter Asymptotics
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius Topology
namespace Mertens1874TotientSummatoryAsymptoticProof


theorem LSeries_moebius_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  exact eq_inv_of_mul_eq_one_right hmul


theorem LSeries_moebius_eq_one_div_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ)) s = 1 / riemannZeta s := by
  rw [LSeries_moebius_eq_inv_riemannZeta hs, one_div]


theorem sum_inv_eq_harmonic (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ = (harmonic ⌊x⌋₊ : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
theorem sum_inv_le_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ ≤ 1 + Real.log x := by
  rw [sum_inv_eq_harmonic]
  exact harmonic_floor_le_one_add_log x hx

def totientAF : ArithmeticFunction ℕ where
  toFun := Nat.totient
  map_zero' := Nat.totient_zero


@[simp]
theorem totientAF_apply (n : ℕ) : totientAF n = n.totient := rfl

theorem zeta_mul_totientAF_eq_id : ζ * totientAF = ArithmeticFunction.id := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.zeta_mul_apply]
    simp [Nat.sum_totient n]

def partialSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x : ℝ) : R :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n


theorem nat_floor_div_nat {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hiff : ∀ k : ℕ, k ≤ ⌊x / (d : ℝ)⌋₊ ↔ k ≤ ⌊x⌋₊ / d := fun k => by
    rw [Nat.le_floor_iff (div_nonneg hx hd0.le), le_div_iff₀ hd0, ← Nat.cast_mul,
      ← Nat.le_floor_iff hx, Nat.le_div_iff_mul_le hd]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma sum_Icc_convolution_eq_sum_S {R : Type*} [Semiring R] (f g : ℕ → R) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (LSeries.convolution f g) n =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        f p.1 * g p.2 := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [LSeries.convolution_def]
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨d, m⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨hdm, _⟩
    have hd0 : 1 ≤ d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdm ▸ hn0))
    have hm0 : 1 ≤ m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdm ▸ hn0))
    refine ⟨⟨⟨⟨hd0, ?_⟩, ⟨hm0, ?_⟩⟩, ?_⟩, hdm⟩
    · exact (Nat.le_mul_of_pos_right d hm0).trans (hdm ▸ hnN)
    · exact (Nat.le_mul_of_pos_left m hd0).trans (hdm ▸ hnN)
    · exact hdm ▸ hnN
  · rintro ⟨_, hdm⟩
    exact ⟨hdm, hn0⟩


theorem sum_Icc_convolution_eq_sum_sum_div {R : Type*} [Semiring R] (f g : ℕ → R) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (LSeries.convolution f g) n =
      ∑ d ∈ Finset.Icc 1 N, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m := by
  rw [sum_Icc_convolution_eq_sum_S]
  have hsigma :
      ∑ d ∈ Finset.Icc 1 N, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)), f p.1 * g p.2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' (Finset.Icc 1 N) (fun d => Finset.Icc 1 (N / d))
      (fun d m => f d * g m)
  rw [hsigma]
  symm
  refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hmul : d * m ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hp.1.1, (Nat.le_mul_of_pos_right d hp.2.1).trans hmul⟩,
      ⟨hp.2.1, (Nat.le_mul_of_pos_left m hp.1.1).trans hmul⟩⟩, hmul⟩
  · rintro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ h
    cases h
    rfl
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨⟨d, m⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨hp.1.1, hp.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1).mpr ?_⟩
    simpa only [mul_comm] using hp.2


theorem partialSum_convolution_eq_sum {R : Type*} [Semiring R] (f g : ℕ → R) (x : ℝ) :
    partialSum (LSeries.convolution f g) x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d * partialSum g (x / d) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [partialSum, sum_Icc_convolution_eq_sum_sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [partialSum, nat_floor_div_nat hx (Finset.mem_Icc.mp hd).1]
  · simp [partialSum, Nat.floor_of_nonpos hx.le]


theorem summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable


theorem tsum_one_div_sq : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 :=
  hasSum_zeta_two.tsum_eq


theorem summable_moebius_div_sq : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) := by
  refine summable_one_div_sq.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using hmu


theorem tsum_moebius_div_sq : ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hL := LSeries_moebius_eq_one_div_riemannZeta hs
  rw [riemannZeta_two] at hL
  have htsum_eq : LSeries (fun n : ℕ => (μ n : ℂ)) 2 = ((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
      push_cast
      rfl
  have hdiv : (1 : ℂ) / ((Real.pi : ℂ) ^ 2 / 6) = (((6 / Real.pi ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [htsum_eq, hdiv] at hL
  exact Complex.ofReal_inj.mp hL


theorem tail_sum_one_div_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k => by
    dsimp only [g]
    have hk0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (k + N)
    exact sub_nonneg.mpr (inv_anti₀ hk0 hle)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k =
      (N : ℝ)⁻¹ - ((K + N : ℕ) : ℝ)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [g]
      have hcast : ((K + 1 + N : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast]
      ring
  have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, g k) atTop (𝓝 (N : ℝ)⁻¹) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_add_atTop_nat N
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hg_hasSum : HasSum g (N : ℝ)⁻¹ :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (N : ℝ)⁻¹).mpr htend
  have htail_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ ∑' k : ℕ, g k := by
        refine htail_sum.tsum_le_tsum (fun k => ?_) hg_hasSum.summable
        have hm0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
        have hm1 : (0 : ℝ) < (k + N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((k + (N + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hsub : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        dsimp only [g]
        have hg_eq : ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ =
            1 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
          field_simp [hm0.ne', hm1.ne']
          linarith
        rw [hg_eq]
        refine one_div_le_one_div_of_le (mul_pos hm0 hm1) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hm1.le
    _ = (N : ℝ)⁻¹ := hg_hasSum.tsum_eq


theorem abs_sum_Icc_div_sq_sub_tsum_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (hs : Summable (fun n : ℕ => c n / (n : ℝ) ^ 2)) {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2| ≤ (N : ℝ)⁻¹ := by
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hrange : ∑ d ∈ Finset.range (N + 1), c d / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 := by
    have h0 : c 0 / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N),
      Finset.sum_insert (by simp), zero_add, h0, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hrange] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2 =
      -∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable (fun k : ℕ => c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr hs
  have htail1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc |∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2|
      ≤ ∑' k : ℕ, ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine htail_sum.norm.tsum_le_tsum (fun k => ?_) htail1
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((k + (N + 1) : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right (hc _) (sq_nonneg _)
    _ ≤ (N : ℝ)⁻¹ := tail_sum_one_div_sq_le hN


theorem abs_sum_Icc_one_div_sq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 - Real.pi ^ 2 / 6| ≤ (N : ℝ)⁻¹ := by
  rw [← tsum_one_div_sq]
  exact abs_sum_Icc_div_sq_sub_tsum_le (fun _ => by norm_num) summable_one_div_sq hN


theorem abs_sum_Icc_moebius_div_sq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| ≤ (N : ℝ)⁻¹ := by
  rw [← tsum_moebius_div_sq]
  refine abs_sum_Icc_div_sq_sub_tsum_le (fun n => ?_) summable_moebius_div_sq hN
  have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using hmu


theorem inv_floor_le_two_div {x : ℝ} (hx : 1 ≤ x) : ((⌊x⌋₊ : ℝ))⁻¹ ≤ 2 / x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hfloor_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr h1
  have hlt : x < 2 * (⌊x⌋₊ : ℝ) := by
    have h1r : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr h1
    linarith [Nat.lt_floor_add_one x]
  rw [inv_eq_one_div, div_le_div_iff₀ hfloor_pos hx0]
  linarith

private lemma sum_Icc_one_natCast (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (m : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih]
    push_cast
    ring

private lemma abs_floor_triangle_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |(⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) / 2 - t ^ 2 / 2| ≤ t / 2 + 1 / 2 := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [Nat.floor_eq_zero.mpr ht1]
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_sub, abs_neg]
    have hsq : t ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    linarith
  · have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have hlt : t - 1 < (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
    have h0 : 0 ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg _
    have htm1 : 0 ≤ t - 1 := sub_nonneg.mpr ht1
    have hup : (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) / 2 ≤ t ^ 2 / 2 + t / 2 := by
      have hmul : (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) ≤ t * (t + 1) :=
        mul_le_mul hle (by linarith) (by positivity) ht
      linarith
    have hlo : t ^ 2 / 2 - t / 2 ≤ (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) / 2 := by
      have hmul : (t - 1) * t ≤ (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) :=
        mul_le_mul hlt.le (by linarith) ht (by positivity)
      linarith
    rw [abs_le]
    constructor <;> linarith

private lemma abs_weighted_triangle_sum_sub_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (hs : Summable (fun n : ℕ => c n / (n : ℝ) ^ 2)) {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, c d * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2) -
        (x ^ 2 / 2) * (∑' n : ℕ, c n / (n : ℝ) ^ 2)| ≤ x * Real.log x / 2 + 2 * x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  let N := ⌊x⌋₊
  let S1 := ∑ d ∈ Finset.Icc 1 N, c d * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2)
  let S2 := (x ^ 2 / 2) * ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2
  let S3 := (x ^ 2 / 2) * ∑' n : ℕ, c n / (n : ℝ) ^ 2
  have h12 : |S1 - S2| ≤ x * Real.log x / 2 + x := by
    have hdiff : S1 - S2 =
        ∑ d ∈ Finset.Icc 1 N,
          c d * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2 - x ^ 2 / (2 * (d : ℝ) ^ 2)) := by
      dsimp only [S1, S2]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hdiff]
    calc |∑ d ∈ Finset.Icc 1 N,
            c d * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2 - x ^ 2 / (2 * (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Finset.Icc 1 N,
            |c d * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2 - x ^ 2 / (2 * (d : ℝ) ^ 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (x / (2 * (d : ℝ)) + 1 / 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [abs_mul]
          have htri := abs_floor_triangle_sub_le (div_nonneg hx0.le hd0.le)
          have hsq_eq : (x / d) ^ 2 / 2 = x ^ 2 / (2 * (d : ℝ) ^ 2) := by ring
          have hdiv_eq : (x / d) / 2 + 1 / 2 = x / (2 * (d : ℝ)) + 1 / 2 := by ring
          rw [hsq_eq, hdiv_eq] at htri
          calc |c d| * |(⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2 - x ^ 2 / (2 * (d : ℝ) ^ 2)|
              ≤ 1 * (x / (2 * (d : ℝ)) + 1 / 2) :=
                mul_le_mul (hc d) htri (abs_nonneg _) zero_le_one
            _ = x / (2 * (d : ℝ)) + 1 / 2 := one_mul _
      _ = (x / 2) * (∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹) + (N : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun d _ => ?_
            ring
          · ring
      _ ≤ (x / 2) * (1 + Real.log x) + x / 2 := by
          gcongr
          · exact sum_inv_le_one_add_log hx
          · exact Nat.floor_le hx0.le
      _ = x * Real.log x / 2 + x := by ring
  have h23 : |S2 - S3| ≤ x := by
    dsimp only [S2, S3]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have htail := abs_sum_Icc_div_sq_sub_tsum_le hc hs hN1
    have hinv := inv_floor_le_two_div hx
    calc (x ^ 2 / 2) * |∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2|
        ≤ (x ^ 2 / 2) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (x ^ 2 / 2) * (2 / x) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = x := by field_simp [hx0.ne']
  calc |S1 - S3|
      = |(S1 - S2) + (S2 - S3)| := by ring_nf
    _ ≤ |S1 - S2| + |S2 - S3| := abs_add_le _ _
    _ ≤ (x * Real.log x / 2 + x) + x := add_le_add h12 h23
    _ = x * Real.log x / 2 + 2 * x := by ring

theorem moebius_mul_id_eq_totient :
    (μ : ArithmeticFunction ℤ) * (ArithmeticFunction.id : ArithmeticFunction ℤ) =
      (totientAF : ArithmeticFunction ℤ) := by
  have hzeta : (ζ : ArithmeticFunction ℤ) * (totientAF : ArithmeticFunction ℤ) =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    rw [← ArithmeticFunction.natCoe_mul, zeta_mul_totientAF_eq_id]
  calc (μ : ArithmeticFunction ℤ) * (ArithmeticFunction.id : ArithmeticFunction ℤ)
      = (μ : ArithmeticFunction ℤ) *
          ((ζ : ArithmeticFunction ℤ) * (totientAF : ArithmeticFunction ℤ)) := by rw [← hzeta]
    _ = ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) *
          (totientAF : ArithmeticFunction ℤ) := (mul_assoc _ _ _).symm
    _ = 1 * (totientAF : ArithmeticFunction ℤ) := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
    _ = (totientAF : ArithmeticFunction ℤ) := one_mul _


theorem totient_eq_sum_moebius_mul_div (n : ℕ) :
    (n.totient : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) * (p.2 : ℝ) := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) moebius_mul_id_eq_totient
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, totientAF_apply,
    ArithmeticFunction.id_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  exact h.symm


theorem totient_eq_sum_divisors_moebius_mul_div (n : ℕ) :
    (n.totient : ℝ) = ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  rw [totient_eq_sum_moebius_mul_div, ← Nat.map_div_right_divisors, Finset.sum_map]
  rfl


def totientSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ)


theorem totientSum_eq_partialSum_conv (x : ℝ) :
    totientSum x = partialSum (LSeries.convolution (fun n : ℕ => (μ n : ℝ)) (fun n : ℕ => (n : ℝ))) x := by
  rw [totientSum, partialSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [totient_eq_sum_moebius_mul_div, LSeries.convolution_def]


theorem totientSum_eq_sum_moebius_mul_triangle (x : ℝ) :
    totientSum x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ d : ℝ) * ((⌊x / d⌋₊ : ℝ) * ((⌊x / d⌋₊ : ℝ) + 1) / 2) := by
  rw [totientSum_eq_partialSum_conv, partialSum_convolution_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [partialSum, sum_Icc_one_natCast]


def totientError (x : ℝ) : ℝ :=
  totientSum x - 3 / Real.pi ^ 2 * x ^ 2


theorem abs_totientError_le {x : ℝ} (hx : 1 ≤ x) :
    |totientError x| ≤ x * Real.log x / 2 + 2 * x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmain : (x ^ 2 / 2) * ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 3 / Real.pi ^ 2 * x ^ 2 := by
    rw [tsum_moebius_div_sq]
    field_simp [hpi]
    ring
  rw [totientError, totientSum_eq_sum_moebius_mul_triangle, ← hmain]
  refine abs_weighted_triangle_sum_sub_le (c := fun n => (μ n : ℝ)) (fun n => ?_)
    summable_moebius_div_sq hx
  have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using hmu


end Mertens1874TotientSummatoryAsymptoticProof

open Mertens1874TotientSummatoryAsymptoticProof

theorem Conjectures.Goldbach.Mertens1874TotientSummatoryAsymptotic : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N →
    |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => (Nat.totient n : ℝ))) -
      (3 / ((Real.pi) ^ 2)) * ((N : ℝ) ^ 2)| ≤
      C * (N : ℝ) * Real.log (N : ℝ)) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro N hN
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h := abs_totientError_le (x := (N : ℝ)) (by linarith)
  have hl : (2/3 : ℝ) ≤ Real.log N := by
    have h2 := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
  simp only [totientError, totientSum, Nat.floor_natCast] at h
  exact h.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ (N:ℝ)) (sub_nonneg.mpr hl)])
