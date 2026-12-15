import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattMultSieve

/-!
Layer 3 (Extension 1a): Core infrastructure for `WattProdSieve`:
- `prodCoeff`: 2-variable smooth product coefficient `n = d_s * f * m`
- `coeffSq_prodCoeff_le` & `card_Qset_le`
- `positiveCost_le_periodize`: 20-line universal bound via `periodize_mass` + `packet_diagonal`
- `nonExc_prodCoeff_le` & `weightedExceptionalCost_trivial_le` (handles `holCost`, both `ordinaryCost`s,
  and the bounded-`Q_lev` regime of `weightedExceptionalCost` in one stroke)
- `totientRatioCoeff`, `totient_mul_div_eq_sum`, `kloostermanSum_mul_common`:
  exact `φ(d_s * N) / φ(N)` Möbius expansion and `d_s`-reduction of `kloostermanSum`
- `cost_prodCoeff_unfold`: exact signed Kloosterman unfolding of
  `R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (conj ∘ prodCoeff)` via
  `R13Mass.cuspPoincareSeries_pair_geometric` and `(u, ξ)` change of variables.
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted

/-! ### 1. Product coefficient `prodCoeff`, support, `L²` mass, and `Qset` cardinality -/

/-- Two-variable smooth product coefficient supported on `n = d_s * f * m`. -/
def prodCoeff (d_s : ℕ) (Φ W : ℝ → ℂ) (F _M : ℝ) (n : ℕ) : ℂ :=
  ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊,
    if d_s * f ∣ n then Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) else 0

theorem prodCoeff_eq_zero_of_lt {d_s : ℕ} {Φ W : ℝ → ℂ} {F M : ℝ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    {n : ℕ} (hn : (n : ℝ) < (d_s : ℝ) * F * M / 4) :
    prodCoeff d_s Φ W F M n = 0 := by
  unfold prodCoeff
  refine Finset.sum_eq_zero fun f _ => ?_
  split_ifs with hdiv
  · by_cases hf : (f : ℝ) ∈ Set.Icc (F / 2) (2 * F)
    · by_cases hm : (((n / (d_s * f) : ℕ) : ℝ)) ∈ Set.Icc (M / 2) (2 * M)
      · exfalso
        have hmul_eq : d_s * f * (n / (d_s * f)) = n := Nat.mul_div_cancel' hdiv
        have hcast : (n : ℝ) = (d_s : ℝ) * (f : ℝ) * ((n / (d_s * f) : ℕ) : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hmul_eq.symm
          simpa [Nat.cast_mul, mul_assoc] using this
        have hds_nn : (0 : ℝ) ≤ (d_s : ℝ) := Nat.cast_nonneg d_s
        have hF_nn : 0 ≤ F / 2 := by
          have : F / 2 ≤ 2 * F := hf.1.trans hf.2
          linarith
        have hM_nn : 0 ≤ M / 2 := by
          have : M / 2 ≤ 2 * M := hm.1.trans hm.2
          linarith
        have hprod : (d_s : ℝ) * (F / 2) * (M / 2) ≤ (d_s : ℝ) * (f : ℝ) * ((n / (d_s * f) : ℕ) : ℝ) := by
          gcongr
          · exact hf.1
          · exact hm.1
        linarith
      · rw [hW_supp _ hm, mul_zero]
    · rw [hΦ_supp _ hf, zero_mul]
  · rfl

theorem prodCoeff_eq_zero_of_gt {d_s : ℕ} {Φ W : ℝ → ℂ} {F M : ℝ}
    (hF : 0 < F) (_hM : 0 < M)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    {n : ℕ} (hn : 4 * (d_s : ℝ) * F * M < (n : ℝ)) :
    prodCoeff d_s Φ W F M n = 0 := by
  unfold prodCoeff
  refine Finset.sum_eq_zero fun f _ => ?_
  split_ifs with hdiv
  · by_cases hf : (f : ℝ) ∈ Set.Icc (F / 2) (2 * F)
    · by_cases hm : (((n / (d_s * f) : ℕ) : ℝ)) ∈ Set.Icc (M / 2) (2 * M)
      · exfalso
        have hmul_eq : d_s * f * (n / (d_s * f)) = n := Nat.mul_div_cancel' hdiv
        have hcast : (n : ℝ) = (d_s : ℝ) * (f : ℝ) * ((n / (d_s * f) : ℕ) : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hmul_eq.symm
          simpa [Nat.cast_mul, mul_assoc] using this
        have hprod : (d_s : ℝ) * (f : ℝ) * ((n / (d_s * f) : ℕ) : ℝ) ≤ (d_s : ℝ) * (2 * F) * (2 * M) := by
          gcongr
          · exact hf.2
          · exact hm.2
        linarith
      · rw [hW_supp _ hm, mul_zero]
    · rw [hΦ_supp _ hf, zero_mul]
  · rfl

/-- Collapsing `∑ n ∈ Icc 1 ⌊4 d_s F M⌋₊, prodCoeff d_s Φ W F M n * g n` into the double `(f, m)` sum. -/
theorem sum_prodCoeff_eq {d_s : ℕ} {Φ W : ℝ → ℂ} {F M : ℝ}
    (hd : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M)
    (_hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊, prodCoeff d_s Φ W F M n * g n) =
      ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        Φ (f : ℝ) * W (m : ℝ) * g (d_s * f * m) := by
  have hd_pos : 0 < d_s := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  unfold prodCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf_pos : 0 < f := (Finset.mem_Icc.mp hf).1
  have hflF : (f : ℝ) ≤ 2 * F :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hf).2).trans (Nat.floor_le (by linarith))
  have hdf_pos : 0 < d_s * f := Nat.mul_pos hd_pos hf_pos
  have h_eq :
      (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊,
        (if d_s * f ∣ n then Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) else 0) * g n) =
      ∑ n ∈ (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊).filter (fun n => d_s * f ∣ n),
        Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) * g n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [h_eq]
  set T₁ := (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊).filter (fun n => d_s * f ∣ n)
  set T₂ := (Finset.Icc 1 ⌊2 * M⌋₊).image (fun m => d_s * f * m)
  have hsub : T₂ ⊆ T₁ := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hflM : (m : ℝ) ≤ 2 * M :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdf_pos hm1, Nat.le_floor ?_⟩, ⟨m, rfl⟩⟩
    push_cast
    have : (d_s : ℝ) * (f : ℝ) * (m : ℝ) ≤ (d_s : ℝ) * (2 * F) * (2 * M) := by gcongr
    linarith
  have hsum_sub :
      (∑ n ∈ T₁, Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) * g n) =
      ∑ n ∈ T₂, Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) * g n := by
    symm
    refine Finset.sum_subset hsub fun n hn1 hnot => ?_
    have hdiv := (Finset.mem_filter.mp hn1).2
    have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
    set m := n / (d_s * f)
    have hmul : d_s * f * m = n := Nat.mul_div_cancel' hdiv
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
    have hm_gt : 2 * M < (m : ℝ) := by
      by_contra hle
      push Not at hle
      apply hnot
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, Nat.le_floor hle⟩, hmul⟩
    have hm_out : (m : ℝ) ∉ Set.Icc (M / 2) (2 * M) := fun hmem => not_le_of_gt hm_gt hmem.2
    rw [hW_supp (m : ℝ) hm_out, mul_zero, zero_mul]
  rw [hsum_sub, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hdf_pos hab)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.mul_div_cancel_left m hdf_pos]

/-- `L²` bound on `prodCoeff`: `coeffSq (Icc 1 ⌊4 d_s F M⌋₊) (prodCoeff d_s Φ W F M) ≤ 4 * τ_div * KΦ^2 * KW^2 * F * M`. -/
theorem coeffSq_prodCoeff_le {d_s τ_div : ℕ} {Φ W : ℝ → ℂ} {F M KΦ KW : ℝ}
    (hd : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (_hKΦ : 0 ≤ KΦ) (_hKW : 0 ≤ KW)
    (_hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hΦ_bd : ∀ x, ‖Φ x‖ ≤ KΦ)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hW_bd : ∀ x, ‖W x‖ ≤ KW)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊4 * F * M⌋₊ → m.divisors.card ≤ τ_div) :
    coeffSq (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊) (prodCoeff d_s Φ W F M) ≤
      4 * (τ_div : ℝ) * KΦ ^ 2 * KW ^ 2 * F * M := by
  have hd_pos : 0 < d_s := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  set S := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
  have hper_n (n : ℕ) (hn : n ∈ S) :
      ‖prodCoeff d_s Φ W F M n‖ ^ 2 ≤
        (τ_div : ℝ) * ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          if d_s * f ∣ n then ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 else 0 := by
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ 4 * (d_s : ℝ) * F * M :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    set Df := (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f => d_s * f ∣ n)
    have hsum_eq :
        prodCoeff d_s Φ W F M n = ∑ f ∈ Df, Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ)) := by
      unfold prodCoeff Df; rw [Finset.sum_filter]
    have hrhs_eq :
        (∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          if d_s * f ∣ n then ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 else 0) =
        ∑ f ∈ Df, ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 := by
      unfold Df; rw [Finset.sum_filter]
    rw [hsum_eq, hrhs_eq]
    by_cases hne : Df.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      have hd_dvd : d_s ∣ n := dvd_trans ⟨f₀, rfl⟩ (Finset.mem_filter.mp hf₀).2
      set q := n / d_s
      have hq_mul : d_s * q = n := Nat.mul_div_cancel' hd_dvd
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_mul; omega
      have hq_le : q ≤ ⌊4 * F * M⌋₊ := by
        refine Nat.le_floor ?_
        have hdR : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast hd_pos
        have hcast : (d_s : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hq_mul
        nlinarith
      have hDf_sub : Df ⊆ q.divisors := by
        intro f hf
        have hdiv : d_s * f ∣ d_s * q := by rw [hq_mul]; exact (Finset.mem_filter.mp hf).2
        exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hd_pos).mp hdiv, hq_pos.ne'⟩
      have hcard : (Df.card : ℝ) ≤ (τ_div : ℝ) := by
        exact_mod_cast (Finset.card_le_card hDf_sub).trans (hτ q hq_pos hq_le)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Df (fun _ => (1 : ℝ))
        (fun f => ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  unfold coeffSq
  refine (Finset.sum_le_sum hper_n).trans ?_
  rw [← Finset.mul_sum]
  have hmain_f :
      (∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊,
        ∑ n ∈ S, if d_s * f ∣ n then ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 else 0) ≤
        4 * KΦ ^ 2 * KW ^ 2 * F * M := by
    have hper_f (f : ℕ) (hf : f ∈ Finset.Icc 1 ⌊2 * F⌋₊) :
        (∑ n ∈ S, if d_s * f ∣ n then ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 else 0) ≤
          KΦ ^ 2 * KW ^ 2 * (2 * M) := by
      have hf_pos : 0 < f := (Finset.mem_Icc.mp hf).1
      have hdf_pos : 0 < d_s * f := Nat.mul_pos hd_pos hf_pos
      have hflF : (f : ℝ) ≤ 2 * F :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hf).2).trans (Nat.floor_le (by linarith))
      rw [← Finset.sum_filter]
      set T₁ := S.filter (fun n => d_s * f ∣ n)
      set T₂ := (Finset.Icc 1 ⌊2 * M⌋₊).image (fun m => d_s * f * m)
      have hsub : T₂ ⊆ T₁ := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hflM : (m : ℝ) ≤ 2 * M :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdf_pos hm1, Nat.le_floor ?_⟩, ⟨m, rfl⟩⟩
        push_cast
        have : (d_s : ℝ) * (f : ℝ) * (m : ℝ) ≤ (d_s : ℝ) * (2 * F) * (2 * M) := by gcongr
        linarith
      have heq :
          (∑ n ∈ T₁, ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2) =
          ∑ n ∈ T₂, ‖Φ (f : ℝ) * W (((n / (d_s * f) : ℕ) : ℝ))‖ ^ 2 := by
        symm
        refine Finset.sum_subset hsub fun n hn1 hnot => ?_
        have hdiv := (Finset.mem_filter.mp hn1).2
        have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
        set m := n / (d_s * f)
        have hmul : d_s * f * m = n := Nat.mul_div_cancel' hdiv
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
        have hm_gt : 2 * M < (m : ℝ) := by
          by_contra hle; push Not at hle; apply hnot
          exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, Nat.le_floor hle⟩, hmul⟩
        rw [hW_supp (m : ℝ) (fun hmem => not_le_of_gt hm_gt hmem.2), mul_zero, norm_zero, sq, mul_zero]
      rw [heq, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hdf_pos hab)]
      refine (Finset.sum_le_card_nsmul (Finset.Icc 1 ⌊2 * M⌋₊) _ (KΦ ^ 2 * KW ^ 2) fun m _ => ?_).trans ?_
      · rw [Nat.mul_div_cancel_left m hdf_pos, norm_mul, mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd _) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hW_bd _) 2) (sq_nonneg _) (sq_nonneg _)
      · rw [Nat.card_Icc, show ⌊2 * M⌋₊ + 1 - 1 = ⌊2 * M⌋₊ by omega, nsmul_eq_mul]
        have hfl : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
        calc (⌊2 * M⌋₊ : ℝ) * (KΦ ^ 2 * KW ^ 2) ≤ (2 * M) * (KΦ ^ 2 * KW ^ 2) := by gcongr
          _ = KΦ ^ 2 * KW ^ 2 * (2 * M) := by ring
    refine (Finset.sum_le_sum hper_f).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, show ⌊2 * F⌋₊ + 1 - 1 = ⌊2 * F⌋₊ by omega, nsmul_eq_mul]
    have hfl : (⌊2 * F⌋₊ : ℝ) ≤ 2 * F := Nat.floor_le (by linarith)
    calc (⌊2 * F⌋₊ : ℝ) * (KΦ ^ 2 * KW ^ 2 * (2 * M)) ≤ (2 * F) * (KΦ ^ 2 * KW ^ 2 * (2 * M)) := by gcongr
      _ = 4 * KΦ ^ 2 * KW ^ 2 * F * M := by ring
  rw [Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left hmain_f (Nat.cast_nonneg τ_div)).trans_eq (by ring)

/-- Cardinality of `Qset ⊆ [R₀, 2 R₀] × [S₀, 2 S₀]` with `d_s ∣ q.1 * q.2`. -/
theorem card_Qset_le {R₀ S₀ d_s τ_div : ℕ}
    (hR₀ : 1 ≤ R₀) (hS₀ : 1 ≤ S₀) (hd : 1 ≤ d_s)
    (Qset : Finset (ℕ × ℕ))
    (hQset : ∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀ ∧ d_s ∣ q.1 * q.2)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ 4 * R₀ * S₀ → m.divisors.card ≤ τ_div) :
    (Qset.card : ℝ) ≤ 4 * (τ_div : ℝ) * (((R₀ : ℝ) * (S₀ : ℝ)) / (d_s : ℝ)) := by
  have hd_pos : 0 < d_s := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hRpos : 0 < R₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hR₀
  have hSpos : 0 < S₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hS₀
  let Q' := ⌊4 * ((R₀ : ℝ) * (S₀ : ℝ)) / (d_s : ℝ)⌋₊
  have hmap : ∀ q ∈ Qset, (q.1 * q.2) / d_s ∈ Finset.Icc 1 Q' := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, hdiv⟩ := hQset q hq
    have hprod_pos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le hRpos h1) (lt_of_lt_of_le hSpos h3)
    have hmul : d_s * ((q.1 * q.2) / d_s) = q.1 * q.2 := Nat.mul_div_cancel' hdiv
    have hq'_pos : 0 < (q.1 * q.2) / d_s :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    refine Finset.mem_Icc.mpr ⟨hq'_pos, Nat.le_floor ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
    have hcast : (((q.1 * q.2) / d_s : ℕ) : ℝ) * (d_s : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hmul
      push_cast at this; linarith
    rw [hcast]
    have h2R : (q.1 : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast h2
    have h4R : (q.2 : ℝ) ≤ 2 * (S₀ : ℝ) := by exact_mod_cast h4
    have : (q.1 : ℝ) * (q.2 : ℝ) ≤ (2 * (R₀ : ℝ)) * (2 * (S₀ : ℝ)) := by gcongr
    linarith
  have hfiber (q' : ℕ) (hq' : q' ∈ Finset.Icc 1 Q') :
      (Qset.filter (fun q => (q.1 * q.2) / d_s = q')).card ≤ τ_div := by
    set Fq := Qset.filter (fun q => (q.1 * q.2) / d_s = q')
    by_cases hne : Fq.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      have hq₀m := (Finset.mem_filter.mp hq₀).1
      have hq₀eq := (Finset.mem_filter.mp hq₀).2
      have hdiv₀ := (hQset q₀ hq₀m).2.2.2.2
      have hval : d_s * q' = q₀.1 * q₀.2 := by rw [← hq₀eq]; exact Nat.mul_div_cancel' hdiv₀
      have hN_pos : 0 < d_s * q' := Nat.mul_pos hd_pos (Finset.mem_Icc.mp hq').1
      have hN_le : d_s * q' ≤ 4 * R₀ * S₀ := by
        rw [hval]
        have h1 := (hQset q₀ hq₀m).2.1
        have h2 := (hQset q₀ hq₀m).2.2.2.1
        calc q₀.1 * q₀.2 ≤ (2 * R₀) * (2 * S₀) := Nat.mul_le_mul h1 h2
          _ = 4 * R₀ * S₀ := by ring
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1) (Fq : Set (ℕ × ℕ)) := by
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have ha_mul : a.1 * a.2 = d_s * q' := by
          rw [← ha'.2]; exact (Nat.mul_div_cancel' (hQset a ha'.1).2.2.2.2).symm
        have hb_mul : b.1 * b.2 = d_s * q' := by
          rw [← hb'.2]; exact (Nat.mul_div_cancel' (hQset b hb'.1).2.2.2.2).symm
        have ha1_pos : 0 < a.1 := lt_of_lt_of_le hRpos (hQset a ha'.1).1
        dsimp only at hab
        exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [ha_mul, ← hb_mul, hab]))
      have himg : Fq.image (fun q => q.1) ⊆ (d_s * q').divisors := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        have hq' := Finset.mem_filter.mp hq
        have hq_mul : q.1 * q.2 = d_s * q' := by
          rw [← hq'.2]; exact (Nat.mul_div_cancel' (hQset q hq'.1).2.2.2.2).symm
        exact Nat.mem_divisors.mpr ⟨⟨q.2, hq_mul.symm⟩, hN_pos.ne'⟩
      calc
        Fq.card = (Fq.image (fun q => q.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (d_s * q').divisors.card := Finset.card_le_card himg
        _ ≤ τ_div := hτ (d_s * q') hN_pos hN_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcard_nat : Qset.card ≤ Q' * τ_div := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmap
    rw [h1]
    refine (Finset.sum_le_card_nsmul _ _ τ_div hfiber).trans ?_
    rw [Nat.card_Icc, show Q' + 1 - 1 = Q' by omega, smul_eq_mul]
  have hcast : (Qset.card : ℝ) ≤ (Q' : ℝ) * (τ_div : ℝ) := by exact_mod_cast hcard_nat
  have hQ'_le : (Q' : ℝ) ≤ 4 * ((R₀ : ℝ) * (S₀ : ℝ)) / (d_s : ℝ) := Nat.floor_le (by positivity)
  calc
    (Qset.card : ℝ) ≤ (Q' : ℝ) * (τ_div : ℝ) := hcast
    _ ≤ (4 * ((R₀ : ℝ) * (S₀ : ℝ)) / (d_s : ℝ)) * (τ_div : ℝ) := by gcongr
    _ = 4 * (τ_div : ℝ) * (((R₀ : ℝ) * (S₀ : ℝ)) / (d_s : ℝ)) := by ring

/-! ### 2. Universal `positiveCost` bound via `periodize_mass` (`holCost` + `ordinaryCost` + small `Q_lev`) -/

/-- Universal bound on `R15Spec.positiveCost` using `periodize_mass` and `R15Gram.packet_diagonal`. -/
theorem positiveCost_le_periodize {N : ℕ} [NeZero N] {ε : ℤ} (hε : ε ≠ 0)
    {G : ℝ → ℂ} {S : Finset ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hG : Continuous G) (hsc : R15Gram.ScaledSupport G S a b)
    (hB : ∀ x, ‖G x‖ ≤ 1) (c : ℕ → ℂ) :
    R15Spec.positiveCost N ε G S c ≤
      (2 + 4 / ((N : ℝ) * a)) * Real.log (b / a) * coeffSq S c := by
  set s : ℍ → ℂ := R15Gram.packet ε G S c
  have hs_cont : Continuous s := R15Gram.packet_continuous ε hG S c
  have hs_supp : R15Gram.Supported s a b := R15Gram.packet_supported ε hsc c
  let F : ℍ → ℂ := fun z => ((‖Set.indicator R13Mass.cuspStrip s z‖ : ℝ) : ℂ)
  have hF_meas : Measurable F :=
    Complex.continuous_ofReal.measurable.comp (hs_cont.measurable.indicator R15Gram.strip_meas).norm
  have hF_supp : ∀ z ∉ peterssonHighStrip a, F z = 0 := by
    intro z hz
    simp only [F, hs_supp.strip z hz, norm_zero, Complex.ofReal_zero]
  have hper_eq (z : ℍ) : ‖periodize N F z‖ = R15Gram.orbit N s z := by
    let J := {g : Gamma0Perm N | g • z ∈ peterssonHighStrip a}
    obtain ⟨hfin, _⟩ := peterssonHighStrip_overlap N ha z
    have hj : J.Finite := hfin
    let T := hj.toFinset
    have hz1 (g : Gamma0Perm N) (hg : g ∉ T) : F (g • z) = 0 :=
      hF_supp _ fun h => hg (hj.mem_toFinset.mpr h)
    have hz2 (g : Gamma0Perm N) (hg : g ∉ T) : ‖Set.indicator R13Mass.cuspStrip s (g • z)‖ = 0 := by
      rw [hs_supp.strip _ fun h => hg (hj.mem_toFinset.mpr h), norm_zero]
    change ‖∑' g : Gamma0Perm N, F (g • z)‖ = ∑' g : Gamma0Perm N, ‖Set.indicator R13Mass.cuspStrip s (g • z)‖
    rw [tsum_eq_sum hz1, tsum_eq_sum hz2]
    have hsum : (∑ g ∈ T, F (g • z)) = ((∑ g ∈ T, ‖Set.indicator R13Mass.cuspStrip s (g • z)‖ : ℝ) : ℂ) := by
      simp [F]
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have hmass := periodize_mass N ha hF_meas hF_supp
  have hlhs_int : Integrable (fun z => R15Gram.orbit N s z ^ 2) (levelMeasure N) :=
    R15Gram.orbit_integrable N ha hs_cont hs_supp
  have hlhs_eq :
      ENNReal.ofReal (R15Spec.positiveCost N ε G S c) =
        ∫⁻ z, ENNReal.ofReal (‖periodize N F z‖ ^ 2) ∂levelMeasure N := by
    unfold R15Spec.positiveCost
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun z => by rw [hper_eq z]
  have hF_sq (z : ℍ) : ‖F z‖ ^ 2 = Set.indicator R13Mass.cuspStrip (fun w => ‖s w‖ ^ 2) z := by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hz : z ∈ R13Mass.cuspStrip
    · simp [hz]
    · simp [hz]
  -- Bound `∫⁻ z, ENNReal.ofReal (‖F z‖^2)` directly via `slab a b`!
  have hrhs_lint :
      (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2)) =
        ENNReal.ofReal (∫ z in R13Mass.cuspStrip, ‖s z‖ ^ 2) := by
    have hsupp_slab : ∀ z ∈ R13Mass.cuspStrip, z ∉ R15Gram.slab a b → ‖s z‖ ^ 2 = 0 := by
      intro z hz hnot
      have him : z.im ∉ Set.Icc a b := fun him => hnot ⟨hz, him⟩
      rw [hs_supp z him, norm_zero, sq, mul_zero]
    have hF_slab (z : ℍ) : ‖F z‖ ^ 2 = (R15Gram.slab a b).indicator (fun w => ‖s w‖ ^ 2) z := by
      rw [hF_sq z]
      by_cases hz : z ∈ R13Mass.cuspStrip
      · by_cases hzb : z ∈ R15Gram.slab a b
        · simp [hz, hzb]
        · simp [hz, hzb, hsupp_slab z hz hzb]
      · have hzb : z ∉ R15Gram.slab a b := fun h => hz h.1
        simp [hz, hzb]
    have hslab_int : IntegrableOn (fun z => ‖s z‖ ^ 2) (R15Gram.slab a b) := by
      obtain ⟨C, _, hC⟩ := R15Gram.strip_bounded ha hs_cont hs_supp
      refine IntegrableOn.of_bound (R15Gram.slab_finite ha b)
        (hs_cont.measurable.norm.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      filter_upwards [ae_restrict_mem (R15Gram.slab_meas a b)] with z hz
      have hz' : z ∈ R13Mass.cuspStrip := hz.1
      have h1 := hC z; rw [Set.indicator_of_mem hz'] at h1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hstrip_eq :
        (∫ z in R13Mass.cuspStrip, ‖s z‖ ^ 2) = ∫ z in R15Gram.slab a b, ‖s z‖ ^ 2 := by
      rw [← integral_indicator R15Gram.strip_meas, ← integral_indicator (R15Gram.slab_meas a b)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [← hF_sq z, hF_slab z]
    rw [hstrip_eq, ofReal_integral_eq_lintegral_ofReal hslab_int (Eventually.of_forall fun _ => sq_nonneg _),
      ← lintegral_indicator (R15Gram.slab_meas a b)]
    refine lintegral_congr fun z => ?_
    rw [hF_slab z]
    by_cases hzb : z ∈ R15Gram.slab a b <;> simp [hzb]
  have hdiag := R15Gram.packet_diagonal hε ha hab hG hsc hB c
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hcoeff_nn : 0 ≤ 2 + 4 / ((N : ℝ) * a) := by positivity
  have hle_enn :
      ENNReal.ofReal (R15Spec.positiveCost N ε G S c) ≤
        ENNReal.ofReal ((2 + 4 / ((N : ℝ) * a)) * Real.log (b / a) * coeffSq S c) := by
    rw [hlhs_eq]
    refine hmass.trans ?_
    rw [hrhs_lint, ← ENNReal.ofReal_mul hcoeff_nn]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hdiag hcoeff_nn).trans_eq (mul_assoc _ _ _).symm)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hcoeff_nn hlog_nn) (coeffSq_nonneg S c))).mp hle_enn

/-- Clean support box for `prodCoeff`: `ScaledSupport (R15Spec.profile T d) S a b` with `b / a = 16 * exp 16`. -/
theorem scaledSupport_prodCoeff_profile {d_s : ℕ} {F M d T : ℝ}
    (hd_s : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (hd : 0 < d)
    {Φ W : ℝ → ℂ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    let S_act : Finset ℕ := (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊).filter
      (fun n : ℕ => (d_s : ℝ) * F * M / 4 ≤ (n : ℝ))
    let a := d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))
    let b := d * Real.exp 8 / (Real.pi / 2 * ((d_s : ℝ) * F * M))
    0 < a ∧ a ≤ b ∧ Real.log (b / a) ≤ 20 ∧
      R15Gram.ScaledSupport (R15Spec.profile T d) S_act a b ∧
      (∀ (ε : ℤ), R15Gram.packet ε (R15Spec.profile T d) (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊)
          (prodCoeff d_s Φ W F M) =
        R15Gram.packet ε (R15Spec.profile T d) S_act (prodCoeff d_s Φ W F M)) ∧
      (∀ (ε : ℤ), R15Gram.packet ε (R15Spec.profile T d) (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊)
          (fun n => conj (prodCoeff d_s Φ W F M n)) =
        R15Gram.packet ε (R15Spec.profile T d) S_act (fun n => conj (prodCoeff d_s Φ W F M n))) := by
  intro S_act a b
  have hd_pos : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd_s
  have hFM_pos : 0 < (d_s : ℝ) * F * M := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hba_eq : b / a = 16 * Real.exp 16 := by
    unfold a b
    rw [show (16 : ℝ) = 8 - (-8) by norm_num, Real.exp_sub]
    field_simp [hd.ne', Real.pi_pos.ne', hFM_pos.ne', (Real.exp_pos (-8)).ne']
    ring
  have hab : a ≤ b := by
    rw [← one_le_div ha, hba_eq]
    have := Real.add_one_le_exp (16 : ℝ)
    linarith
  have hlog : Real.log (b / a) ≤ 20 := by
    rw [hba_eq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h16 : Real.log 16 ≤ 4 := by
      have : (16 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := pow_le_pow_left₀ (by norm_num) h2 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; exact h4
      exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 4)
    linarith
  have hsc : R15Gram.ScaledSupport (R15Spec.profile T d) S_act a b := by
    intro n hn y hy
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn2 : (n : ℝ) ≤ 4 * (d_s : ℝ) * F * M :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans (Nat.floor_le (by positivity))
    have hn_lo : (d_s : ℝ) * F * M / 4 ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    refine scale_support (by positivity : 0 < 2 * Real.pi * (n : ℝ)) (R15Spec.profile_support T hd) y ?_
    intro hmem
    apply hy
    constructor
    · refine le_trans ?_ hmem.1
      unfold a
      rw [show 8 * Real.pi * ((d_s : ℝ) * F * M) = 2 * Real.pi * (4 * (d_s : ℝ) * F * M) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    · refine hmem.2.trans ?_
      unfold b
      rw [show Real.pi / 2 * ((d_s : ℝ) * F * M) = 2 * Real.pi * ((d_s : ℝ) * F * M / 4) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hpkt (c : ℕ → ℂ) (hc0 : ∀ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊, n ∉ S_act → c n = 0)
      (ε : ℤ) :
      R15Gram.packet ε (R15Spec.profile T d) (Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊) c =
      R15Gram.packet ε (R15Spec.profile T d) S_act c := by
    funext z; unfold R15Gram.packet; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    rw [hc0 n hn hnot, zero_mul]
  refine ⟨ha, hab, hlog, hsc, ?_, ?_⟩
  · exact hpkt _ (fun n hn hnot => prodCoeff_eq_zero_of_lt hΦ_supp hW_supp (by
      have h : ¬ ((d_s : ℝ) * F * M / 4 ≤ (n : ℝ)) := fun hle => hnot (Finset.mem_filter.mpr ⟨hn, hle⟩)
      exact lt_of_not_ge h))
  · exact hpkt _ (fun n hn hnot => by
      have h0 := prodCoeff_eq_zero_of_lt hΦ_supp hW_supp (by
        have h : ¬ ((d_s : ℝ) * F * M / 4 ≤ (n : ℝ)) := fun hle => hnot (Finset.mem_filter.mpr ⟨hn, hle⟩)
        exact lt_of_not_ge h)
      simp [h0])

/-- Explicit constant bounding all `holCost` and both `ordinaryCost` terms at `j = 0` when `d_s * F * M ≤ N`. -/
def nonExcConst : ℝ :=
  (32 * 4) ^ 2 * 3 * ((2 + 32 * Real.pi * Real.exp 8 / 1) * 20) +
    2 * (4 * testLoss * 257 *
      ((2 + 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small) * 20))

theorem nonExcConst_pos : 0 < nonExcConst := by
  have := testLoss_pos
  have := lowCenter_pos
  have := R15Spec.small_pos
  have : 0 < min lowCenter R15Spec.small := lt_min lowCenter_pos R15Spec.small_pos
  unfold nonExcConst; positivity

/-- Non-exceptional (`holCost` + both `ordinaryCost`s at `j = 0`) bound for `prodCoeff` at any level `N ≥ d_s * F * M`. -/
theorem nonExc_prodCoeff_le {N d_s : ℕ} [NeZero N] {ε : ℤ} {F M : ℝ}
    (hd_s : 1 ≤ d_s) (hε : |ε| = 1) (hF : 1 ≤ F) (hM : 1 ≤ M)
    (hlev : (d_s : ℝ) * F * M ≤ (N : ℝ))
    {Φ W : ℝ → ℂ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    let S := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
    let c := prodCoeff d_s Φ W F M
    (∑ k ∈ weightSet 0, R15Spec.holCost N k S (fun n => conj (c n))) +
      R15Spec.ordinaryCost N ε 1 S (fun n => conj (c n)) +
      R15Spec.ordinaryCost N (-ε) 1 S c ≤
    nonExcConst * coeffSq S c := by
  intro S c
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcsq_conj : coeffSq S (fun n => conj (c n)) = coeffSq S c := by
    unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by simp
  have hsingle (T d : ℝ) (hd : 0 < d) (ε' : ℤ) (hε' : ε' ≠ 0) (useConj : Bool) :
      R15Spec.positiveCost N ε' (R15Spec.profile T d) S
          (if useConj then (fun n => conj (c n)) else c) ≤
        (2 + 32 * Real.pi * Real.exp 8 / d) * 20 * coeffSq S c := by
    obtain ⟨ha, hab, hlog, hsc, hp1, hp2⟩ :=
      scaledSupport_prodCoeff_profile (T := T) hd_s hF hM hd hΦ_supp hW_supp
    set S_act : Finset ℕ := S.filter (fun n : ℕ => (d_s : ℝ) * F * M / 4 ≤ (n : ℝ))
    set a := d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))
    set b := d * Real.exp 8 / (Real.pi / 2 * ((d_s : ℝ) * F * M))
    have hpos_eq :
        R15Spec.positiveCost N ε' (R15Spec.profile T d) S (if useConj then (fun n => conj (c n)) else c) =
        R15Spec.positiveCost N ε' (R15Spec.profile T d) S_act (if useConj then (fun n => conj (c n)) else c) := by
      unfold R15Spec.positiveCost
      cases useConj
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp1 ε']
      · simp only [↓reduceIte]; rw [hp2 ε']
    rw [hpos_eq]
    have hbase := positiveCost_le_periodize (N := N) hε' ha hab (R15Spec.profile_smooth T hd).continuous
      hsc (R15Gram.profile_bound T d) (if useConj then (fun n => conj (c n)) else c)
    have hcsq_sub : coeffSq S_act (if useConj then (fun n => conj (c n)) else c) ≤ coeffSq S c := by
      have h1 : coeffSq S_act (if useConj then (fun n => conj (c n)) else c) = coeffSq S_act c := by
        cases useConj
        · rfl
        · unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by simp
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hNa : d * Real.exp (-8) / (8 * Real.pi) ≤ (N : ℝ) * a := by
      unfold a
      have h1 : d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)) * ((d_s : ℝ) * F * M) =
          d * Real.exp (-8) / (8 * Real.pi) := by
        have hpos : 0 < (d_s : ℝ) * F * M := by
          have : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd_s
          positivity
        field_simp [Real.pi_pos.ne', hpos.ne']
      rw [← h1, mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hlev (by positivity)
    have hdiv_le : 4 / ((N : ℝ) * a) ≤ 32 * Real.pi * Real.exp 8 / d := by
      have hinv : 4 / ((N : ℝ) * a) ≤ 4 / (d * Real.exp (-8) / (8 * Real.pi)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hNa
      refine hinv.trans_eq ?_
      rw [Real.exp_neg]; field_simp [hd.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']; ring
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    refine hbase.trans ?_
    have h1 : 2 + 4 / ((N : ℝ) * a) ≤ 2 + 32 * Real.pi * Real.exp 8 / d := by linarith
    have h2 : 0 ≤ 2 + 4 / ((N : ℝ) * a) := by positivity
    have h3 : 0 ≤ coeffSq S_act (if useConj then (fun n => conj (c n)) else c) := coeffSq_nonneg _ _
    gcongr
  -- 1. Holomorphic sum over `weightSet 0 = Ico 2 5` (3 terms, `k ≤ 4`, `d = k / 2 ≥ 1`).
  have hhol :
      (∑ k ∈ weightSet 0, R15Spec.holCost N k S (fun n => conj (c n))) ≤
        (32 * 4) ^ 2 * 3 * ((2 + 32 * Real.pi * Real.exp 8 / 1) * 20) * coeffSq S c := by
    have hws : weightSet 0 = Finset.Ico 2 5 := by unfold weightSet; norm_num
    rw [hws]
    have hterm (k : ℕ) (hk : k ∈ Finset.Ico 2 5) :
        R15Spec.holCost N k S (fun n => conj (c n)) ≤
          (32 * 4) ^ 2 * ((2 + 32 * Real.pi * Real.exp 8 / 1) * 20) * coeffSq S c := by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      unfold R15Spec.holCost R15Spec.holProfile
      have hd_ge1 : (1 : ℝ) ≤ (k : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hpos := hsingle 0 ((k : ℝ) / 2) (by linarith) 1 one_ne_zero true
      simp only [↓reduceIte] at hpos
      have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
      have hdiv1 : 32 * Real.pi * Real.exp 8 / ((k : ℝ) / 2) ≤ 32 * Real.pi * Real.exp 8 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hd_ge1
      have hbd : R15Spec.positiveCost N 1 (R15Spec.profile 0 ((k : ℝ) / 2)) S (fun n => conj (c n)) ≤
          (2 + 32 * Real.pi * Real.exp 8 / 1) * 20 * coeffSq S c :=
        hpos.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
          (coeffSq_nonneg S c))
      calc
        (32 * (k : ℝ)) ^ 2 * R15Spec.positiveCost N 1 (R15Spec.profile 0 ((k : ℝ) / 2)) S (fun n => conj (c n))
            ≤ (32 * 4) ^ 2 * ((2 + 32 * Real.pi * Real.exp 8 / 1) * 20 * coeffSq S c) := by
              have hnn : 0 ≤ R15Spec.positiveCost N 1 (R15Spec.profile 0 ((k : ℝ) / 2)) S (fun n => conj (c n)) :=
                integral_nonneg fun _ => sq_nonneg _
              gcongr
        _ = (32 * 4) ^ 2 * ((2 + 32 * Real.pi * Real.exp 8 / 1) * 20) * coeffSq S c := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [Nat.card_Ico, show 5 - 2 = 3 by omega, nsmul_eq_mul]; push_cast; ring
  -- 2. Ordinary costs (`l ∈ range 257`, `d ∈ {lowCenter, small}`).
  have hord_gen (ε' : ℤ) (hε' : ε' ≠ 0) (useConj : Bool) :
      R15Spec.ordinaryCost N ε' 1 S (if useConj then (fun n => conj (c n)) else c) ≤
        4 * testLoss * 257 *
          ((2 + 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small) * 20) * coeffSq S c := by
    unfold R15Spec.ordinaryCost
    have hdmin_pos : 0 < min lowCenter R15Spec.small := lt_min lowCenter_pos R15Spec.small_pos
    have hterm (l : ℕ) (_ : l ∈ Finset.range (256 * 1 + 1)) :
        R15Spec.cost N ε' (R15Spec.probe l) S (if useConj then (fun n => conj (c n)) else c) ≤
          (2 + 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small) * 20 * coeffSq S c := by
      unfold R15Spec.probe
      set dl : ℝ := if l < 64 then lowCenter else R15Spec.small
      have hdl_ge : min lowCenter R15Spec.small ≤ dl := by
        unfold dl; split_ifs
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hdl_pos : 0 < dl := lt_of_lt_of_le hdmin_pos hdl_ge
      have hcost_le := R15Spec.cost_positive N ε' (testSpeed l) hdl_pos hS_pos
        (if useConj then (fun n => conj (c n)) else c)
      have hpos :
          R15Spec.positiveCost N ε' (R15Spec.profile (testSpeed l) dl) S
              (if useConj then (fun n => conj (c n)) else c) ≤
            (2 + 32 * Real.pi * Real.exp 8 / dl) * 20 * coeffSq S c :=
        hsingle (testSpeed l) dl hdl_pos ε' hε' useConj
      have hdiv_le : 32 * Real.pi * Real.exp 8 / dl ≤ 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small :=
        div_le_div_of_nonneg_left (by positivity) hdmin_pos hdl_ge
      refine (hcost_le.trans hpos).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
        (coeffSq_nonneg S c)
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [Finset.card_range, show 256 * 1 + 1 = 257 by omega, nsmul_eq_mul] at hsum
    push_cast at hsum
    have htl := testLoss_pos
    calc
      4 * testLoss * (1 : ℕ) * ∑ l ∈ Finset.range (256 * 1 + 1),
            R15Spec.cost N ε' (R15Spec.probe l) S (if useConj then (fun n => conj (c n)) else c)
          ≤ 4 * testLoss * 1 *
              (257 * ((2 + 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small) * 20 * coeffSq S c)) := by
            push_cast; gcongr
      _ = 4 * testLoss * 257 *
            ((2 + 32 * Real.pi * Real.exp 8 / min lowCenter R15Spec.small) * 20) * coeffSq S c := by ring
  have hord1 := hord_gen ε hε0 true
  have hord2 := hord_gen (-ε) (neg_ne_zero.mpr hε0) false
  simp only [↓reduceIte, Bool.false_eq_true] at hord1 hord2
  unfold nonExcConst
  linarith

/-- Trivial bound on `weightedExceptionalCost` via `periodize_mass` (used for bounded `Q_lev`). -/
theorem weightedExceptionalCost_trivial_le {N d_s : ℕ} [NeZero N] {ε : ℤ} {F M Y₁ : ℝ}
    (hd_s : 1 ≤ d_s) (hε : |ε| = 1) (hF : 1 ≤ F) (hM : 1 ≤ M) (hY1 : 1 ≤ Y₁)
    (hlev : (d_s : ℝ) * F * M ≤ (N : ℝ))
    {Φ W : ℝ → ℂ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    let S := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
    let c := prodCoeff d_s Φ W F M
    weightedExceptionalCost N ε Y₁ S (fun n => conj (c n)) ≤
      (exceptionalMinimum ^ 2)⁻¹ * ((2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * 20) *
        Y₁ * coeffSq S c := by
  intro S c
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hYpos : 0 < Y₁ := by linarith
  have hd : 0 < R15Spec.small / Y₁ := div_pos R15Spec.small_pos hYpos
  refine (weightedExceptionalCost_le_positiveCost N ε hY1 hS_pos c).trans ?_
  obtain ⟨ha, hab, hlog, hsc, hp1, _⟩ :=
    scaledSupport_prodCoeff_profile (T := 0) hd_s hF hM hd hΦ_supp hW_supp
  set S_act : Finset ℕ := S.filter (fun n : ℕ => (d_s : ℝ) * F * M / 4 ≤ (n : ℝ))
  set a := (R15Spec.small / Y₁) * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))
  set b := (R15Spec.small / Y₁) * Real.exp 8 / (Real.pi / 2 * ((d_s : ℝ) * F * M))
  have hpos_eq :
      R15Spec.positiveCost N (-ε) (R15Spec.profile 0 (R15Spec.small / Y₁)) S c =
      R15Spec.positiveCost N (-ε) (R15Spec.profile 0 (R15Spec.small / Y₁)) S_act c := by
    unfold R15Spec.positiveCost; rw [hp1 (-ε)]
  rw [hpos_eq]
  have hbase := positiveCost_le_periodize (N := N) (neg_ne_zero.mpr hε0) ha hab
    (R15Spec.profile_smooth 0 hd).continuous hsc (R15Gram.profile_bound 0 _) c
  have hcsq_sub : coeffSq S_act c ≤ coeffSq S c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hNa : (R15Spec.small / Y₁) * Real.exp (-8) / (8 * Real.pi) ≤ (N : ℝ) * a := by
    unfold a
    have hpos : 0 < (d_s : ℝ) * F * M := by
      have : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd_s
      positivity
    have h1 : (R15Spec.small / Y₁) * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)) * ((d_s : ℝ) * F * M) =
        (R15Spec.small / Y₁) * Real.exp (-8) / (8 * Real.pi) := by field_simp [Real.pi_pos.ne', hpos.ne']
    rw [← h1, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hlev (by positivity)
  have hdiv_le : 4 / ((N : ℝ) * a) ≤ (32 * Real.pi * Real.exp 8 / R15Spec.small) * Y₁ := by
    have hinv : 4 / ((N : ℝ) * a) ≤ 4 / ((R15Spec.small / Y₁) * Real.exp (-8) / (8 * Real.pi)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hNa
    refine hinv.trans_eq ?_
    rw [Real.exp_neg]
    field_simp [R15Spec.small_pos.ne', hYpos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']
    ring
  have h2_le : 2 + 4 / ((N : ℝ) * a) ≤ (2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * Y₁ := by
    have : (2 : ℝ) ≤ 2 * Y₁ := by linarith
    linarith
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hbd :
      R15Spec.positiveCost N (-ε) (R15Spec.profile 0 (R15Spec.small / Y₁)) S_act c ≤
        ((2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * 20) * Y₁ * coeffSq S c := by
    refine hbase.trans ?_
    have h1 : 0 ≤ 2 + 4 / ((N : ℝ) * a) := by positivity
    have h2 : 0 ≤ coeffSq S_act c := coeffSq_nonneg _ _
    have hsm := R15Spec.small_pos
    calc
      (2 + 4 / ((N : ℝ) * a)) * Real.log (b / a) * coeffSq S_act c
          ≤ ((2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * Y₁) * 20 * coeffSq S c := by gcongr
      _ = ((2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * 20) * Y₁ * coeffSq S c := by ring
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)

/-! ### 3. Exact `d_s`-reduction of `kloostermanSum` and `φ(d_s * N) / φ(N)` Möbius expansion -/

/-- Möbius expansion coefficient of `φ(d_s * N) / φ(N)` on divisors `b ∣ d_s`. -/
def totientRatioCoeff (d_s b : ℕ) : ℝ :=
  (d_s : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
    ∑ g ∈ d_s.divisors.filter (fun g => b ∣ g), (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)

theorem abs_totientRatioCoeff_le {d_s b : ℕ} (hb : 1 ≤ b) :
    |totientRatioCoeff d_s b| ≤ (d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hb
  unfold totientRatioCoeff
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d_s)]
  have habs_μ (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    by_cases hsf : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      push_cast; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      simp
  have hμb : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := habs_μ b
  have hsum :
      |∑ g ∈ d_s.divisors.filter (fun g => b ∣ g), (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)| ≤
        (d_s.divisors.card : ℝ) * (b : ℝ)⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (b : ℝ)⁻¹ fun g hg => ?_).trans ?_
    · have hbg : b ∣ g := (Finset.mem_filter.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
      have hle : (b : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos hbg
      have hμg : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := habs_μ g
      rw [abs_div, abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ)), div_eq_mul_inv]
      exact (mul_le_mul hμg (inv_anti₀ hb_pos hle) (by positivity) zero_le_one).trans_eq (one_mul _)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
  calc
    (d_s : ℝ) * |(ArithmeticFunction.moebius b : ℝ)| * |∑ g ∈ _, _|
        ≤ (d_s : ℝ) * 1 * ((d_s.divisors.card : ℝ) * (b : ℝ)⁻¹) := by gcongr
    _ = (d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ) := by rw [div_eq_mul_inv]; ring

/-- Prime-factor product identity for `φ(d_s * N) / φ(N)`. -/
private theorem totient_mul_div_eq_prod {d_s N : ℕ} (hd : 1 ≤ d_s) (hN : 1 ≤ N) :
    ((Nat.totient (d_s * N) : ℝ) / (Nat.totient N : ℝ)) =
      (d_s : ℝ) * ∏ p ∈ d_s.primeFactors.filter (fun p => ¬ p ∣ N), (1 - (p : ℝ)⁻¹) := by
  have hd_ne : d_s ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hd).ne'
  have hN_ne : N ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hφN_pos : (0 : ℝ) < (Nat.totient N : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hprod (m : ℕ) (hm : m ≠ 0) :
      (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors m
    have hcast := congrArg (fun r : ℚ => (r : ℝ)) hq
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using hcast
  rw [hprod (d_s * N) (mul_ne_zero hd_ne hN_ne), hprod N hN_ne]
  have hpf : (d_s * N).primeFactors = d_s.primeFactors.filter (fun p => ¬ p ∣ N) ∪ N.primeFactors := by
    rw [Nat.primeFactors_mul hd_ne hN_ne]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
    tauto
  have hdisj : Disjoint (d_s.primeFactors.filter (fun p => ¬ p ∣ N)) N.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2 (Nat.dvd_of_mem_primeFactors hp2)
  rw [hpf, Finset.prod_union hdisj, Nat.cast_mul]
  have hprodN_ne : (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    intro h0
    rw [hprod N hN_ne, h0, mul_zero] at hφN_pos
    exact lt_irrefl 0 hφN_pos
  have hN_cast_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_ne
  field_simp [hN_cast_ne, hprodN_ne]

/-- Exact Möbius expansion `φ(d_s * N) / φ(N) = ∑_{b ∣ d_s} 1_{b ∣ N} * totientRatioCoeff d_s b`. -/
theorem totient_mul_div_eq_sum {d_s N : ℕ} (hd : 1 ≤ d_s) (hN : 1 ≤ N) :
    ((Nat.totient (d_s * N) : ℝ) / (Nat.totient N : ℝ)) =
      ∑ b ∈ d_s.divisors, if b ∣ N then totientRatioCoeff d_s b else 0 := by
  have hd_ne : d_s ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hd).ne'
  have hN_ne : N ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  rw [totient_mul_div_eq_prod hd hN]
  set P := d_s.primeFactors.filter (fun p => ¬ p ∣ N)
  -- Expand `∏_{p ∈ P} (1 - p⁻¹) = ∑_{T ⊆ P} (-1)^|T| / ∏_{p ∈ T} p = ∑_{g ∣ d_s, Coprime g N} μ(g) / g`.
  have hprod_powerset :
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) =
        ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * (∏ p ∈ T, (p : ℝ)⁻¹) := by
    have h1 : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) = ∏ p ∈ P, (1 + (-(p : ℝ)⁻¹)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
  have hbij :
      (∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * (∏ p ∈ T, (p : ℝ)⁻¹)) =
        ∑ g ∈ d_s.divisors.filter (fun g => g.Coprime N),
          (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) := by
    -- Map `T ⊆ P` to `g = ∏ p ∈ T, p` (squarefree divisors of `d_s` coprime to `N`).
    set Gsf := (d_s.divisors.filter (fun g => g.Coprime N)).filter Squarefree
    have hdrop :
        (∑ g ∈ d_s.divisors.filter (fun g => g.Coprime N), (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)) =
        ∑ g ∈ Gsf, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hnot => ?_
      have hnsf : ¬ Squarefree g := fun hsf => hnot (Finset.mem_filter.mpr ⟨‹_›, hsf⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, Int.cast_zero, zero_div]
    rw [hdrop]
    refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      have hTP : T ⊆ P := Finset.mem_powerset.mp hT
      have hprimes : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hTP hp)).1
      have hdvd : (∏ p ∈ T, p) ∣ d_s := by
        have hsub : T ⊆ d_s.primeFactors := fun p hp => (Finset.mem_filter.mp (hTP hp)).1
        exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd d_s)
      have hcop : (∏ p ∈ T, p).Coprime N := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        exact ((hprimes p hp).coprime_iff_not_dvd).mpr (Finset.mem_filter.mp (hTP hp)).2
      have hsf_of_primes : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
        intro S; induction S using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hpS
          rw [Finset.prod_insert ha]
          have ha_p : a.Prime := hpS a (Finset.mem_insert_self a s)
          have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hpS p (Finset.mem_insert_of_mem hp)
          have hcop_as : a.Coprime (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp => (ha_p.coprime_iff_not_dvd).mpr fun hdiv =>
              ha (((hs_p p hp).dvd_iff_eq ha_p.ne_one).mp hdiv ▸ hp)
          exact (Nat.squarefree_mul hcop_as).mpr ⟨ha_p.squarefree, ih hs_p⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd_ne⟩, hcop⟩,
        hsf_of_primes T hprimes⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hp1 : ∀ p ∈ T₁, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ hp)).1
      have hp2 : ∀ p ∈ T₂, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hp)).1
      have hpf_eq (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) : (∏ p ∈ T, p).primeFactors = T := by
        have hdvd_mem : ∀ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∣ ∏ p ∈ S, p → ∃ p ∈ S, q ∣ p := by
          intro S; induction S using Finset.induction with
          | empty => intro q hq hdvd; exfalso; exact hq.ne_one (Nat.dvd_one.mp hdvd)
          | insert a s ha ih =>
            intro q hq hdvd
            rw [Finset.prod_insert ha] at hdvd
            rcases hq.dvd_mul.mp hdvd with hqa | hqs
            · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
            · obtain ⟨p, hp, hqp⟩ := ih q hq hqs
              exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨p, hpT, hqp⟩ := hdvd_mem T q hq hdvd
          exact ((hp p hpT).dvd_iff_eq hq.ne_one).mp hqp ▸ hpT
        · intro hqT
          exact ⟨hp q hqT, Finset.dvd_prod_of_mem _ hqT,
            Finset.prod_ne_zero_iff.mpr fun p hp' => (hp p hp').ne_zero⟩
      rw [← hpf_eq T₁ hp1, ← hpf_eq T₂ hp2, heq]
    · intro g hg
      have hgm := Finset.mem_filter.mp hg
      have hg_div := (Finset.mem_filter.mp hgm.1).1
      have hg_cop := (Finset.mem_filter.mp hgm.1).2
      have hg_sf := hgm.2
      refine ⟨g.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_, Nat.prod_primeFactors_of_squarefree hg_sf⟩
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_g := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_d := dvd_trans hp_dvd_g (Nat.dvd_of_mem_divisors hg_div)
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_d, hd_ne⟩, ?_⟩
      intro hpN
      exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hg_cop ▸ Nat.dvd_gcd hp_dvd_g hpN))
    · intro T hT
      have hTP := Finset.mem_powerset.mp hT
      have hprimes : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hTP hp)).1
      have hμ_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
        intro S; induction S using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hpS
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have ha_p : a.Prime := hpS a (Finset.mem_insert_self a s)
          have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hpS p (Finset.mem_insert_of_mem hp)
          have hcop_as : a.Coprime (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp => (ha_p.coprime_iff_not_dvd).mpr fun hdiv =>
              ha (((hs_p p hp).dvd_iff_eq ha_p.ne_one).mp hdiv ▸ hp)
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_as,
            ArithmeticFunction.moebius_apply_prime ha_p, ih hs_p]
      have hμ : (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℝ) = (-1 : ℝ) ^ T.card := by
        rw [hμ_prod T hprimes]; push_cast; rfl
      rw [hμ, div_eq_mul_inv, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hprod_powerset, hbij]
  -- Replace `1_{Coprime g N}` with `∑_{b ∣ gcd g N} μ(b)` and swap sums.
  have hmob (g : ℕ) (hg : g ∈ d_s.divisors) :
      (if g.Coprime N then (1 : ℝ) else 0) =
        ∑ b ∈ d_s.divisors, if b ∣ g ∧ b ∣ N then (ArithmeticFunction.moebius b : ℝ) else 0 := by
    have h1 : (if g.Coprime N then (1 : ℝ) else 0) =
        ∑ b ∈ (Nat.gcd g N).divisors, (ArithmeticFunction.moebius b : ℝ) := by
      by_cases hc : g.Coprime N
      · rw [ite_eq_left hc]; unfold Nat.Coprime at hc; rw [hc]; simp
      · rw [ite_eq_right hc]
        have hg_pos : 0 < Nat.gcd g N := Nat.gcd_pos_of_pos_right g (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
        have hne1 : Nat.gcd g N ≠ 1 := hc
        have hzero : (∑ b ∈ (Nat.gcd g N).divisors, ArithmeticFunction.moebius b) = 0 := by
          have := ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := Nat.gcd g N)
          rw [ArithmeticFunction.moebius_mul_coe_zeta] at this
          simpa [ArithmeticFunction.one_apply, hne1] using this.symm
        exact_mod_cast hzero.symm
    rw [h1]
    have hsub : (Nat.gcd g N).divisors ⊆ d_s.divisors := fun b hb =>
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_trans (Nat.dvd_of_mem_divisors hb) (Nat.gcd_dvd_left g N))
        (Nat.dvd_of_mem_divisors hg), hd_ne⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hgcd_ne : Nat.gcd g N ≠ 0 := (Nat.gcd_pos_of_pos_right g (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
    constructor
    · rintro ⟨⟨hbg, hbN⟩, _⟩
      exact ⟨⟨dvd_trans hbg (Nat.dvd_of_mem_divisors hg), hd_ne⟩, hbg, hbN⟩
    · rintro ⟨_, hbg, hbN⟩
      exact ⟨⟨hbg, hbN⟩, hgcd_ne⟩
  have hstep :
      (∑ g ∈ d_s.divisors.filter (fun g => g.Coprime N), (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)) =
      ∑ g ∈ d_s.divisors, ((ArithmeticFunction.moebius g : ℝ) / (g : ℝ)) *
        ∑ b ∈ d_s.divisors, if b ∣ g ∧ b ∣ N then (ArithmeticFunction.moebius b : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← hmob g hg]
    split_ifs <;> ring
  rw [hstep, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbN : b ∣ N
  · rw [ite_eq_left hbN]; unfold totientRatioCoeff
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hbg : b ∣ g
    · simp only [hbg, hbN, and_self, ↓reduceIte]; ring
    · simp only [hbg, hbN, false_and, ↓reduceIte, mul_zero]
  · rw [ite_eq_right hbN]
    refine Finset.sum_eq_zero fun g _ => ?_
    simp only [hbN, and_false, ↓reduceIte, mul_zero]

/-- Exact `d_s`-reduction of `kloostermanSum (d_s * N) (d_s * a) (d_s * b)`. -/
theorem kloostermanSum_mul_common {d_s N : ℕ} [NeZero N] [NeZero (d_s * N)]
    (hd : 1 ≤ d_s) (a b : ℤ) :
    kloostermanSum (d_s * N) (((d_s : ℤ) * a : ℤ) : ZMod (d_s * N)) (((d_s : ℤ) * b : ℤ) : ZMod (d_s * N)) =
      (((Nat.totient (d_s * N) : ℝ) / (Nat.totient N : ℝ)) : ℂ) *
        kloostermanSum N (a : ZMod N) (b : ZMod N) := by
  have hNpos : 0 < N := NeZero.pos N
  have hd_pos : 0 < d_s := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  -- Reduction homomorphism `φ_u : (ZMod (d_s * N))ˣ →* (ZMod N)ˣ`.
  let φ_ring : ZMod (d_s * N) →+* ZMod N := ZMod.castHom (dvd_mul_left N d_s) (ZMod N)
  let φ_u : (ZMod (d_s * N))ˣ →* (ZMod N)ˣ := Units.map φ_ring.toMonoidHom
  have hφ_surj : Function.Surjective φ_u := ZMod.unitsMap_surjective (dvd_mul_left N d_s)
  -- Phase invariance along fibers of `φ_u`.
  have hphase (u : (ZMod (d_s * N))ˣ) :
      ZMod.stdAddChar ((((d_s : ℤ) * a : ℤ) : ZMod (d_s * N)) * (u : ZMod (d_s * N)) +
        (((d_s : ℤ) * b : ℤ) : ZMod (d_s * N)) * (↑u⁻¹ : ZMod (d_s * N))) =
      ZMod.stdAddChar ((a : ZMod N) * (φ_u u : ZMod N) + (b : ZMod N) * (↑(φ_u u)⁻¹ : ZMod N)) := by
    have harg :
        (((d_s : ℤ) * a : ℤ) : ZMod (d_s * N)) * (u : ZMod (d_s * N)) +
          (((d_s : ℤ) * b : ℤ) : ZMod (d_s * N)) * (↑u⁻¹ : ZMod (d_s * N)) =
        (((d_s : ℤ) * (a * ((u : ZMod (d_s * N)).val : ℤ) + b * ((↑u⁻¹ : ZMod (d_s * N)).val : ℤ)) : ℤ) :
          ZMod (d_s * N)) := by
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    have harg2 :
        (a : ZMod N) * (φ_u u : ZMod N) + (b : ZMod N) * (↑(φ_u u)⁻¹ : ZMod N) =
        ((a * ((u : ZMod (d_s * N)).val : ℤ) + b * ((↑u⁻¹ : ZMod (d_s * N)).val : ℤ) : ℤ) : ZMod N) := by
      have hu1 : (φ_u u : ZMod N) = (((u : ZMod (d_s * N)).val : ℤ) : ZMod N) := by
        change φ_ring (u : ZMod (d_s * N)) = _
        rw [← ZMod.natCast_zmod_val (u : ZMod (d_s * N))]; simp [φ_ring]
      have hu2 : (↑(φ_u u)⁻¹ : ZMod N) = (((↑u⁻¹ : ZMod (d_s * N)).val : ℤ) : ZMod N) := by
        have : (φ_u u)⁻¹ = φ_u (u⁻¹) := (map_inv φ_u u).symm
        rw [this]
        change φ_ring (↑u⁻¹ : ZMod (d_s * N)) = _
        rw [← ZMod.natCast_zmod_val (↑u⁻¹ : ZMod (d_s * N))]; simp [φ_ring]
      rw [hu1, hu2]; push_cast; rfl
    rw [harg, harg2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hd_ne : (d_s : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp [hd_ne, hN_ne]
  -- Every fiber of the surjective group hom `φ_u` has cardinality `Fintype.card (ZMod (d_s*N))ˣ / Fintype.card (ZMod N)ˣ`.
  have hfiber_card (v : (ZMod N)ˣ) :
      ((Finset.univ.filter (fun u : (ZMod (d_s * N))ˣ => φ_u u = v)).card : ℂ) =
        (((Nat.totient (d_s * N) : ℝ) / (Nat.totient N : ℝ)) : ℂ) := by
    obtain ⟨u₀, rfl⟩ := hφ_surj v
    have hcard_eq :
        (Finset.univ.filter (fun u : (ZMod (d_s * N))ˣ => φ_u u = φ_u u₀)).card =
          (Finset.univ.filter (fun u : (ZMod (d_s * N))ˣ => φ_u u = 1)).card := by
      refine Finset.card_bij (fun u _ => u * u₀⁻¹) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [map_mul, map_inv, hu, mul_inv_cancel]
      · intro a _ b _ hab; exact mul_right_cancel hab
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨k * u₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hk, one_mul]
    have htot_eq :
        Fintype.card (ZMod (d_s * N))ˣ =
          Fintype.card (ZMod N)ˣ * (Finset.univ.filter (fun u : (ZMod (d_s * N))ˣ => φ_u u = 1)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (d_s * N))ˣ))
        (t := (Finset.univ : Finset (ZMod N)ˣ)) (f := φ_u) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h1
      rw [h1]
      have hconst : ∀ y ∈ (Finset.univ : Finset (ZMod N)ˣ),
          (Finset.univ.filter (fun u => φ_u u = y)).card =
            (Finset.univ.filter (fun u => φ_u u = 1)).card := by
        intro y _
        obtain ⟨uy, rfl⟩ := hφ_surj y
        refine Finset.card_bij (fun u _ => u * uy⁻¹) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [map_mul, map_inv, hu, mul_inv_cancel]
        · intro a _ b _ hab; exact mul_right_cancel hab
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨k * uy, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hk, one_mul]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at htot_eq
    rw [hcard_eq]
    have hφN_ne : (Nat.totient N : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hNpos).ne'
    have hreal :
        ((Finset.univ.filter (fun u : (ZMod (d_s * N))ˣ => φ_u u = 1)).card : ℝ) =
          (Nat.totient (d_s * N) : ℝ) / (Nat.totient N : ℝ) := by
      rw [eq_div_iff hφN_ne, mul_comm]
      exact_mod_cast htot_eq.symm
    exact_mod_cast hreal
  unfold kloostermanSum
  have hgrp := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod (d_s * N))ˣ))
    (t := (Finset.univ : Finset (ZMod N)ˣ)) (g := φ_u) (fun _ _ => Finset.mem_univ _)
    (f := fun u => ZMod.stdAddChar ((((d_s : ℤ) * a : ℤ) : ZMod (d_s * N)) * (u : ZMod (d_s * N)) +
      (((d_s : ℤ) * b : ℤ) : ZMod (d_s * N)) * (↑u⁻¹ : ZMod (d_s * N))))
  rw [← hgrp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcongr :
      (∑ u ∈ Finset.univ.filter (fun u => φ_u u = v),
        ZMod.stdAddChar ((((d_s : ℤ) * a : ℤ) : ZMod (d_s * N)) * (u : ZMod (d_s * N)) +
          (((d_s : ℤ) * b : ℤ) : ZMod (d_s * N)) * (↑u⁻¹ : ZMod (d_s * N)))) =
      ∑ _u ∈ Finset.univ.filter (fun u => φ_u u = v),
        ZMod.stdAddChar ((a : ZMod N) * (v : ZMod N) + (b : ZMod N) * (↑v⁻¹ : ZMod N)) :=
    Finset.sum_congr rfl fun u hu => by
      rw [hphase u, (Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card v]


end Bfi47Spec.Watt
end
