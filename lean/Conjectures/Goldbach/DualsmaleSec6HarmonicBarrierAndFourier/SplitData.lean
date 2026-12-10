import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TractDensity
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner1
import Mathlib.Data.List.Sort

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

/-- Sorted outer/inner critical-point split with mean-normalized outer reciprocals `α` and
    rescaled inner sites `x`, shared by Regimes 1, 2, and 3. -/
structure Sec6SplitData (d : ℕ) (c : Fin (d - 1) → ℂ) (A_d u₀ : ℂ) where
  N : ℕ
  k : ℕ
  hNk : N + k + 1 = d
  hd_ge2 : 2 ≤ d
  hd_big : (10 : ℝ) ^ 100 ≤ (d : ℝ)
  hN_ge : (1 - 2 * (10 : ℝ)⁻¹ ^ 40) * (d : ℝ) ≤ (N : ℝ)
  hk_le : (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ)
  hN_ge2 : 2 ≤ N
  eG : Fin N ≃ {j : Fin (d - 1) // (d : ℝ) / 2 ≤ ‖c j‖}
  eB : Fin k ≃ {j : Fin (d - 1) // ‖c j‖ < (d : ℝ) / 2}
  μ₁ : ℂ
  hμ₁_ne : μ₁ ≠ 0
  hμ₁_close : ‖((d : ℕ) : ℂ) * u₀ * μ₁ - 1‖ ≤ 2 * (10 : ℝ)⁻¹ ^ 10
  hμ₁_lo : (99 / 100 : ℝ) / (N : ℝ) ≤ ‖μ₁‖
  hμ₁_hi : ‖μ₁‖ ≤ (101 / 100 : ℝ) / (N : ℝ)
  α : Fin N → ℂ
  x : Fin k → ℂ
  hα_def : ∀ l : Fin N, α l = (c (eG l).1)⁻¹ / μ₁
  hx_def : ∀ i : Fin k, x i = μ₁ * c (eB i).1
  hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1
  hα_bdd : ∀ l : Fin N, ‖α l‖ ≤ 3
  hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 19
  hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ (10 : ℝ)⁻¹ ^ 19
  hx_ne : ∀ i : Fin k, x i ≠ 0
  hx_hi : ∀ i : Fin k, ‖x i‖ ≤ 2 / 3
  hx_r : ∀ i : Fin k, (7 * Real.exp (8 * (10 : ℝ) ^ 16)) / (N : ℝ) ≤ ‖x i‖
  hsqrt_sorted : ∀ j : Fin k, (1 / 400 : ℝ) * ((j.1 : ℝ) + 1) ^ 2 / (N : ℝ) ≤ (N : ℝ) * ‖x j‖
  hG_eq : ∀ z : ℂ, factoredAntideriv α x z = μ₁ * normalizedEval d c (z / μ₁)
  hG_inner_weak : ∀ i : Fin k, (N : ℝ) * ‖factoredAntideriv α x (x i)‖ ≤ ‖x i‖
  hG_outer_weak : ∀ j : Fin N,
    ((N + k + 1 : ℕ) : ℝ) *
      ‖∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * (α j)⁻¹) * innerProd x ((t : ℂ) * (α j)⁻¹)‖ ≤ 1
  hv_pos_of_k0 : k = 0 → 0 < ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
  hex_jK : ∃ jK : Fin N, ‖α jK - 1‖ ≤ (10 : ℝ)⁻¹ ^ 5 ∧ ‖normalizedEval d c (c (eG jK).1) - A_d‖ < Real.exp (-100)

private lemma exists_sorted_equiv {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i j : Fin (Fintype.card α), i ≤ j → f (e i) ≤ f (e j) := by
  classical
  let l0 : List α := (Finset.univ : Finset α).toList
  let r : α → α → Bool := fun a b => decide (f a ≤ f b)
  let l : List α := l0.mergeSort r
  have hl_perm : l.Perm l0 := List.mergeSort_perm l0 r
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hl_mem : ∀ a : α, a ∈ l := fun a => hl_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a))
  have hl_len : l.length = Fintype.card α :=
    hl_perm.length_eq.trans (by rw [Finset.length_toList, Finset.card_univ])
  have hl_sorted_b : l.Pairwise (fun a b => r a b = true) :=
    List.pairwise_mergeSort (le := r)
      (fun a b c hab hbc => by
        dsimp [r] at hab hbc ⊢
        exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        dsimp [r]
        rcases le_total (f a) (f b) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      l0
  have hl_sorted : l.Pairwise (fun a b => f a ≤ f b) :=
    hl_sorted_b.imp (fun {a b} h => of_decide_eq_true h)
  let e0 : Fin l.length ≃ α := Equiv.ofBijective (fun i => l.get i) (by
    constructor
    · intro i j hij
      exact (List.nodup_iff_injective_get.mp hl_nodup) hij
    · intro a
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hl_mem a)
      exact ⟨i, hi⟩)
  let e : Fin (Fintype.card α) ≃ α := (finCongr hl_len.symm).trans e0
  refine ⟨e, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hlt' : ((finCongr hl_len.symm) i).1 < ((finCongr hl_len.symm) j).1 := hlt
    exact (List.pairwise_iff_get.mp hl_sorted) _ _ hlt'

set_option maxHeartbeats 1600000 in
theorem build_sec6_split_data
    {d : ℕ} (hd : Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) ≤ d)
    (c : Fin (d - 1) → ℂ) (A_d u₀ : ℂ)
    (hc_ne : ∀ j : Fin (d - 1), c j ≠ 0)
    (hnot_eq : ∃ i j : Fin (d - 1), c i ≠ c j)
    (hA : ‖A_d‖ = 1)
    (hweak : ∀ j : Fin (d - 1), ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (hsqrt : ∀ r : ℝ, 0 < r →
      ((Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ r)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * r))
    (hu₀ : ‖u₀‖ = 1)
    (hvarG : Finset.sum (Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖))
      (fun j => ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2) ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ))
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16))))
    (hclear : ∀ j : Fin (d - 1), 2 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) < ‖c j‖) :
    Nonempty (Sec6SplitData d c A_d u₀) := by
  classical
  have hd_big : (10 : ℝ) ^ 100 ≤ (d : ℝ) := by
    have h1 : (10 : ℝ) ^ 15 ≤ 121 * (10 : ℝ) ^ 15 := by norm_num
    have h2 : (10 : ℝ) ^ 15 ≤ Real.exp (121 * (10 : ℝ) ^ 15) := by
      linarith [Real.add_one_le_exp (121 * (10 : ℝ) ^ 15)]
    have h3 : (10 : ℝ) ^ 100 ≤ Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)) := by
      have ha : (10 : ℝ) ^ 10 ≤ Real.exp ((10 : ℝ) ^ 10) := by
        linarith [Real.add_one_le_exp ((10 : ℝ) ^ 10)]
      have h10 : Real.exp (10 * (10 : ℝ) ^ 10) = (Real.exp ((10 : ℝ) ^ 10)) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hle : 10 * (10 : ℝ) ^ 10 ≤ Real.exp (121 * (10 : ℝ) ^ 15) := by linarith
      calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 10) ^ 10 := by norm_num
        _ ≤ (Real.exp ((10 : ℝ) ^ 10)) ^ 10 := pow_le_pow_left₀ (by positivity) ha 10
        _ = Real.exp (10 * (10 : ℝ) ^ 10) := h10.symm
        _ ≤ Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)) := Real.exp_le_exp.mpr hle
    have h4 : (10 : ℝ) ^ 100 ≤ Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) := by
      linarith [Real.add_one_le_exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))]
    have h5 : (Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hd
    linarith [Nat.le_ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))))]
  have hd_ge2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨hk_dens, K_tgt, hK_tgt_spec, hK_tgt_card⟩ := sec6_inner_count_le hd c A_d hc_ne hA hweak happrox hclear
  let B_set : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => ‖c j‖ < (d : ℝ) / 2)
  let G_set : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => (d : ℝ) / 2 ≤ ‖c j‖)
  set k : ℕ := B_set.card
  set N : ℕ := G_set.card
  have hB_compl : G_set = Finset.univ.filter (fun j => ¬ ‖c j‖ < (d : ℝ) / 2) := by
    ext j; simp [G_set, not_lt]
  have hNk_sub : N + k = d - 1 := by
    have hdisj : Disjoint G_set B_set := Finset.disjoint_left.mpr fun j hjG hjB => by
      have h1 := (Finset.mem_filter.mp hjG).2
      have h2 := (Finset.mem_filter.mp hjB).2
      linarith
    have hunion : G_set ∪ B_set = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, G_set, B_set]
      exact le_or_gt ((d : ℝ) / 2) ‖c j‖
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    dsimp [N, k]; omega
  have hNk : N + k + 1 = d := by omega
  have hk_le : (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ) := hk_dens
  have hN_ge : (1 - 2 * (10 : ℝ)⁻¹ ^ 40) * (d : ℝ) ≤ (N : ℝ) := by
    have hsum : (N : ℝ) + (k : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hNk
    have h1d : (1 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ) := by linarith
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_d : (N : ℝ) ≤ (d : ℝ) := by
    have : N ≤ d := by omega
    exact_mod_cast this
  have hcardG : Fintype.card {j : Fin (d - 1) // (d : ℝ) / 2 ≤ ‖c j‖} = N := by
    rw [Fintype.card_subtype]
  have hcardB : Fintype.card {j : Fin (d - 1) // ‖c j‖ < (d : ℝ) / 2} = k := by
    rw [Fintype.card_subtype]
  let eG : Fin N ≃ {j : Fin (d - 1) // (d : ℝ) / 2 ≤ ‖c j‖} :=
    (finCongr hcardG.symm).trans (Fintype.equivFin _).symm
  obtain ⟨eB0, heB0_mono⟩ := exists_sorted_equiv (fun j : {j : Fin (d - 1) // ‖c j‖ < (d : ℝ) / 2} => ‖c j.1‖)
  let eB : Fin k ≃ {j : Fin (d - 1) // ‖c j‖ < (d : ℝ) / 2} :=
    (finCongr hcardB.symm).trans eB0
  have heB_mono : ∀ i j : Fin k, i ≤ j → ‖c (eB i).1‖ ≤ ‖c (eB j).1‖ := fun i j hij =>
    heB0_mono ((finCongr hcardB.symm) i) ((finCongr hcardB.symm) j) hij
  let μ₁ : ℂ := ((N : ℂ)⁻¹) * ∑ l : Fin N, (c (eG l).1)⁻¹
  -- Relate sum over `Fin N` via `eG` to sum over `G_set`:
  have hsumG_eq : ∀ {M : Type} [AddCommMonoid M] (f : Fin (d - 1) → M),
      ∑ l : Fin N, f (eG l).1 = ∑ j ∈ G_set, f j := by
    intro M _ f
    refine Finset.sum_bij (fun l _ => (eG l).1) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eG l).2⟩
    · intro l₁ _ l₂ _ heq; exact eG.injective (Subtype.ext heq)
    · intro j hj
      have hj' : (d : ℝ) / 2 ≤ ‖c j‖ := (Finset.mem_filter.mp hj).2
      exact ⟨eG.symm ⟨j, hj'⟩, Finset.mem_univ _, by simp⟩
    · intro _ _; rfl
  have hvarG_eG : ∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ) := by
    have h1 : ∑ j ∈ G_set, ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ) := hvarG
    rw [← hsumG_eq (fun j => ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2)] at h1
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; congr 1
    have hc0 := hc_ne (eG l).1
    have hd0 : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hc0, hd0]
  have hμ₁_close : ‖((d : ℕ) : ℂ) * u₀ * μ₁ - 1‖ ≤ 2 * (10 : ℝ)⁻¹ ^ 10 := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : ((d : ℕ) : ℂ) * u₀ * μ₁ - 1 =
        ((N : ℂ)⁻¹) * ∑ l : Fin N, (((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1) := by
      dsimp [μ₁]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hN_ne, ← Finset.mul_sum]
      ring
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    have hcs : (∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖) ^ 2 ≤
        (N : ℝ) * ∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun l => ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hsq_le : (∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖) ^ 2 ≤
        ((10 : ℝ)⁻¹ ^ 10 * (d : ℝ)) ^ 2 := by
      calc (∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖) ^ 2
          ≤ (N : ℝ) * (((10 : ℝ)⁻¹ ^ 20) * (d : ℝ)) :=
            hcs.trans (mul_le_mul_of_nonneg_left hvarG_eG hN_pos.le)
        _ ≤ (d : ℝ) * (((10 : ℝ)⁻¹ ^ 20) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_le_d (by positivity)
        _ = ((10 : ℝ)⁻¹ ^ 10 * (d : ℝ)) ^ 2 := by ring
    have hsum_le : ∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖ ≤ (10 : ℝ)⁻¹ ^ 10 * (d : ℝ) := by
      nlinarith only [hsq_le, Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
        (fun l _ => norm_nonneg (((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1)), hd_pos]
    have htri : ‖∑ l : Fin N, (((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1)‖ ≤ (10 : ℝ)⁻¹ ^ 10 * (d : ℝ) :=
      (norm_sum_le _ _).trans hsum_le
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1)‖
        ≤ (N : ℝ)⁻¹ * ((10 : ℝ)⁻¹ ^ 10 * (d : ℝ)) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hN_pos.le)
      _ ≤ 2 * (10 : ℝ)⁻¹ ^ 10 := by
          rw [← div_eq_inv_mul, div_le_iff₀ hN_pos]; linarith
  have hduμ_lo : (999 / 1000 : ℝ) ≤ ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (((d : ℕ) : ℂ) * u₀ * μ₁)
    rw [norm_one, norm_sub_rev] at h1; linarith
  have hduμ_hi : ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ ≤ (1001 / 1000 : ℝ) := by
    have h1 := norm_sub_norm_le (((d : ℕ) : ℂ) * u₀ * μ₁) (1 : ℂ)
    rw [norm_one] at h1; linarith
  have hduμ_eq : ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ = (d : ℝ) * ‖μ₁‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, hu₀, mul_one]
  have hμ₁_pos : 0 < ‖μ₁‖ := by nlinarith only [hduμ_lo, hduμ_eq, hd_pos]
  have hμ₁_ne : μ₁ ≠ 0 := norm_pos_iff.mp hμ₁_pos
  have hμ₁_lo_d : (999 / 1000 : ℝ) / (d : ℝ) ≤ ‖μ₁‖ := by
    rw [div_le_iff₀ hd_pos]; linarith
  have hμ₁_hi_d : ‖μ₁‖ ≤ (1001 / 1000 : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; linarith
  have hμ₁_lo : (99 / 100 : ℝ) / (N : ℝ) ≤ ‖μ₁‖ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : (999 / 1000 : ℝ) ≤ (d : ℝ) * ‖μ₁‖ := by linarith
    have h2 : (99 / 100 : ℝ) * (d : ℝ) ≤ (999 / 1000 : ℝ) * (N : ℝ) := by linarith
    nlinarith only [h1, h2, hd_pos, hN_pos, hμ₁_pos]
  have hμ₁_hi : ‖μ₁‖ ≤ (101 / 100 : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have h1 : (d : ℝ) * ‖μ₁‖ ≤ (1001 / 1000 : ℝ) := by linarith
    nlinarith only [h1, hN_le_d, hμ₁_pos]
  let α : Fin N → ℂ := fun l => (c (eG l).1)⁻¹ / μ₁
  let x : Fin k → ℂ := fun i => μ₁ * c (eB i).1
  have hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1 := by
    dsimp [α]; rw [← Finset.sum_div, mul_div_assoc']; exact div_self hμ₁_ne
  have hα_bdd : ∀ l : Fin N, ‖α l‖ ≤ 3 := fun l => by
    dsimp [α]; rw [norm_div, norm_inv]
    have hc_lo : (d : ℝ) / 2 ≤ ‖c (eG l).1‖ := (eG l).2
    have hmul : (999 / 2000 : ℝ) ≤ ‖c (eG l).1‖ * ‖μ₁‖ := by
      have h1 : (d : ℝ) / 2 * ((999 / 1000 : ℝ) / (d : ℝ)) ≤ ‖c (eG l).1‖ * ‖μ₁‖ :=
        mul_le_mul hc_lo hμ₁_lo_d (by positivity) (by positivity)
      have h2 : (d : ℝ) / 2 * ((999 / 1000 : ℝ) / (d : ℝ)) = 999 / 2000 := by
        field_simp [hd_pos.ne']; ring
      linarith
    rw [div_le_iff₀ hμ₁_pos, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hc_ne _))]
    nlinarith only [hmul]
  have hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 19 := by
    -- Mean-minimality: `∑ ‖α l - 1‖² ≤ ∑ ‖α l - w‖²` for `w = (((d : ℕ) : ℂ) * u₀ * μ₁)⁻¹`!
    let w0 : ℂ := (((d : ℕ) : ℂ) * u₀ * μ₁)⁻¹
    have hmin : ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ ∑ l : Fin N, ‖α l - w0‖ ^ 2 := by
      have hsum0 : ∑ l : Fin N, (α l - 1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h1 := congrArg (fun z : ℂ => (N : ℂ) * z) hmean
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1
        rw [h1, sub_self]
      have hexp : ∀ l : Fin N, ‖α l - w0‖ ^ 2 =
          ‖α l - 1‖ ^ 2 + 2 * ((α l - 1) * star (1 - w0)).re + ‖1 - w0‖ ^ 2 := fun l => by
        have hspl : α l - w0 = (α l - 1) + (1 - w0) := by ring
        rw [hspl, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hsum0,
        zero_mul, Complex.zero_re, mul_zero, add_zero]
      have hnn : 0 ≤ ∑ _l : Fin N, ‖1 - w0‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
    have hduμ_ne : ((d : ℕ) : ℂ) * u₀ * μ₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hterm : ∀ l : Fin N, ‖α l - w0‖ ^ 2 =
        ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖ ^ 2 / ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ ^ 2 := fun l => by
      have heq : α l - w0 = (((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1) / (((d : ℕ) : ℂ) * u₀ * μ₁) := by
        have hd_c_ne : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (by rw [hu₀]; norm_num)
        rw [show α l = (c (eG l).1)⁻¹ / μ₁ from rfl, show w0 = (((d : ℕ) : ℂ) * u₀ * μ₁)⁻¹ from rfl]
        field_simp [hμ₁_ne, hduμ_ne, hd_c_ne, hu₀_ne]
      rw [heq, norm_div, div_pow]
    have hsum_w : ∑ l : Fin N, ‖α l - w0‖ ^ 2 ≤ 2 * ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ) := by
      simp_rw [hterm, ← Finset.sum_div]
      have hden : (1 / 2 : ℝ) ≤ ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ ^ 2 := by nlinarith only [hduμ_lo]
      calc (∑ l : Fin N, ‖((d : ℕ) : ℂ) * u₀ * (c (eG l).1)⁻¹ - 1‖ ^ 2) / ‖((d : ℕ) : ℂ) * u₀ * μ₁‖ ^ 2
          ≤ (((10 : ℝ)⁻¹ ^ 20) * (d : ℝ)) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hvarG_eG (by norm_num) hden
        _ = 2 * ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ) := by ring
    rw [← div_eq_inv_mul, div_le_iff₀ hN_pos]
    have h1 := hmin.trans hsum_w
    linarith
  have hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ (10 : ℝ)⁻¹ ^ 19 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (α l - 1) ^ 2‖
        ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖(α l - 1) ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ = (N : ℝ)⁻¹ * ∑ l : Fin N, ‖α l - 1‖ ^ 2 := by simp_rw [norm_pow]
      _ ≤ (10 : ℝ)⁻¹ ^ 19 := hv_le
  have hx_ne : ∀ i : Fin k, x i ≠ 0 := fun i => mul_ne_zero hμ₁_ne (hc_ne (eB i).1)
  have hx_hi : ∀ i : Fin k, ‖x i‖ ≤ 2 / 3 := fun i => by
    dsimp [x]; rw [norm_mul]
    have hlt : ‖c (eB i).1‖ < (d : ℝ) / 2 := (eB i).2
    calc ‖μ₁‖ * ‖c (eB i).1‖ ≤ ((1001 / 1000 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) :=
          mul_le_mul hμ₁_hi_d hlt.le (norm_nonneg _) (by positivity)
      _ = 1001 / 2000 := by field_simp [hd_pos.ne']; ring
      _ ≤ 2 / 3 := by norm_num
  have hx_r : ∀ i : Fin k, (7 * Real.exp (8 * (10 : ℝ) ^ 16)) / (N : ℝ) ≤ ‖x i‖ := fun i => by
    dsimp [x]; rw [norm_mul]
    have hcl := hclear (eB i).1
    have h1 : (99 / 100 : ℝ) / (N : ℝ) * (8 * Real.exp (8 * (10 : ℝ) ^ 16)) ≤ ‖μ₁‖ * ‖c (eB i).1‖ :=
      mul_le_mul hμ₁_lo (by linarith) (by positivity) (by positivity)
    have h2 : (7 * Real.exp (8 * (10 : ℝ) ^ 16)) / (N : ℝ) ≤
        (99 / 100 : ℝ) / (N : ℝ) * (8 * Real.exp (8 * (10 : ℝ) ^ 16)) := by
      have he : 0 < Real.exp (8 * (10 : ℝ) ^ 16) := Real.exp_pos _
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) he.le
    linarith
  have hsqrt_sorted : ∀ j : Fin k, (1 / 400 : ℝ) * ((j.1 : ℝ) + 1) ^ 2 / (N : ℝ) ≤ (N : ℝ) * ‖x j‖ := by
    intro j
    set r0 : ℝ := ‖c (eB j).1‖
    have hr0_pos : 0 < r0 := norm_pos_iff.mpr (hc_ne _)
    have hcnt := hsqrt r0 hr0_pos
    -- Every `i : Fin k` with `i ≤ j` satisfies `‖c (eB i).1‖ ≤ r0`:
    have hinj : (Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1)).card ≤
        (Finset.univ.filter (fun m : Fin (d - 1) => ‖c m‖ ≤ r0)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (eB i).1) ?_ ?_
      · intro i hi
        have hij : i ≤ j := (Finset.mem_filter.mp hi).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heB_mono i j hij⟩)
      · intro i₁ _ i₂ _ heq; exact eB.injective (Subtype.ext heq)
    have hcard_le : j.1 + 1 ≤ (Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1)).card := by
      have hsub : (Finset.range (j.1 + 1)).attach.image (fun m => (⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩ : Fin k)) ⊆
          Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
        have hm : m.1 < j.1 + 1 := Finset.mem_range.mp m.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      have hcard_im : ((Finset.range (j.1 + 1)).attach.image
          (fun m => (⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩ : Fin k))).card = j.1 + 1 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact hcard_im ▸ Finset.card_le_card hsub
    have hj_le_sqrt : ((j.1 : ℝ) + 1) ≤ 14 * Real.sqrt ((d : ℝ) * r0) := by
      have hnat : ((j.1 + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter (fun m : Fin (d - 1) => ‖c m‖ ≤ r0)).card : ℝ) := by
        exact_mod_cast le_trans hcard_le hinj
      push_cast at hnat; linarith
    have hsq : ((j.1 : ℝ) + 1) ^ 2 ≤ 196 * ((d : ℝ) * r0) := by
      have h1 := pow_le_pow_left₀ (by positivity) hj_le_sqrt 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; norm_num at h1; linarith
    have hNx_ge : (99 / 100 : ℝ) * r0 ≤ (N : ℝ) * ‖x j‖ := by
      dsimp [x]; rw [norm_mul, ← mul_assoc]
      have h1 : (99 / 100 : ℝ) ≤ (N : ℝ) * ‖μ₁‖ := by rwa [div_le_iff₀ hN_pos, mul_comm] at hμ₁_lo
      exact mul_le_mul_of_nonneg_right h1 hr0_pos.le
    have h400 : (1 / 400 : ℝ) * ((j.1 : ℝ) + 1) ^ 2 / (N : ℝ) ≤ (99 / 100 : ℝ) * r0 := by
      rw [div_le_iff₀ hN_pos]
      have hd_le_2N : (d : ℝ) ≤ (11 / 10 : ℝ) * (N : ℝ) := by linarith
      have h1 : 196 * ((d : ℝ) * r0) ≤ 196 * ((11 / 10 : ℝ) * (N : ℝ) * r0) := by
        nlinarith only [hd_le_2N, hr0_pos]
      nlinarith only [hsq, h1]
    linarith
  -- Exact identity: `factoredAntideriv α x z = μ₁ * normalizedEval d c (z / μ₁)`!
  have hprod_split : ∀ z : ℂ,
      (∏ j : Fin (d - 1), (1 - z / (μ₁ * c j))) = outerProd α z * innerProd x z := by
    intro z
    have hpart : (∏ j : Fin (d - 1), (1 - z / (μ₁ * c j))) =
        (∏ j ∈ G_set, (1 - z / (μ₁ * c j))) * (∏ j ∈ B_set, (1 - z / (μ₁ * c j))) := by
      rw [hB_compl, mul_comm]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => ‖c j‖ < (d : ℝ) / 2) _).symm
    rw [hpart]
    congr 1
    · unfold outerProd
      rw [eq_comm]
      refine Finset.prod_bij (fun l _ => (eG l).1) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eG l).2⟩
      · intro l₁ _ l₂ _ heq; exact eG.injective (Subtype.ext heq)
      · intro j hj
        have hj' : (d : ℝ) / 2 ≤ ‖c j‖ := (Finset.mem_filter.mp hj).2
        exact ⟨eG.symm ⟨j, hj'⟩, Finset.mem_univ _, by simp⟩
      · intro l _
        dsimp [α]; congr 1
        have hc0 := hc_ne (eG l).1
        field_simp [hc0, hμ₁_ne]
    · unfold innerProd
      rw [eq_comm]
      refine Finset.prod_bij (fun i _ => (eB i).1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eB i).2⟩
      · intro i₁ _ i₂ _ heq; exact eB.injective (Subtype.ext heq)
      · intro j hj
        have hj' : ‖c j‖ < (d : ℝ) / 2 := (Finset.mem_filter.mp hj).2
        exact ⟨eB.symm ⟨j, hj'⟩, Finset.mem_univ _, by simp⟩
      · intro i _; rfl
  have hG_eq : ∀ z : ℂ, factoredAntideriv α x z = μ₁ * normalizedEval d c (z / μ₁) := by
    intro z
    unfold factoredAntideriv normalizedEval criticalQuotient
    have hd_sub : ((d - 1 + 1 : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by congr 1; omega
    have hd_ne : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hd_sub]
    have hcoeff : μ₁ * (z / μ₁ / ((d : ℕ) : ℂ) * (((d : ℕ) : ℂ) *
        ∫ t in (0 : ℝ)..1, ∏ j : Fin (d - 1), (1 - (t : ℂ) * (z / μ₁ / c j)))) =
        z * ∫ t in (0 : ℝ)..1, ∏ j : Fin (d - 1), (1 - (t : ℂ) * (z / μ₁ / c j)) := by
      field_simp [hμ₁_ne, hd_ne]
    rw [hcoeff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hrew : (∏ j : Fin (d - 1), (1 - (t : ℂ) * (z / μ₁ / c j))) =
        outerProd α ((t : ℂ) * z) * innerProd x ((t : ℂ) * z) := by
      rw [← hprod_split ((t : ℂ) * z)]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; field_simp [hμ₁_ne, hc_ne j]
    rw [hrew]; ring
  have hG_inner_weak : ∀ i : Fin k, (N : ℝ) * ‖factoredAntideriv α x (x i)‖ ≤ ‖x i‖ := by
    intro i
    rw [hG_eq (x i), show x i / μ₁ = c (eB i).1 by dsimp [x]; field_simp [hμ₁_ne], norm_mul]
    have hw := hweak (eB i).1
    have h1 : (N : ℝ) * (‖μ₁‖ * ‖normalizedEval d c (c (eB i).1)‖) ≤
        (N : ℝ) * (‖μ₁‖ * (‖c (eB i).1‖ / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hN_pos.le
    have h2 : (N : ℝ) * (‖μ₁‖ * (‖c (eB i).1‖ / (d : ℝ))) = ((N : ℝ) / (d : ℝ)) * ‖x i‖ := by
      rw [show x i = μ₁ * c (eB i).1 from rfl, norm_mul (a := μ₁) (b := c (eB i).1)]; ring
    have hNd : (N : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hN_le_d
    nlinarith only [h1, h2, hNd, norm_nonneg (x i)]
  have hG_outer_weak : ∀ j : Fin N,
      ((N + k + 1 : ℕ) : ℝ) *
        ‖∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * (α j)⁻¹) * innerProd x ((t : ℂ) * (α j)⁻¹)‖ ≤ 1 := by
    intro j
    set β : ℂ := (α j)⁻¹
    have hβ_eq : β / μ₁ = c (eG j).1 := by
      dsimp [β, α]; field_simp [hμ₁_ne, hc_ne (eG j).1]
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, zero_div] at hβ_eq; exact hc_ne (eG j).1 hβ_eq.symm
    set I : ℂ := ∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)
    have hG_fac : factoredAntideriv α x β = β * I := by
      unfold factoredAntideriv
      dsimp [I]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have hI_eq : ‖I‖ = ‖normalizedEval d c (c (eG j).1)‖ / ‖c (eG j).1‖ := by
      have h1 : β * I = μ₁ * normalizedEval d c (c (eG j).1) := by
        have := hG_eq β; rwa [hG_fac, hβ_eq] at this
      have hβc : β = μ₁ * c (eG j).1 := by rw [← hβ_eq]; field_simp [hμ₁_ne]
      have h4 : c (eG j).1 * I = normalizedEval d c (c (eG j).1) :=
        mul_left_cancel₀ hμ₁_ne (by rw [← mul_assoc, ← hβc]; exact h1)
      have h2 : I = normalizedEval d c (c (eG j).1) / c (eG j).1 :=
        (eq_div_iff (hc_ne (eG j).1)).mpr (by rw [mul_comm]; exact h4)
      rw [h2, norm_div]
    rw [hNk, hI_eq]
    have hw := hweak (eG j).1
    have hc_pos : 0 < ‖c (eG j).1‖ := norm_pos_iff.mpr (hc_ne _)
    calc (d : ℝ) * (‖normalizedEval d c (c (eG j).1)‖ / ‖c (eG j).1‖)
        ≤ (d : ℝ) * ((‖c (eG j).1‖ / (d : ℝ)) / ‖c (eG j).1‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hc_pos.le) hd_pos.le
      _ = 1 := by field_simp [hd_pos.ne', hc_pos.ne']
  have hv_pos_of_k0 : k = 0 → 0 < ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 := by
    intro hk0
    have hsum_nn : 0 ≤ ∑ l : Fin N, ‖α l - 1‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · exfalso
      have hall1 : ∀ l : Fin N, α l = 1 := fun l => by
        have h0 : ‖α l - 1‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm l (Finset.mem_univ l)
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have hallG : ∀ j : Fin (d - 1), (d : ℝ) / 2 ≤ ‖c j‖ := fun j => by
        by_contra hlt; push_neg at hlt
        have hjB : j ∈ B_set := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
        have hposB : 0 < B_set.card := Finset.card_pos.mpr ⟨j, hjB⟩
        exact absurd hk0 hposB.ne'
      rcases hnot_eq with ⟨i, j, hij⟩
      have hi1 := hall1 (eG.symm ⟨i, hallG i⟩)
      have hj1 := hall1 (eG.symm ⟨j, hallG j⟩)
      have hci : c i = μ₁⁻¹ := by
        have h1 : (c i)⁻¹ / μ₁ = 1 := by simpa [α] using hi1
        have h2 : (c i)⁻¹ = μ₁ := (div_eq_one_iff_eq hμ₁_ne).mp h1
        rw [← h2, inv_inv]
      have hcj : c j = μ₁⁻¹ := by
        have h1 : (c j)⁻¹ / μ₁ = 1 := by simpa [α] using hj1
        have h2 : (c j)⁻¹ = μ₁ := (div_eq_one_iff_eq hμ₁_ne).mp h1
        rw [← h2, inv_inv]
      exact hij (hci.trans hcj.symm)
    · exact mul_pos (inv_pos.mpr hN_pos) hpos
  -- Existence of `jK : Fin N` in `K_tgt` with `‖α jK - 1‖ ≤ 10⁻⁵` (by Markov on `hv_le` + `hK_tgt_card`)!
  have hex_jK : ∃ jK : Fin N, ‖α jK - 1‖ ≤ (10 : ℝ)⁻¹ ^ 5 ∧ ‖normalizedEval d c (c (eG jK).1) - A_d‖ < Real.exp (-100) := by
    let badV : Finset (Fin N) := Finset.univ.filter (fun l => (10 : ℝ)⁻¹ ^ 5 < ‖α l - 1‖)
    let badK : Finset (Fin N) := Finset.univ.filter (fun l => (eG l).1 ∉ K_tgt)
    have hbadV_le : (badV.card : ℝ) ≤ (10 : ℝ)⁻¹ ^ 9 * (N : ℝ) := by
      have hterm : ∀ l ∈ badV, ((10 : ℝ)⁻¹ ^ 10 : ℝ) ≤ ‖α l - 1‖ ^ 2 := fun l hl => by
        have hgt : (10 : ℝ)⁻¹ ^ 5 < ‖α l - 1‖ := (Finset.mem_filter.mp hl).2
        have h1 := pow_le_pow_left₀ (by positivity) hgt.le 2
        norm_num at h1 ⊢; linarith
      have hsum : (badV.card : ℝ) * (10 : ℝ)⁻¹ ^ 10 ≤ ∑ l : Fin N, ‖α l - 1‖ ^ 2 := by
        calc (badV.card : ℝ) * (10 : ℝ)⁻¹ ^ 10 = ∑ _l ∈ badV, ((10 : ℝ)⁻¹ ^ 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ l ∈ badV, ‖α l - 1‖ ^ 2 := Finset.sum_le_sum hterm
          _ ≤ ∑ l : Fin N, ‖α l - 1‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      have hsum_ub : ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 19 * (N : ℝ) := by
        have h1 := hv_le; rw [← div_eq_inv_mul, div_le_iff₀ hN_pos] at h1; exact h1
      have hcomb : (badV.card : ℝ) * (10 : ℝ)⁻¹ ^ 10 ≤ (10 : ℝ)⁻¹ ^ 19 * (N : ℝ) := hsum.trans hsum_ub
      norm_num at hcomb ⊢; linarith
    have hbadK_le : (badK.card : ℝ) ≤ (10 : ℝ)⁻¹ ^ 40 * (d : ℝ) := by
      have hinj : badK.card ≤ (Finset.univ \ K_tgt).card := by
        refine Finset.card_le_card_of_injOn (fun l => (eG l).1) ?_ ?_
        · intro l hl; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
        · intro l₁ _ l₂ _ heq; exact eG.injective (Subtype.ext heq)
      have hc : (Finset.univ \ K_tgt).card + K_tgt.card = d - 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K_tgt)
        simpa [Finset.card_univ, Fintype.card_fin] using h1
      have hnat : badK.card + K_tgt.card ≤ d := by omega
      have hR : (badK.card : ℝ) + (K_tgt.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    have hunion_lt : ((badV ∪ badK).card : ℝ) < (N : ℝ) := by
      have hu : ((badV ∪ badK).card : ℝ) ≤ (badV.card : ℝ) + (badK.card : ℝ) := by
        exact_mod_cast Finset.card_union_le badV badK
      linarith
    have hne : (Finset.univ \ (badV ∪ badK)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hc : N ≤ (badV ∪ badK).card := by
        have := Finset.card_le_card hempty; simpa [Finset.card_univ, Fintype.card_fin] using this
      have hcR : (N : ℝ) ≤ ((badV ∪ badK).card : ℝ) := by exact_mod_cast hc
      linarith
    rcases hne with ⟨jK, hjK⟩
    have hjK_not : jK ∉ badV ∪ badK := (Finset.mem_sdiff.mp hjK).2
    have hnotV : ¬ (10 : ℝ)⁻¹ ^ 5 < ‖α jK - 1‖ := fun h =>
      hjK_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnotK : (eG jK).1 ∈ K_tgt := by
      by_contra hnot
      exact hjK_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    exact ⟨jK, not_lt.mp hnotV, (hK_tgt_spec _ hnotK).1⟩
  exact ⟨{
    N := N
    k := k
    hNk := hNk
    hd_ge2 := hd_ge2
    hd_big := hd_big
    hN_ge := hN_ge
    hk_le := hk_le
    hN_ge2 := hN_ge2
    eG := eG
    eB := eB
    μ₁ := μ₁
    hμ₁_ne := hμ₁_ne
    hμ₁_close := hμ₁_close
    hμ₁_lo := hμ₁_lo
    hμ₁_hi := hμ₁_hi
    α := α
    x := x
    hα_def := fun _ => rfl
    hx_def := fun _ => rfl
    hmean := hmean
    hα_bdd := hα_bdd
    hv_le := hv_le
    hvc_le := hvc_le
    hx_ne := hx_ne
    hx_hi := hx_hi
    hx_r := hx_r
    hsqrt_sorted := hsqrt_sorted
    hG_eq := hG_eq
    hG_inner_weak := hG_inner_weak
    hG_outer_weak := hG_outer_weak
    hv_pos_of_k0 := hv_pos_of_k0
    hex_jK := hex_jK
  }⟩

end DualSmale.Sec6
end
