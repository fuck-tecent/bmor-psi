import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.P2Glue
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5aTract2
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5bGreenMarkov2
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Mathlib.Data.List.Sort

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

private lemma exists_sorted_equiv_local {α : Type*} [Fintype α] (f : α → ℝ) :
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

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hrt
  rw [Real.log_sqrt hx.le] at h1
  linarith

lemma sum_inv_sqrt_le (k : ℕ) :
    (∑ m ∈ Finset.range k, (1 : ℝ) / Real.sqrt ((m : ℝ) + 1)) ≤ 2 * Real.sqrt (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1_pos
    have hstep : (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤
        2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hrt_pos]
      have hsq1 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1_pos.le
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_nn
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)), hsq1, hsq0]
    linarith

lemma norm_one_sub_le_exp_re (w : ℂ) :
    ‖1 - w‖ ≤ Real.exp (-w.re + ‖w‖ ^ 2 / 2) := by
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
    ring
  have hexp : 1 - 2 * w.re + ‖w‖ ^ 2 ≤ Real.exp (-2 * w.re + ‖w‖ ^ 2) := by
    linarith [Real.add_one_le_exp (-2 * w.re + ‖w‖ ^ 2)]
  have hexp2 : Real.exp (-2 * w.re + ‖w‖ ^ 2) = (Real.exp (-w.re + ‖w‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  nlinarith [norm_nonneg (1 - w), (Real.exp_pos (-w.re + ‖w‖ ^ 2 / 2)).le, hsq, hexp, hexp2]

lemma exp_re_le_norm_one_sub {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    Real.exp (-w.re - 3 * ‖w‖ ^ 2) ≤ ‖1 - w‖ := by
  have hsq1 : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
    ring
  have hw_parts : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_le : w.re ≤ 1 / 4 := (Complex.re_le_norm w).trans hw
  have hre_ge : -(1 / 4 : ℝ) ≤ w.re := by
    have := neg_le_abs w.re
    have habs : |w.re| ≤ 1 / 4 := (Complex.abs_re_le_norm w).trans hw
    linarith
  have hpoly : 1 ≤ (1 - 2 * w.re + ‖w‖ ^ 2) * (1 + 2 * w.re + 6 * ‖w‖ ^ 2) := by
    have hid : (1 - 2 * w.re + ‖w‖ ^ 2) * (1 + 2 * w.re + 6 * ‖w‖ ^ 2) - 1 =
        4 * w.im ^ 2 + ‖w‖ ^ 2 * (3 - 10 * w.re + 6 * ‖w‖ ^ 2) := by
      linear_combination -4 * hw_parts
    have hnn1 : 0 ≤ 4 * w.im ^ 2 := by positivity
    have hnn2 : 0 ≤ ‖w‖ ^ 2 * (3 - 10 * w.re + 6 * ‖w‖ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ‖w‖])
    linarith
  have hexp_ge : 1 + 2 * w.re + 6 * ‖w‖ ^ 2 ≤ Real.exp (2 * w.re + 6 * ‖w‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * w.re + 6 * ‖w‖ ^ 2)]
  have hprod : 1 ≤ ‖1 - w‖ ^ 2 * Real.exp (2 * w.re + 6 * ‖w‖ ^ 2) := by
    have hnn_sq : 0 ≤ 1 - 2 * w.re + ‖w‖ ^ 2 := by rw [← hsq1]; exact sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hexp_ge hnn_sq
    have h2 := hpoly.trans h1
    rwa [← hsq1] at h2
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg (Real.exp (-w.re - 3 * ‖w‖ ^ 2)))
  have hcancel : Real.exp (2 * w.re + 6 * ‖w‖ ^ 2) * (Real.exp (-w.re - 3 * ‖w‖ ^ 2)) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 1; ring_nf
  rw [one_mul, mul_assoc, hcancel, mul_one] at hmul
  nlinarith [norm_nonneg (1 - w), (Real.exp_pos (-w.re - 3 * ‖w‖ ^ 2)).le, hmul]

lemma bad_set_neg_log_sum_le
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies (criticalPolynomial c)).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤
        14 * Real.sqrt ((d : ℝ) * s))
    {S : ℝ} (hS : 0 ≤ S)
    {B' : Finset (Fin (d - 1))}
    (hB_card : (B'.card : ℝ) ≤ 4 * Real.exp (-S) * (d : ℝ)) :
    ((d : ℝ)⁻¹) * (∑ j ∈ B', (-Real.log ‖c j / ((d : ℕ) : ℂ)‖)) ≤ 64 * Real.exp (-S / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : B'.card = 0
  · rw [Finset.card_eq_zero.mp hk0, Finset.sum_empty, mul_zero]
    positivity
  · set k : ℕ := B'.card
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    let SubB := {j : Fin (d - 1) // j ∈ B'}
    have hcard_SubB : Fintype.card SubB = k := Fintype.card_coe B'
    obtain ⟨e0, he0_mono⟩ := exists_sorted_equiv_local (fun a : SubB => ‖c a.1 / ((d : ℕ) : ℂ)‖)
    let e : Fin k ≃ SubB := (finCongr hcard_SubB.symm).trans e0
    have he_mono : ∀ i j : Fin k, i ≤ j →
        ‖c (e i).1 / ((d : ℕ) : ℂ)‖ ≤ ‖c (e j).1 / ((d : ℕ) : ℂ)‖ := fun i j hij =>
      he0_mono ((finCongr hcard_SubB.symm) i) ((finCongr hcard_SubB.symm) j) hij
    have hcount_fin : ∀ r : ℝ, 0 < r →
        ((Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ r)).card : ℝ) ≤
          14 * Real.sqrt ((d : ℝ) * r) := fun r hr => by
      have h1 := hcount r hr
      rw [criticalCopies_criticalPolynomial c hc_ne, Multiset.filter_map, Multiset.card_map] at h1
      exact h1
    have hitem_lo : ∀ i : Fin k,
        (((i.1 : ℝ) + 1) / (14 * (d : ℝ))) ^ 2 ≤ ‖c (e i).1 / ((d : ℕ) : ℂ)‖ := by
      intro i
      set ri : ℝ := ‖c (e i).1‖
      have hri_pos : 0 < ri := norm_pos_iff.mpr (hc_ne (e i).1)
      have hri_eq : ri = (d : ℝ) * ‖c (e i).1 / ((d : ℕ) : ℂ)‖ := by
        dsimp [ri]; rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hd_pos.ne']
      let emb : Fin (i.1 + 1) → Fin (d - 1) := fun m => (e ⟨m.1, lt_of_lt_of_le m.2 i.2⟩).1
      have hmaps : ∀ m ∈ (Finset.univ : Finset (Fin (i.1 + 1))),
          emb m ∈ Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ ri) := by
        intro m _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle : (⟨m.1, lt_of_lt_of_le m.2 i.2⟩ : Fin k) ≤ i := Nat.lt_succ_iff.mp m.2
        have hm := he_mono _ i hle
        rw [norm_div, norm_div, Complex.norm_natCast] at hm
        exact (div_le_div_iff_of_pos_right hd_pos).mp hm
      have hinj : ∀ m₁ ∈ (Finset.univ : Finset (Fin (i.1 + 1))),
          ∀ m₂ ∈ (Finset.univ : Finset (Fin (i.1 + 1))), emb m₁ = emb m₂ → m₁ = m₂ := by
        intro m₁ _ m₂ _ heq
        have hsub_eq : e ⟨m₁.1, lt_of_lt_of_le m₁.2 i.2⟩ = e ⟨m₂.1, lt_of_lt_of_le m₂.2 i.2⟩ :=
          Subtype.ext heq
        have hfin_eq := e.injective hsub_eq
        exact Fin.ext (Fin.mk.inj_iff.mp hfin_eq)
      have hcard_le : (Finset.univ : Finset (Fin (i.1 + 1))).card ≤
          (Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ ri)).card :=
        Finset.card_le_card_of_injOn emb hmaps hinj
      rw [Finset.card_univ, Fintype.card_fin] at hcard_le
      have hle_cnt : ((i.1 : ℝ) + 1) ≤ 14 * Real.sqrt ((d : ℝ) * ri) := by
        have hcast : ((i.1 + 1 : ℕ) : ℝ) ≤
            ((Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ ri)).card : ℝ) := by
          exact_mod_cast hcard_le
        push_cast at hcast
        exact hcast.trans (hcount_fin ri hri_pos)
      rw [hri_eq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq hd_pos.le] at hle_cnt
      have hdiv : ((i.1 : ℝ) + 1) / (14 * (d : ℝ)) ≤ Real.sqrt ‖c (e i).1 / ((d : ℕ) : ℂ)‖ := by
        rw [div_le_iff₀ (by positivity : 0 < 14 * (d : ℝ))]
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
      rwa [Real.sq_sqrt (norm_nonneg _)] at hsq
    have hsum_eq : (∑ j ∈ B', (-Real.log ‖c j / ((d : ℕ) : ℂ)‖)) =
        ∑ i : Fin k, (-Real.log ‖c (e i).1 / ((d : ℕ) : ℂ)‖) := by
      rw [← Finset.sum_attach B' (fun j => -Real.log ‖c j / ((d : ℕ) : ℂ)‖)]
      exact (Equiv.sum_comp e (fun a : SubB => -Real.log ‖c a.1 / ((d : ℕ) : ℂ)‖)).symm
    rw [hsum_eq]
    have hterm_le : ∀ i : Fin k, (-Real.log ‖c (e i).1 / ((d : ℕ) : ℂ)‖) ≤
        2 * Real.log (14 * (d : ℝ) / (k : ℝ)) + 4 * Real.sqrt (k : ℝ) / Real.sqrt ((i.1 : ℝ) + 1) := by
      intro i
      have hi1_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      have hbase_pos : 0 < ((i.1 : ℝ) + 1) / (14 * (d : ℝ)) := by positivity
      have hlog_ge := Real.log_le_log (sq_pos_of_pos hbase_pos) (hitem_lo i)
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_ge
      have hneg_le : -Real.log ‖c (e i).1 / ((d : ℕ) : ℂ)‖ ≤
          2 * Real.log (14 * (d : ℝ) / ((i.1 : ℝ) + 1)) := by
        have hinv : Real.log (14 * (d : ℝ) / ((i.1 : ℝ) + 1)) =
            -Real.log (((i.1 : ℝ) + 1) / (14 * (d : ℝ))) := by
          rw [← Real.log_inv, inv_div]
        linarith only [hlog_ge, hinv]
      have hsplit : Real.log (14 * (d : ℝ) / ((i.1 : ℝ) + 1)) =
          Real.log (14 * (d : ℝ) / (k : ℝ)) + Real.log ((k : ℝ) / ((i.1 : ℝ) + 1)) := by
        have hrew : 14 * (d : ℝ) / ((i.1 : ℝ) + 1) =
            (14 * (d : ℝ) / (k : ℝ)) * ((k : ℝ) / ((i.1 : ℝ) + 1)) := by
          field_simp [hk_rpos.ne', hi1_pos.ne']
        rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hlog2 : 2 * Real.log ((k : ℝ) / ((i.1 : ℝ) + 1)) ≤
          4 * Real.sqrt (k : ℝ) / Real.sqrt ((i.1 : ℝ) + 1) := by
        have h1 := log_le_two_sqrt (div_pos hk_rpos hi1_pos)
        rw [Real.sqrt_div hk_rpos.le, ← mul_div_assoc] at h1
        have h1m : 2 * (2 * Real.sqrt (k : ℝ) / Real.sqrt ((i.1 : ℝ) + 1)) =
            4 * Real.sqrt (k : ℝ) / Real.sqrt ((i.1 : ℝ) + 1) := by ring
        linarith only [h1, h1m]
      linarith only [hneg_le, hsplit, hlog2]
    have hsum_le1 : (∑ i : Fin k, (-Real.log ‖c (e i).1 / ((d : ℕ) : ℂ)‖)) ≤
        (k : ℝ) * (2 * Real.log (14 * (d : ℝ) / (k : ℝ))) +
        4 * Real.sqrt (k : ℝ) * (∑ m ∈ Finset.range k, (1 : ℝ) / Real.sqrt ((m : ℝ) + 1)) := by
      calc (∑ i : Fin k, (-Real.log ‖c (e i).1 / ((d : ℕ) : ℂ)‖))
          ≤ ∑ i : Fin k, (2 * Real.log (14 * (d : ℝ) / (k : ℝ)) +
              4 * Real.sqrt (k : ℝ) / Real.sqrt ((i.1 : ℝ) + 1)) :=
            Finset.sum_le_sum (fun i _ => hterm_le i)
        _ = (∑ _i : Fin k, 2 * Real.log (14 * (d : ℝ) / (k : ℝ))) +
            ∑ i : Fin k, 4 * Real.sqrt (k : ℝ) * ((1 : ℝ) / Real.sqrt ((i.1 : ℝ) + 1)) := by
            rw [Finset.sum_add_distrib]
            exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by ring)
        _ = (k : ℝ) * (2 * Real.log (14 * (d : ℝ) / (k : ℝ))) +
            4 * Real.sqrt (k : ℝ) * (∑ m ∈ Finset.range k, (1 : ℝ) / Real.sqrt ((m : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 : ℝ) / Real.sqrt ((m : ℝ) + 1)) k]
    have hpart2 : 4 * Real.sqrt (k : ℝ) * (∑ m ∈ Finset.range k, (1 : ℝ) / Real.sqrt ((m : ℝ) + 1)) ≤
        8 * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le k) (by positivity : 0 ≤ 4 * Real.sqrt (k : ℝ))
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_rpos.le
      nlinarith
    have hpart1 : ((d : ℝ)⁻¹) * ((k : ℝ) * (2 * Real.log (14 * (d : ℝ) / (k : ℝ)))) ≤
        32 * Real.exp (-S / 2) := by
      have hlg := log_le_two_sqrt (div_pos (by positivity : 0 < 14 * (d : ℝ)) hk_rpos)
      have h1 : ((d : ℝ)⁻¹) * ((k : ℝ) * (2 * Real.log (14 * (d : ℝ) / (k : ℝ)))) ≤
          4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ ((d : ℝ)⁻¹) * (2 * (k : ℝ)))
        linarith [show ((d : ℝ)⁻¹) * (2 * (k : ℝ)) * (2 * Real.sqrt (14 * (d : ℝ) / (k : ℝ))) =
          4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ)) by ring,
          show ((d : ℝ)⁻¹) * (2 * (k : ℝ)) * Real.log (14 * (d : ℝ) / (k : ℝ)) =
          ((d : ℝ)⁻¹) * ((k : ℝ) * (2 * Real.log (14 * (d : ℝ) / (k : ℝ)))) by ring]
      have hsq_id : (4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ))) ^ 2 =
          224 * ((k : ℝ) / (d : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne', hk_rpos.ne']; ring
      have hkd_le : (k : ℝ) / (d : ℝ) ≤ 4 * Real.exp (-S) := (div_le_iff₀ hd_pos).mpr hB_card
      have hexp_sq : (32 * Real.exp (-S / 2)) ^ 2 = 1024 * Real.exp (-S) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; congr 2; ring
      have hsq_le : (4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ))) ^ 2 ≤
          (32 * Real.exp (-S / 2)) ^ 2 := by
        rw [hsq_id, hexp_sq]
        nlinarith [Real.exp_pos (-S)]
      have hnn_l : 0 ≤ 4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ)) := by positivity
      have hnn_r : 0 ≤ 32 * Real.exp (-S / 2) := by positivity
      have habs : 4 * ((k : ℝ) / (d : ℝ)) * Real.sqrt (14 * (d : ℝ) / (k : ℝ)) ≤
          32 * Real.exp (-S / 2) := by nlinarith
      exact h1.trans habs
    have hpart2_div : ((d : ℝ)⁻¹) * (8 * (k : ℝ)) ≤ 32 * Real.exp (-S / 2) := by
      have hkd_le : (k : ℝ) / (d : ℝ) ≤ 4 * Real.exp (-S) := (div_le_iff₀ hd_pos).mpr hB_card
      have hexp_le : Real.exp (-S) ≤ Real.exp (-S / 2) := Real.exp_le_exp.mpr (by linarith)
      have hrew : ((d : ℝ)⁻¹) * (8 * (k : ℝ)) = 8 * ((k : ℝ) / (d : ℝ)) := by ring
      rw [hrew]; linarith
    have htot := mul_le_mul_of_nonneg_left (hsum_le1.trans (add_le_add le_rfl hpart2)) (inv_nonneg.mpr hd_pos.le)
    rw [mul_add] at htot
    linarith

lemma IsSubharmonicPhase.mono_radius {w : ℂ → ℝ} {z₀ : ℂ} {R₁ R₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R₂) (hR : R₁ ≤ R₂) :
    IsSubharmonicPhase w z₀ R₁ where
  nonneg z hz := hw.nonneg z (Metric.ball_subset_ball hR hz)
  continuousOn := hw.continuousOn.mono (Metric.ball_subset_ball hR)
  grad_bounded r hr0 hrR := hw.grad_bounded r hr0 (lt_of_lt_of_le hrR hR)
  contDiffOn_pos := hw.contDiffOn_pos.mono (fun _ hz => ⟨Metric.ball_subset_ball hR hz.1, hz.2⟩)
  laplacian_nonneg_pos z hz hpos := hw.laplacian_nonneg_pos z (Metric.ball_subset_ball hR hz) hpos

lemma discAvgSq_eq_ball_avg {w : ℂ → ℝ} {z₀ : ℂ} {R t : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (ht0 : 0 < t) (htR : t < R) :
    discAvgSq w z₀ t = (Real.pi * t ^ 2)⁻¹ * ∫ z in Metric.ball z₀ t, (w z) ^ 2 := by
  unfold discAvgSq circleMeanSq
  congr 1
  have hcont : ContinuousOn (fun z => (w z) ^ 2) (Metric.closedBall z₀ t) :=
    (hw.continuousOn.mono (closedBall_subset_ball htR)).pow 2
  have hpol := integral_ball_eq_polar z₀ ht0 hcont
  simpa [mul_comm, intervalIntegral.integral_const_mul] using hpol.symm

lemma dirichletEnergy_comp_scale {w : ℂ → ℝ} {z₀ : ℂ} {R s r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hs : 0 < s) (hr0 : 0 < r) (hrR : r < R / s) :
    dirichletEnergy w z₀ (s * r) =
      s ^ 2 * dirichletEnergy (fun z => s⁻¹ * w ((s : ℂ) * z)) (z₀ / (s : ℂ)) r := by
  have hs_cne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let v : ℂ → ℝ := fun z => s⁻¹ * w ((s : ℂ) * z)
  have hmaps : MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.ball (z₀ / (s : ℂ)) (R / s)) (Metric.ball z₀ R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsub : (s : ℂ) * z - z₀ = (s : ℂ) * (z - z₀ / (s : ℂ)) := by field_simp [hs_cne]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (lt_div_iff₀' hs).mp hz
  have hgrad_eq : ∀ z ∈ Metric.ball (z₀ / (s : ℂ)) (R / s),
      phaseGradSq v z = phaseGradSq w ((s : ℂ) * z) := by
    intro z hz
    have hpos_iff : 0 < v z ↔ 0 < w ((s : ℂ) * z) :=
      mul_pos_iff_of_pos_left (inv_pos.mpr hs)
    unfold phaseGradSq
    by_cases hpos : 0 < w ((s : ℂ) * z)
    · rw [if_pos (hpos_iff.mpr hpos), if_pos hpos]
      have hwd : DifferentiableAt ℝ w ((s : ℂ) * z) :=
        (hw.contDiffOn_pos.differentiableOn (by norm_num)).differentiableAt
          (hw.isOpen_pos.mem_nhds ⟨hmaps hz, hpos⟩)
      let L : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
      have hL : HasFDerivAt (fun u : ℂ => (s : ℂ) * u) L z :=
        (L.hasFDerivAt (x := z)).congr_of_eventuallyEq
          (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
      have hcomp := (hwd.hasFDerivAt.comp z hL).const_mul s⁻¹
      have hpx : partialX v z = partialX w ((s : ℂ) * z) := by
        simpa [partialX, v, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hs.ne'] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hcomp.fderiv
      have hpy : partialY v z = partialY w ((s : ℂ) * z) := by
        simpa [partialY, v, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hs.ne'] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hcomp.fderiv
      unfold gradSqReal; rw [hpx, hpy]
    · rw [if_neg (fun hv => hpos (hpos_iff.mp hv)), if_neg hpos]
  have hced : ∀ ρ ∈ Set.Icc (0 : ℝ) r,
      circleEnergyDensity v (z₀ / (s : ℂ)) ρ = s⁻¹ * circleEnergyDensity w z₀ (s * ρ) := by
    intro ρ hρ
    unfold circleEnergyDensity
    have hpt : ∀ θ : ℝ, phaseGradSq v (z₀ / (s : ℂ) + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        phaseGradSq w (z₀ + ((s * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ
      have hz_mem : z₀ / (s : ℂ) + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
          Metric.ball (z₀ / (s : ℂ)) (R / s) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hρ.2 hrR
      have hmul_z : (s : ℂ) * (z₀ / (s : ℂ) + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          z₀ + ((s * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [mul_add, mul_div_cancel₀ _ hs_cne, Complex.ofReal_mul, mul_assoc]
      rw [hgrad_eq _ hz_mem, hmul_z]
    have h1 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (fun θ _ => hpt θ)
    rw [h1]
    have hsc : s⁻¹ * (s * ρ) = ρ := inv_mul_cancel_left₀ hs.ne' ρ
    linarith [show s⁻¹ * ((s * ρ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      phaseGradSq w (z₀ + ((s * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (s⁻¹ * (s * ρ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      phaseGradSq w (z₀ + ((s * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      congrArg (fun x : ℝ => x * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      phaseGradSq w (z₀ + ((s * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) hsc]
  unfold dirichletEnergy
  have hcongr : (∫ ρ in (0 : ℝ)..r, circleEnergyDensity v (z₀ / (s : ℂ)) ρ) =
      ∫ ρ in (0 : ℝ)..r, s⁻¹ * circleEnergyDensity w z₀ (s * ρ) :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hr0.le]; exact hced)
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => circleEnergyDensity w z₀ u) hs.ne']
  simp only [mul_zero, smul_eq_mul]
  field_simp [hs.ne']

set_option maxHeartbeats 1600000 in
private lemma disc_upper_bound_helper
    {d : ℕ} (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_cne : ((d : ℕ) : ℂ) ≠ 0)
    {P : ℂ[X]} (hP_fin : (criticalPoints P).Finite)
    {u_pts : Fin (d - 1) → ℂ} {B' : Finset (Fin (d - 1))}
    (hB'_lt : ∀ j ∈ B', ‖u_pts j‖ < 1 / 2)
    {S : ℝ} (hS : 1000 ≤ S)
    {δ s_mac η_B R_mac : ℝ}
    (hδ_eq : δ = Real.exp (-S)) (hsmac_eq : s_mac = Real.exp (-S / 18))
    (hsmac_pos : 0 < s_mac) (hRmac_eq : R_mac = 3 / 64)
    (hB_card : (B'.card : ℝ) ≤ 4 * δ * (d : ℝ))
    (hηB_le : η_B ≤ 64 * Real.exp (-S / 2))
    {μ_G z₀ : ℂ} (hμG_le2 : ‖μ_G‖ ≤ 2) (hz₀_le_4δ : ‖z₀‖ ≤ 4 * δ)
    {p_d n_d : ℂ → ℝ}
    (hp_phase : IsSubharmonicPhase p_d z₀ R_mac)
    (hn_phase : IsSubharmonicPhase n_d z₀ R_mac)
    (hp_pt : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16),
      p_d z ≤ max 0 (-(μ_G * z).re) + (2 * ‖z‖ ^ 2 + η_B + 14 * δ))
    (hn_pt : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16), P.derivative.eval (((d : ℕ) : ℂ) * z) ≠ 0 →
      n_d z ≤ max 0 ((μ_G * z).re) + (12 * ‖z‖ ^ 2 + 14 * δ) +
        ((d : ℝ)⁻¹) * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|))
    {t : ℝ} (ht_lo : s_mac ≤ t) (ht_hi : t ≤ 1 / 32) :
    discAvgSq p_d z₀ t + discAvgSq n_d z₀ t ≤ ‖μ_G‖ ^ 2 * (t ^ 2 / 4) + 1100 * t ^ 3 := by
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact Real.exp_pos _
  have ht0 : 0 < t := lt_of_lt_of_le hsmac_pos ht_lo
  have htR : t < R_mac := by rw [hRmac_eq]; linarith only [ht_hi]
  rw [discAvgSq_eq_ball_avg hp_phase ht0 htR, discAvgSq_eq_ball_avg hn_phase ht0 htR]
  set t₁ : ℝ := t + ‖z₀‖
  have ht₁_pos : 0 < t₁ := add_pos_of_pos_of_nonneg ht0 (norm_nonneg z₀)
  have hz₀_le_t2 : ‖z₀‖ ≤ t ^ 2 := by
    have h1 : 4 * δ ≤ s_mac ^ 2 := by
      rw [hδ_eq, hsmac_eq, ← Real.exp_nat_mul]
      have hle : (4 : ℝ) ≤ Real.exp (8 * S / 9) := by linarith [Real.add_one_le_exp (8 * S / 9)]
      have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-S)).le
      rw [← Real.exp_add] at hm
      convert hm using 2; ring
    exact hz₀_le_4δ.trans (h1.trans (pow_le_pow_left₀ hsmac_pos.le ht_lo 2))
  have ht₁_le : t₁ ≤ t * (1 + t) := by dsimp [t₁]; nlinarith only [hz₀_le_t2]
  have ht₁_lt16 : t₁ < 1 / 16 := by
    calc t₁ ≤ t * (1 + t) := ht₁_le
      _ ≤ (1 / 32) * (1 + 1 / 32) := by nlinarith only [ht0, ht_hi]
      _ < 1 / 16 := by norm_num
  have hsub_t₁ : Metric.ball z₀ t ⊆ Metric.ball (0 : ℂ) t₁ := fun z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - z₀‖ < t := by simpa [mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < t₁ := by dsimp [t₁]; linarith only [h1]
  have hyoung : ∀ A B : ℝ, (A + B) ^ 2 ≤ (1 + t) * A ^ 2 + (1 + t⁻¹) * B ^ 2 := fun A B => by
    have h1 : 0 ≤ (t * A - B) ^ 2 := sq_nonneg _
    have h2 : t * ((1 + t) * A ^ 2 + (1 + t⁻¹) * B ^ 2 - (A + B) ^ 2) = (t * A - B) ^ 2 := by
      field_simp [ht0.ne']; ring
    nlinarith only [h1, h2, ht0]
  have h1pt_inv : 1 + t⁻¹ ≤ 2 / t := by
    rw [le_div_iff₀ ht0]; field_simp [ht0.ne']; linarith only [ht_hi]
  have hBp_le : 2 * t₁ ^ 2 + η_B + 14 * δ ≤ 4 * t ^ 2 := by
    have ht₁_sq : 2 * t₁ ^ 2 ≤ 3 * t ^ 2 := by
      have h1 := pow_le_pow_left₀ ht₁_pos.le ht₁_le 2
      have h2 : (1 + t) ^ 2 ≤ 3 / 2 := by nlinarith only [ht0, ht_hi]
      rw [mul_pow] at h1
      nlinarith only [h1, h2, sq_nonneg t]
    have htail : η_B + 14 * δ ≤ s_mac ^ 2 := by
      have h1 : η_B + 14 * δ ≤ 78 * Real.exp (-S / 2) := by
        have hd_le : δ ≤ Real.exp (-S / 2) := by
          rw [hδ_eq]; exact Real.exp_le_exp.mpr (by linarith only [hS])
        linarith only [hηB_le, hd_le]
      have h2 : 78 * Real.exp (-S / 2) ≤ s_mac ^ 2 := by
        rw [hsmac_eq, ← Real.exp_nat_mul]
        have hle : (78 : ℝ) ≤ Real.exp (7 * S / 18) := by linarith [Real.add_one_le_exp (7 * S / 18)]
        have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-S / 2)).le
        rw [← Real.exp_add] at hm
        convert hm using 2; ring
      exact h1.trans h2
    have hs2 : s_mac ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hsmac_pos.le ht_lo 2
    linarith only [ht₁_sq, htail, hs2]
  have hint_p : IntegrableOn (fun z => (p_d z) ^ 2) (Metric.ball z₀ t) volume :=
    ((hp_phase.continuousOn.mono (closedBall_subset_ball htR)).pow 2).integrableOn_compact
      (isCompact_closedBall z₀ t) |>.mono_set ball_subset_closedBall
  have hint_Ap : IntegrableOn (fun z : ℂ => (1 + t) * (max 0 (-(μ_G * z).re)) ^ 2) (Metric.ball (0 : ℂ) t₁) volume :=
    ((continuous_const.mul ((continuous_const.max (Complex.continuous_re.comp (continuous_const.mul continuous_id)).neg).pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 t₁)).mono_set ball_subset_closedBall
  have hvol_t : volume.real (Metric.ball z₀ t) = Real.pi * t ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  have hball_fin : volume (Metric.ball z₀ t) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  have hp_int_le : (∫ z in Metric.ball z₀ t, (p_d z) ^ 2) ≤
      (1 + t) * (∫ z in Metric.ball (0 : ℂ) t₁, (max 0 (-(μ_G * z).re)) ^ 2) +
      32 * Real.pi * t ^ 5 := by
    have hpt : ∀ z ∈ Metric.ball z₀ t,
        (p_d z) ^ 2 ≤ (1 + t) * (max 0 (-(μ_G * z).re)) ^ 2 + 32 * t ^ 3 := by
      intro z hz
      have hzt₁ := hsub_t₁ hz
      have h1 := hp_pt z (Metric.ball_subset_ball ht₁_lt16.le hzt₁)
      have hnn : 0 ≤ p_d z := hp_phase.nonneg z (Metric.ball_subset_ball htR.le hz)
      have hzt₁_lt : ‖z‖ < t₁ := mem_ball_zero_iff.mp hzt₁
      have h2 : p_d z ≤ max 0 (-(μ_G * z).re) + 4 * t ^ 2 := by
        have hnz : 2 * ‖z‖ ^ 2 ≤ 2 * t₁ ^ 2 := by nlinarith only [hzt₁_lt, norm_nonneg z]
        linarith only [h1, hnz, hBp_le]
      have hsq := (pow_le_pow_left₀ hnn h2 2).trans (hyoung (max 0 (-(μ_G * z).re)) (4 * t ^ 2))
      have herr : (1 + t⁻¹) * (4 * t ^ 2) ^ 2 ≤ 32 * t ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right h1pt_inv (sq_nonneg (4 * t ^ 2))
        have hrew : (2 / t) * (4 * t ^ 2) ^ 2 = 32 * t ^ 3 := by field_simp [ht0.ne']; ring
        linarith only [hm, hrew]
      linarith only [hsq, herr]
    have hmono := setIntegral_mono_on hint_p ((hint_Ap.mono_set hsub_t₁).add (integrableOn_const hball_fin))
      isOpen_ball.measurableSet hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hint_Ap.mono_set hsub_t₁) (integrableOn_const hball_fin),
      setIntegral_const, smul_eq_mul, hvol_t] at hmono
    have hmono2 : (∫ z in Metric.ball z₀ t, (1 + t) * (max 0 (-(μ_G * z).re)) ^ 2) ≤
        (1 + t) * ∫ z in Metric.ball (0 : ℂ) t₁, (max 0 (-(μ_G * z).re)) ^ 2 := by
      have h1 := setIntegral_mono_set hint_Ap (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ hx => hsub_t₁ hx)
      rw [← integral_const_mul]
      exact h1
    have hrew_p : Real.pi * t ^ 2 * (32 * t ^ 3) = 32 * Real.pi * t ^ 5 := by ring
    linarith only [hmono, hmono2, hrew_p]
  have hfin_crit : {z : ℂ | P.derivative.eval (((d : ℕ) : ℂ) * z) = 0}.Finite := by
    have hsub : {z : ℂ | P.derivative.eval (((d : ℕ) : ℂ) * z) = 0} ⊆
        (fun ck : ℂ => ck / ((d : ℕ) : ℂ)) '' criticalPoints P :=
      fun z hz => ⟨((d : ℕ) : ℂ) * z, hz, by dsimp only; rw [mul_div_cancel_left₀ _ hd_cne]⟩
    exact (hP_fin.image _).subset hsub
  have hae_nz : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ t)), P.derivative.eval (((d : ℕ) : ℂ) * z) ≠ 0 := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    have h1 : ∀ᵐ z ∂volume, z ∉ {w : ℂ | P.derivative.eval (((d : ℕ) : ℂ) * w) = 0} := by
      rw [ae_iff]; simpa using hfin_crit.measure_zero volume
    exact h1.mono fun z hz _ => hz
  have hint_n : IntegrableOn (fun z => (n_d z) ^ 2) (Metric.ball z₀ t) volume :=
    ((hn_phase.continuousOn.mono (closedBall_subset_ball htR)).pow 2).integrableOn_compact
      (isCompact_closedBall z₀ t) |>.mono_set ball_subset_closedBall
  have hint_An : IntegrableOn (fun z : ℂ => (1 + t) * (max 0 ((μ_G * z).re)) ^ 2) (Metric.ball (0 : ℂ) t₁) volume :=
    ((continuous_const.mul ((continuous_const.max (Complex.continuous_re.comp (continuous_const.mul continuous_id))).pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 t₁)).mono_set ball_subset_closedBall
  have hlog_B_int : ∀ j ∈ B', IntegrableOn (fun z : ℂ => (Real.log ‖z - u_pts j‖) ^ 2) (Metric.ball (0 : ℂ) t₁) volume ∧
      (∫ z in Metric.ball (0 : ℂ) t₁, (Real.log ‖z - u_pts j‖) ^ 2) ≤ Real.pi / 2 := fun j hj =>
    integral_ball_log_sub_sq_le (hB'_lt j hj) ht₁_pos (by linarith only [ht₁_lt16])
  have hint_sumB : IntegrableOn (fun z : ℂ => ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) (Metric.ball (0 : ℂ) t₁) volume := by
    have hind : ∀ (S0 : Finset (Fin (d - 1))), (∀ j ∈ S0, j ∈ B') →
        IntegrableOn (fun z : ℂ => ∑ j ∈ S0, (Real.log ‖z - u_pts j‖) ^ 2) (Metric.ball (0 : ℂ) t₁) volume := by
      intro S0 hS0
      induction S0 using Finset.induction_on with
      | empty => simp
      | @insert a S' haS ih =>
        refine ((hlog_B_int a (hS0 a (Finset.mem_insert_self a S'))).1.add
          (ih (fun j hj => hS0 j (Finset.mem_insert_of_mem hj)))).congr_fun
          (fun z _ => by simp [Finset.sum_insert haS]) isOpen_ball.measurableSet
    exact hind B' (fun _ h => h)
  have hn_int_le : (∫ z in Metric.ball z₀ t, (n_d z) ^ 2) ≤
      (1 + t) * (∫ z in Metric.ball (0 : ℂ) t₁, (max 0 ((μ_G * z).re)) ^ 2) +
      1025 * Real.pi * t ^ 5 := by
    have hBn1_le : 12 * t₁ ^ 2 + 14 * δ ≤ 16 * t ^ 2 := by
      have h1 := pow_le_pow_left₀ ht₁_pos.le ht₁_le 2
      rw [mul_pow] at h1
      have h2 : 12 * (1 + t) ^ 2 ≤ 15 := by nlinarith only [ht0, ht_hi]
      have h3 : 14 * δ ≤ s_mac ^ 2 := by
        rw [hδ_eq, hsmac_eq, ← Real.exp_nat_mul]
        have hle : (14 : ℝ) ≤ Real.exp (8 * S / 9) := by linarith [Real.add_one_le_exp (8 * S / 9)]
        have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-S)).le
        rw [← Real.exp_add] at hm; convert hm using 2; ring
      have hs2 : s_mac ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hsmac_pos.le ht_lo 2
      nlinarith only [h1, h2, h3, hs2, sq_nonneg t]
    have hpt_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ t)),
        (n_d z) ^ 2 ≤ (1 + t) * (max 0 ((μ_G * z).re)) ^ 2 + 1024 * t ^ 3 +
          (16 * δ / (t * (d : ℝ))) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_nz] with z hz hnz
      have hzt₁ := hsub_t₁ hz
      have h1 := hn_pt z (Metric.ball_subset_ball ht₁_lt16.le hzt₁) hnz
      have hnn : 0 ≤ n_d z := hn_phase.nonneg z (Metric.ball_subset_ball htR.le hz)
      have hzt₁_lt : ‖z‖ < t₁ := mem_ball_zero_iff.mp hzt₁
      set SL : ℝ := ((d : ℝ)⁻¹) * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|)
      have h2 : n_d z ≤ max 0 ((μ_G * z).re) + (16 * t ^ 2 + SL) := by
        have hnz2 : 12 * ‖z‖ ^ 2 ≤ 12 * t₁ ^ 2 := by nlinarith only [hzt₁_lt, norm_nonneg z]
        linarith only [h1, hnz2, hBn1_le]
      have hsq := (pow_le_pow_left₀ hnn h2 2).trans (hyoung (max 0 ((μ_G * z).re)) (16 * t ^ 2 + SL))
      have hcs_B : (∑ j ∈ B', |Real.log ‖z - u_pts j‖|) ^ 2 ≤
          (B'.card : ℝ) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := B') (f := fun j => |Real.log ‖z - u_pts j‖|)
        simpa only [sq_abs] using hcs
      have hSL_sq : SL ^ 2 ≤ (4 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
        dsimp [SL]; rw [mul_pow]
        have hsum_nn : 0 ≤ ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ((d : ℝ)⁻¹) ^ 2 * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|) ^ 2
            ≤ ((d : ℝ)⁻¹) ^ 2 * ((B'.card : ℝ) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs_B (sq_nonneg _)
          _ ≤ ((d : ℝ)⁻¹) ^ 2 * ((4 * δ * (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_card hsum_nn) (sq_nonneg _)
          _ = (4 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
              field_simp [hd_pos.ne']
      have h2ab : (16 * t ^ 2 + SL) ^ 2 ≤ 512 * t ^ 4 +
          (8 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
        have h0 : (16 * t ^ 2 + SL) ^ 2 ≤ 512 * t ^ 4 + 2 * SL ^ 2 := by
          nlinarith only [sq_nonneg (16 * t ^ 2 - SL)]
        have h8 : 2 * ((4 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2)) =
            (8 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by ring
        linarith only [h0, hSL_sq, h8]
      have herr := (mul_le_mul h1pt_inv h2ab (sq_nonneg _) (by positivity)).trans_eq (by
        field_simp [ht0.ne', hd_pos.ne']; ring :
        (2 / t) * (512 * t ^ 4 + (8 * δ / (d : ℝ)) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2)) =
          1024 * t ^ 3 + (16 * δ / (t * (d : ℝ))) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2))
      linarith only [hsq, herr]
    have hRHS_int : IntegrableOn (fun z : ℂ => (1 + t) * (max 0 ((μ_G * z).re)) ^ 2 + 1024 * t ^ 3 +
        (16 * δ / (t * (d : ℝ))) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2)) (Metric.ball z₀ t) volume :=
      (((hint_An.mono_set hsub_t₁).add (integrableOn_const hball_fin)).add
        ((hint_sumB.mono_set hsub_t₁).const_mul _))
    have hmono := integral_mono_ae hint_n hRHS_int hpt_ae
    have hsplit1 : (∫ z in Metric.ball z₀ t, ((1 + t) * (max 0 ((μ_G * z).re)) ^ 2 + 1024 * t ^ 3 +
        (16 * δ / (t * (d : ℝ))) * (∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2))) =
        (∫ z in Metric.ball z₀ t, (1 + t) * (max 0 ((μ_G * z).re)) ^ 2) +
        Real.pi * t ^ 2 * (1024 * t ^ 3) +
        (16 * δ / (t * (d : ℝ))) * (∫ z in Metric.ball z₀ t, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) := by
      have ha1 := integral_add ((hint_An.mono_set hsub_t₁).add (integrableOn_const (C := 1024 * t ^ 3) hball_fin))
        ((hint_sumB.mono_set hsub_t₁).const_mul (16 * δ / (t * (d : ℝ))))
      have ha2 := integral_add (hint_An.mono_set hsub_t₁) (integrableOn_const (C := 1024 * t ^ 3) hball_fin)
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, setIntegral_const, smul_eq_mul, hvol_t, integral_const_mul, integral_const_mul]
    rw [hsplit1] at hmono
    have hmono_An : (∫ z in Metric.ball z₀ t, (1 + t) * (max 0 ((μ_G * z).re)) ^ 2) ≤
        (1 + t) * (∫ z in Metric.ball (0 : ℂ) t₁, (max 0 ((μ_G * z).re)) ^ 2) := by
      have h1 := setIntegral_mono_set hint_An (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ hx => hsub_t₁ hx)
      rw [← integral_const_mul]
      exact h1
    have hmono_B : (16 * δ / (t * (d : ℝ))) * (∫ z in Metric.ball z₀ t, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) ≤
        Real.pi * t ^ 5 := by
      have h1 : (∫ z in Metric.ball z₀ t, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) ≤
          ∫ z in Metric.ball (0 : ℂ) t₁, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2 :=
        setIntegral_mono_set hint_sumB (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Eventually.of_forall fun _ hx => hsub_t₁ hx)
      have hsum_int_eq : (∫ z in Metric.ball (0 : ℂ) t₁, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) =
          ∑ j ∈ B', ∫ z in Metric.ball (0 : ℂ) t₁, (Real.log ‖z - u_pts j‖) ^ 2 := by
        have hind2 : ∀ (S0 : Finset (Fin (d - 1))), (∀ j ∈ S0, j ∈ B') →
            IntegrableOn (fun z : ℂ => ∑ j ∈ S0, (Real.log ‖z - u_pts j‖) ^ 2) (Metric.ball (0 : ℂ) t₁) volume ∧
            (∫ z in Metric.ball (0 : ℂ) t₁, ∑ j ∈ S0, (Real.log ‖z - u_pts j‖) ^ 2) =
              ∑ j ∈ S0, ∫ z in Metric.ball (0 : ℂ) t₁, (Real.log ‖z - u_pts j‖) ^ 2 := by
          intro S0 hS0
          induction S0 using Finset.induction_on with
          | empty => simp
          | @insert a S' haS ih =>
            have ha_int := (hlog_B_int a (hS0 a (Finset.mem_insert_self a S'))).1
            obtain ⟨hS'_int, hS'_eq⟩ := ih (fun j hj => hS0 j (Finset.mem_insert_of_mem hj))
            refine ⟨(ha_int.add hS'_int).congr_fun (fun z _ => by simp [Finset.sum_insert haS]) isOpen_ball.measurableSet, ?_⟩
            have hcongr : (∫ z in Metric.ball (0 : ℂ) t₁, ∑ j ∈ insert a S', (Real.log ‖z - u_pts j‖) ^ 2) =
                ∫ z in Metric.ball (0 : ℂ) t₁, ((Real.log ‖z - u_pts a‖) ^ 2 + ∑ j ∈ S', (Real.log ‖z - u_pts j‖) ^ 2) :=
              setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => by rw [Finset.sum_insert haS]
            rw [hcongr, integral_add ha_int hS'_int, Finset.sum_insert haS, hS'_eq]
        exact (hind2 B' (fun _ h => h)).2
      have hsum_le_B : (∑ j ∈ B', ∫ z in Metric.ball (0 : ℂ) t₁, (Real.log ‖z - u_pts j‖) ^ 2) ≤
          (B'.card : ℝ) * (Real.pi / 2) := by
        calc (∑ j ∈ B', ∫ z in Metric.ball (0 : ℂ) t₁, (Real.log ‖z - u_pts j‖) ^ 2)
            ≤ ∑ _j ∈ B', (Real.pi / 2) := Finset.sum_le_sum fun j hj => (hlog_B_int j hj).2
          _ = (B'.card : ℝ) * (Real.pi / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have htot_B : (16 * δ / (t * (d : ℝ))) * (∫ z in Metric.ball z₀ t, ∑ j ∈ B', (Real.log ‖z - u_pts j‖) ^ 2) ≤
          32 * Real.pi * δ ^ 2 / t := by
        have hm1 := mul_le_mul_of_nonneg_left (h1.trans (hsum_int_eq.le.trans hsum_le_B))
          (by positivity : 0 ≤ 16 * δ / (t * (d : ℝ)))
        have hm2 : (16 * δ / (t * (d : ℝ))) * ((B'.card : ℝ) * (Real.pi / 2)) ≤
            (16 * δ / (t * (d : ℝ))) * ((4 * δ * (d : ℝ)) * (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_card (by positivity)) (by positivity)
        have hrew : (16 * δ / (t * (d : ℝ))) * ((4 * δ * (d : ℝ)) * (Real.pi / 2)) =
            32 * Real.pi * δ ^ 2 / t := by field_simp [ht0.ne', hd_pos.ne']; ring
        exact hm1.trans (hm2.trans_eq hrew)
      have h32_le : 32 * δ ^ 2 ≤ t ^ 6 := by
        have hs6 : s_mac ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ hsmac_pos.le ht_lo 6
        have hd2_s6 : 32 * δ ^ 2 ≤ s_mac ^ 6 := by
          rw [hδ_eq, hsmac_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have hle : (32 : ℝ) ≤ Real.exp (5 * S / 3) := by linarith [Real.add_one_le_exp (5 * S / 3)]
          have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 * (-S))).le
          rw [← Real.exp_add] at hm; convert hm using 2; ring
        exact hd2_s6.trans hs6
      have hdiv : 32 * Real.pi * δ ^ 2 / t ≤ Real.pi * t ^ 5 := by
        rw [div_le_iff₀ ht0]
        have hm := mul_le_mul_of_nonneg_left h32_le Real.pi_pos.le
        have hr1 : Real.pi * (32 * δ ^ 2) = 32 * Real.pi * δ ^ 2 := by ring
        have hr2 : Real.pi * t ^ 5 * t = Real.pi * t ^ 6 := by ring
        linarith only [hm, hr1, hr2]
      exact htot_B.trans hdiv
    have h1025 : Real.pi * t ^ 2 * (1024 * t ^ 3) + Real.pi * t ^ 5 = 1025 * Real.pi * t ^ 5 := by ring
    linarith only [hmono, hmono_An, hmono_B, h1025]
  have hlin_sum : (∫ z in Metric.ball (0 : ℂ) t₁, (max 0 (-(μ_G * z).re)) ^ 2) +
      (∫ z in Metric.ball (0 : ℂ) t₁, (max 0 ((μ_G * z).re)) ^ 2) =
      Real.pi * ‖μ_G‖ ^ 2 * t₁ ^ 4 / 4 := by
    have hi1 : IntegrableOn (fun z : ℂ => (max 0 (-(μ_G * z).re)) ^ 2) (Metric.ball (0 : ℂ) t₁) volume :=
      (((continuous_const.max (Complex.continuous_re.comp (continuous_const.mul continuous_id)).neg).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t₁)).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun z : ℂ => (max 0 ((μ_G * z).re)) ^ 2) (Metric.ball (0 : ℂ) t₁) volume :=
      (((continuous_const.max (Complex.continuous_re.comp (continuous_const.mul continuous_id))).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t₁)).mono_set ball_subset_closedBall
    rw [← integral_add hi1 hi2, ← integral_ball_re_linear_sq μ_G ht₁_pos]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_
    by_cases h : 0 ≤ (μ_G * z).re
    · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
    · push Not at h; rw [max_eq_left h.le, max_eq_right (by linarith only [h])]; ring
  have hsum_both : (∫ z in Metric.ball z₀ t, (p_d z) ^ 2) + (∫ z in Metric.ball z₀ t, (n_d z) ^ 2) ≤
      (1 + t) * (Real.pi * ‖μ_G‖ ^ 2 * t₁ ^ 4 / 4) + 1057 * Real.pi * t ^ 5 := by
    have hmul_lin := congrArg ((1 + t) * ·) hlin_sum
    rw [mul_add] at hmul_lin
    have h1057 : (32 : ℝ) * Real.pi * t ^ 5 + 1025 * Real.pi * t ^ 5 = 1057 * Real.pi * t ^ 5 := by ring
    linarith only [hp_int_le, hn_int_le, hmul_lin, h1057]
  rw [← mul_add]
  have hdiv := mul_le_mul_of_nonneg_left hsum_both (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * t ^ 2))
  have hrew_div : (Real.pi * t ^ 2)⁻¹ * ((1 + t) * (Real.pi * ‖μ_G‖ ^ 2 * t₁ ^ 4 / 4) + 1057 * Real.pi * t ^ 5) =
      ‖μ_G‖ ^ 2 * ((1 + t) * t₁ ^ 4 / (4 * t ^ 2)) + 1057 * t ^ 3 := by
    field_simp [Real.pi_pos.ne', ht0.ne']
  rw [hrew_div] at hdiv
  have hlead : ‖μ_G‖ ^ 2 * ((1 + t) * t₁ ^ 4 / (4 * t ^ 2)) ≤ ‖μ_G‖ ^ 2 * (t ^ 2 / 4) + 6 * t ^ 3 := by
    have ht₁4 : t₁ ^ 4 ≤ t ^ 4 * (1 + t) ^ 4 := by
      have := pow_le_pow_left₀ ht₁_pos.le ht₁_le 4
      rwa [mul_pow] at this
    have h1pt5 : (1 + t) ^ 5 ≤ 1 + 6 * t := by
      have hd5 : (1 + 6 * t) - (1 + t) ^ 5 = t * (1 - 10 * t - 10 * t ^ 2 - 5 * t ^ 3 - t ^ 4) := by ring
      have hnn5 : 0 ≤ t * (1 - 10 * t - 10 * t ^ 2 - 5 * t ^ 3 - t ^ 4) :=
        mul_nonneg ht0.le (by
          have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ ht0.le ht_hi 2
          have ht3 : t ^ 3 ≤ (1 / 32) ^ 3 := pow_le_pow_left₀ ht0.le ht_hi 3
          have ht4 : t ^ 4 ≤ (1 / 32) ^ 4 := pow_le_pow_left₀ ht0.le ht_hi 4
          linarith only [ht_hi, ht2, ht3, ht4])
      linarith only [hd5, hnn5]
    have hμG_sq_le4 : ‖μ_G‖ ^ 2 ≤ 4 := by nlinarith only [hμG_le2, norm_nonneg μ_G]
    have h1 : (1 + t) * t₁ ^ 4 / (4 * t ^ 2) ≤ (t ^ 2 / 4) * (1 + 6 * t) := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * t ^ 2)]
      have hm1 : (1 + t) * t₁ ^ 4 ≤ t ^ 4 * (1 + t) ^ 5 := by
        have h0 := mul_le_mul_of_nonneg_left ht₁4 (by positivity : 0 ≤ 1 + t)
        have h0r : (1 + t) * (t ^ 4 * (1 + t) ^ 4) = t ^ 4 * (1 + t) ^ 5 := by ring
        linarith only [h0, h0r]
      have hm2 : t ^ 4 * (1 + t) ^ 5 ≤ t ^ 4 * (1 + 6 * t) :=
        mul_le_mul_of_nonneg_left h1pt5 (by positivity)
      have h0r2 : (t ^ 2 / 4) * (1 + 6 * t) * (4 * t ^ 2) = t ^ 4 * (1 + 6 * t) := by ring
      linarith only [hm1, hm2, h0r2]
    have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖μ_G‖)
    have h6t : ‖μ_G‖ ^ 2 * (6 * (t ^ 3 / 4)) ≤ 6 * t ^ 3 := by
      nlinarith only [hμG_sq_le4, pow_pos ht0 3]
    have hexp_m : ‖μ_G‖ ^ 2 * ((t ^ 2 / 4) * (1 + 6 * t)) =
        ‖μ_G‖ ^ 2 * (t ^ 2 / 4) + ‖μ_G‖ ^ 2 * (6 * (t ^ 3 / 4)) := by ring
    linarith only [hm, h6t, hexp_m]
  have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
  linarith only [hdiv, hlead, ht3_nn]

set_option maxHeartbeats 8000000 in
theorem step5b_rigidity_and_unscaled_acf
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    (hweak : ∀ j, ‖(criticalPolynomial c).eval (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies (criticalPolynomial c)).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤
        14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1)
    (hfc_sing : IsFirstSingularTarget (criticalPolynomial c) f_c 1 A_d c₁)
    {S : ℝ} (hS : 1000 ≤ S)
    (hd_big : Real.exp ((10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2) ≤ (d : ℝ)) :
    let P := criticalPolynomial c
    let δ := Real.exp (-S)
    let s_mac := Real.exp (-S / 18)
    (∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      Finset.sum (Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖))
        (fun j => ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2) ≤ 9100 * Real.exp (-S / 18) * (d : ℝ)) ∧
    (∃ r_d ∈ Set.Ioo (1 - 2 * δ) (1 - δ),
      let b_d := f_c (((1 - r_d : ℝ) : ℂ) * A_d)
      ‖b_d‖ ≤ 4 * δ ∧
      1 - 16 * δ ≤ ‖P.derivative.eval b_d‖ ∧
      ‖P.derivative.eval b_d‖ ≤ 1 + 16 * δ ∧
      P.eval b_d = ((1 - r_d : ℝ) : ℂ) * A_d ∧
      ∃ (w₁ w₂ : ℂ → ℝ),
        (∀ w : ℂ, w₁ w = logPos (‖P.eval w - A_d‖ / r_d)) ∧
        IsSubharmonicPhase w₁ b_d (s_mac * (d : ℝ)) ∧
        IsSubharmonicPhase w₂ b_d (s_mac * (d : ℝ)) ∧
        (∀ w ∈ Metric.ball b_d (s_mac * (d : ℝ)), w₁ w * w₂ w = 0) ∧
        (∀ R : ℝ, 0 < R → R < s_mac * (d : ℝ) →
          ((Real.pi / 2) ^ 2 * (1 - 68 * δ)) * R ^ 4 ≤
            dirichletEnergy w₁ b_d R * dirichletEnergy w₂ b_d R ∧
          dirichletEnergy w₁ b_d R * dirichletEnergy w₂ b_d R ≤
            ((Real.pi / 2) ^ 2 * (1 + 10000 * Real.exp (-S / 36))) * R ^ 4)) := by
  intro P δ s_mac
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_cne : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hsmac_pos : 0 < s_mac := Real.exp_pos _
  have hT36_small : Real.exp (-S / 36) ≤ 1 / 1000000 := by
    have h2 : (2 : ℝ) ≤ Real.exp (S / 720) := by
      linarith [Real.add_one_le_exp (S / 720)]
    have hpow : (2 : ℝ) ^ 20 ≤ (Real.exp (S / 720)) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) h2 20
    have hexp20 : (Real.exp (S / 720)) ^ 20 = Real.exp (S / 36) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp20] at hpow
    have h10 : (1000000 : ℝ) ≤ Real.exp (S / 36) := by norm_num at hpow; linarith only [hpow]
    rw [show -S / 36 = -(S / 36) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h10)
  have hsmac_eq_sq : s_mac = (Real.exp (-S / 36)) ^ 2 := by
    dsimp [s_mac]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsmac_lt : s_mac ≤ 1 / 1000000 := by
    have hle : Real.exp (-S / 18) ≤ Real.exp (-S / 36) := Real.exp_le_exp.mpr (by linarith only [hS])
    exact hle.trans hT36_small
  have hδ_le_smac : δ ≤ s_mac := Real.exp_le_exp.mpr (by linarith only [hS])
  have hδ_lt : δ ≤ 1 / 1000000 := hδ_le_smac.trans hsmac_lt
  have hd_ge_exp2S : Real.exp (2 * S) ≤ (d : ℝ) := by
    have h1 : 1 ≤ Real.exp (3 * S) := Real.one_le_exp (by positivity)
    have h2 : 2 * S ≤ (10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2 := by
      have ha := Real.add_one_le_exp (3 * S)
      nlinarith only [h1, ha, hS]
    exact (Real.exp_le_exp.mpr h2).trans hd_big
  have hlog40d : ((d : ℝ)⁻¹) * Real.log (40 * (d : ℝ)) ≤ 14 * δ := by
    have hlg := log_le_two_sqrt (by positivity : 0 < 40 * (d : ℝ))
    have h1 : ((d : ℝ)⁻¹) * Real.log (40 * (d : ℝ)) ≤ ((d : ℝ)⁻¹) * (2 * Real.sqrt (40 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hlg (inv_nonneg.mpr hd_pos.le)
    have hsq_l : (((d : ℝ)⁻¹) * (2 * Real.sqrt (40 * (d : ℝ)))) ^ 2 = 160 / (d : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hd_pos.ne']; ring
    have hsq_r : (14 * δ) ^ 2 = 196 / Real.exp (2 * S) := by
      dsimp [δ]; rw [mul_pow, Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
      ring_nf
    have hle_sq : (((d : ℝ)⁻¹) * (2 * Real.sqrt (40 * (d : ℝ)))) ^ 2 ≤ (14 * δ) ^ 2 := by
      rw [hsq_l, hsq_r]
      have hdiv1 : 160 / (d : ℝ) ≤ 160 / Real.exp (2 * S) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hd_ge_exp2S
      have hdiv2 : 160 / Real.exp (2 * S) ≤ 196 / Real.exp (2 * S) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      exact hdiv1.trans hdiv2
    have hnn1 : 0 ≤ ((d : ℝ)⁻¹) * (2 * Real.sqrt (40 * (d : ℝ))) := by positivity
    have hnn2 : 0 ≤ 14 * δ := by positivity
    nlinarith only [h1, hle_sq, hnn1, hnn2]

  obtain ⟨hK₁_eq, hK_props, hK_card, r_d, hr_Ioo, hr_reg, hbd_norm, hP'bd_lo, hP'bd_hi,
      hP_bd, hp₀_bd, hbd_fr, hUd_nh, hV_sub_Ud, ξ_d, hξd_d, hξd_b, hξd_as, hsl_d⟩ :=
    step5a_koebe_tract_and_green_slope_core hd2 hc_ne hweak hcount hfc_inv hfc_sing hS hd_big
  set x_tr : ℝ := S + Real.exp (2 * S)
  set Y_tr : ℂ := f_c (((1 - Real.exp (-x_tr) : ℝ) : ℂ) * A_d)
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) Y_tr
  set K_idx : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => c j ∈ V)
  set K₁ : Multiset ℂ := (criticalCopies P).filter (fun z => z ∈ V)
  set b_d : ℂ := f_c (((1 - r_d : ℝ) : ℂ) * A_d)
  set p₀_d : ℂ := f_c (((1 - r_d / 2 : ℝ) : ℂ) * A_d)
  set U_d : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r_d) p₀_d
  have hrd_pos : 0 < r_d := by linarith only [hr_Ioo.1, hδ_lt]
  have hrd_le1 : r_d ≤ 1 := by linarith only [hr_Ioo.2, hδ_pos]

  let u_pts : Fin (d - 1) → ℂ := fun j => c j / ((d : ℕ) : ℂ)
  have hu_ne : ∀ j, u_pts j ≠ 0 := fun j => div_ne_zero (hc_ne j) hd_cne
  let G' : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => (d : ℝ) / 2 ≤ ‖c j‖)
  let B' : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => ‖c j‖ < (d : ℝ) / 2)
  have hG'_iff : ∀ j, j ∈ G' ↔ (1 / 2 : ℝ) ≤ ‖u_pts j‖ := fun j => by
    simp only [G', Finset.mem_filter, Finset.mem_univ, true_and, u_pts, norm_div, Complex.norm_natCast]
    rw [le_div_iff₀ hd_pos]; constructor <;> intro h <;> linarith only [h]
  have hB'_iff : ∀ j, j ∈ B' ↔ ‖u_pts j‖ < 1 / 2 := fun j => by
    simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, u_pts, norm_div, Complex.norm_natCast]
    rw [div_lt_iff₀ hd_pos]; constructor <;> intro h <;> linarith only [h]
  have hGB_disj : Disjoint G' B' := Finset.disjoint_left.mpr fun j hjG hjB => by
    linarith only [(Finset.mem_filter.mp hjG).2, (Finset.mem_filter.mp hjB).2]
  have hGB_union : G' ∪ B' = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, G', B']
    exact le_or_gt ((d : ℝ) / 2) ‖c j‖
  have hK_sub_G : K_idx ⊆ G' := fun j hj => by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := (hK_props j hj).2
    nlinarith only [h1, hδ_lt, hd_pos]
  have hB_card : (B'.card : ℝ) ≤ 4 * δ * (d : ℝ) := by
    have hdisj_KB : Disjoint K_idx B' := Disjoint.mono_left hK_sub_G hGB_disj
    have hcard_u : (K_idx ∪ B').card ≤ (Finset.univ : Finset (Fin (d - 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj_KB, Finset.card_univ, Fintype.card_fin] at hcard_u
    have hcast : (K_idx.card : ℝ) + (B'.card : ℝ) ≤ (d : ℝ) := by
      have h1 : ((K_idx.card + B'.card : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_u
      have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      push_cast at h1; exact h1.trans h2
    linarith only [hcast, hK_card]
  have hGK_card : ((G' \ K_idx).card : ℝ) ≤ 4 * δ * (d : ℝ) := by
    have hunion : K_idx ∪ (G' \ K_idx) = G' := Finset.union_sdiff_of_subset hK_sub_G
    have hcard_G : G'.card ≤ (Finset.univ : Finset (Fin (d - 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [← hunion, Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_univ, Fintype.card_fin] at hcard_G
    have hcast : (K_idx.card : ℝ) + ((G' \ K_idx).card : ℝ) ≤ (d : ℝ) := by
      have h1 : ((K_idx.card + (G' \ K_idx).card : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_G
      have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      push_cast at h1; exact h1.trans h2
    linarith only [hcast, hK_card]
  have hG_card_le : (G'.card : ℝ) ≤ (d : ℝ) := by
    have h1 : G'.card ≤ d - 1 := by
      simpa using Finset.card_le_card (Finset.subset_univ G')
    exact_mod_cast (h1.trans (Nat.sub_le d 1))
  have hK_card_le : (K_idx.card : ℝ) ≤ (d : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hK_sub_G)).trans hG_card_le

  set η_B : ℝ := ((d : ℝ)⁻¹) * (∑ j ∈ B', (-Real.log ‖u_pts j‖))
  have hηB_le : η_B ≤ 64 * Real.exp (-S / 2) :=
    bad_set_neg_log_sum_le hd2 hc_ne hcount (by linarith) hB_card
  have hηB_nn : 0 ≤ η_B := by
    dsimp [η_B]
    refine mul_nonneg (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun j hj => ?_)
    have hlt1 : ‖u_pts j‖ < 1 := lt_trans ((hB'_iff j).mp hj) (by norm_num)
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hlt1.le)

  set μ_G : ℂ := (((d : ℕ) : ℂ)⁻¹) * ∑ j ∈ G', (u_pts j)⁻¹
  have hKu_inv_le : ∀ j ∈ K_idx, ‖(u_pts j)⁻¹‖ ≤ 1 + 2 * δ := fun j hj => by
    have h1 : 1 - δ < ‖u_pts j‖ := by
      dsimp [u_pts]; rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hd_pos]
      exact (hK_props j hj).2
    rw [norm_inv, inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr (hu_ne j))]
    have hprod : (1 - δ) * (1 + 2 * δ) ≤ ‖u_pts j‖ * (1 + 2 * δ) :=
      mul_le_mul_of_nonneg_right h1.le (by positivity)
    have hpoly : (1 : ℝ) ≤ (1 - δ) * (1 + 2 * δ) := by nlinarith only [hδ_pos, hδ_lt]
    exact hpoly.trans hprod
  have hGu_inv_le : ∀ j ∈ G', ‖(u_pts j)⁻¹‖ ≤ 2 := fun j hj => by
    have h1 := (hG'_iff j).mp hj
    rw [norm_inv]
    have := inv_le_comm₀ (norm_pos_iff.mpr (hu_ne j)) (by norm_num : (0 : ℝ) < 2)
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at this
    exact this.mpr h1
  have hμG_hi : ‖μ_G‖ ≤ 1 + 10 * δ := by
    dsimp [μ_G]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hunion : K_idx ∪ (G' \ K_idx) = G' := Finset.union_sdiff_of_subset hK_sub_G
    have hsum_norm : ‖∑ j ∈ G', (u_pts j)⁻¹‖ ≤ (1 + 10 * δ) * (d : ℝ) := by
      rw [← hunion, Finset.sum_union Finset.disjoint_sdiff]
      calc ‖(∑ j ∈ K_idx, (u_pts j)⁻¹) + (∑ j ∈ G' \ K_idx, (u_pts j)⁻¹)‖
          ≤ ‖∑ j ∈ K_idx, (u_pts j)⁻¹‖ + ‖∑ j ∈ G' \ K_idx, (u_pts j)⁻¹‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ K_idx, ‖(u_pts j)⁻¹‖) + (∑ j ∈ G' \ K_idx, ‖(u_pts j)⁻¹‖) :=
            (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
        _ ≤ (∑ _j ∈ K_idx, (1 + 2 * δ)) + (∑ _j ∈ G' \ K_idx, (2 : ℝ)) :=
            (add_le_add (Finset.sum_le_sum hKu_inv_le)
              (Finset.sum_le_sum fun j hj => hGu_inv_le j (Finset.sdiff_subset hj)))
        _ = (K_idx.card : ℝ) * (1 + 2 * δ) + ((G' \ K_idx).card : ℝ) * 2 := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (1 + 2 * δ) + (4 * δ * (d : ℝ)) * 2 :=
            (add_le_add (mul_le_mul_of_nonneg_right hK_card_le (by linarith))
              (mul_le_mul_of_nonneg_right hGK_card (by norm_num)))
        _ = (1 + 10 * δ) * (d : ℝ) := by ring
    exact (inv_mul_le_iff₀ hd_pos).mpr (by linarith)

  set R_mac : ℝ := 3 / 64
  have hRmac_pos : 0 < R_mac := by norm_num
  let w₁ : ℂ → ℝ := fun w => logPos (‖P.eval w - A_d‖ / r_d)
  let w₂ : ℂ → ℝ := fun w =>
    if w ∈ U_d then (K₁.map (fun ck => -Real.log ‖(ξ_d w - ξ_d ck) / (ξ_d w + star (ξ_d ck))‖)).sum else 0
  let p_d : ℂ → ℝ := fun z => ((d : ℝ)⁻¹) * w₁ (((d : ℕ) : ℂ) * z)
  let n_d : ℂ → ℝ := fun z => ((d : ℝ)⁻¹) * w₂ (((d : ℕ) : ℂ) * z)
  set z₀ : ℂ := b_d / ((d : ℕ) : ℂ)
  have hz₀_norm : ‖z₀‖ ≤ 4 * δ / (d : ℝ) := by
    dsimp [z₀]; rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hbd_norm hd_pos.le
  have hz₀_le_4δ : ‖z₀‖ ≤ 4 * δ :=
    hz₀_norm.trans (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ d by omega)))

  have hK₁_sub_Ud : ∀ ck ∈ K₁, ck ∈ U_d := fun ck hck =>
    hV_sub_Ud (Multiset.mem_filter.mp hck).2
  have hK₁_disj : ∀ ck ∈ K₁, ck ∉ Metric.ball b_d (R_mac * (d : ℝ)) := by
    intro ck hck hmem
    rw [hK₁_eq] at hck
    rcases Multiset.mem_map.mp hck with ⟨j, hj, rfl⟩
    have h1 : ‖c j - b_d‖ < R_mac * (d : ℝ) := by simpa [mem_ball, dist_eq_norm] using hmem
    have htri := norm_sub_norm_le (c j) b_d
    have h2 := (hK_props j (Finset.mem_coe.mpr hj)).2
    have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp [R_mac] at h1
    nlinarith only [h1, htri, h2, hd2_r, hbd_norm, hδ_lt]
  obtain ⟨hw₂_full, hw₂_bdry⟩ := greenSum_isSubharmonicPhase hd2 hP_norm hrd_pos hp₀_bd hr_reg
    hξd_d hξd_b K₁ hK₁_sub_Ud (mul_pos hRmac_pos hd_pos) hK₁_disj
  have hw₁_full : IsSubharmonicPhase w₁ b_d (R_mac * (d : ℝ)) := by
    have hraw := isSubharmonicPhase_log_norm_pos (z₀ := b_d) (R := R_mac * (d : ℝ))
      (H := fun w => (P.eval w - A_d) / (r_d : ℂ))
      ((P.differentiable.differentiableOn.sub (differentiableOn_const _)).div_const _)
    have heq : (fun w => max (Real.log ‖(P.eval w - A_d) / (r_d : ℂ)‖) 0) = w₁ := by
      ext w; dsimp [w₁, logPos]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, max_comm]
    rwa [heq] at hraw
  have hdisj_full : ∀ w ∈ Metric.ball b_d (R_mac * (d : ℝ)), w₁ w * w₂ w = 0 := by
    intro w _
    by_cases hwU : w ∈ U_d
    · have hlt : ‖P.eval w - A_d‖ < r_d := by
        simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A_d r_d) p₀_d hwU
      have hw1_0 : w₁ w = 0 := by
        dsimp [w₁, logPos]
        exact max_eq_left (by
          by_cases h0 : ‖P.eval w - A_d‖ = 0
          · rw [h0, zero_div, Real.log_zero]
          · exact Real.log_nonpos (div_nonneg (norm_nonneg _) hrd_pos.le) ((div_le_one hrd_pos).mpr hlt.le))
      rw [hw1_0, zero_mul]
    · have hw2_0 : w₂ w = 0 := by dsimp [w₂]; rw [if_neg hwU]
      rw [hw2_0, mul_zero]
  have hp_phase : IsSubharmonicPhase p_d z₀ R_mac := by
    have hcomp := IsSubharmonicPhase.const_mul (IsSubharmonicPhase.comp_mul_real hw₁_full hd_pos) (inv_pos.mpr hd_pos)
    rwa [mul_div_cancel_right₀ R_mac hd_pos.ne'] at hcomp
  have hn_phase : IsSubharmonicPhase n_d z₀ R_mac := by
    have hcomp := IsSubharmonicPhase.const_mul (IsSubharmonicPhase.comp_mul_real hw₂_full hd_pos) (inv_pos.mpr hd_pos)
    rwa [mul_div_cancel_right₀ R_mac hd_pos.ne'] at hcomp
  have hdisj_mac : ∀ z ∈ Metric.ball z₀ R_mac, p_d z * n_d z = 0 := by
    intro z hz
    have hdz : ((d : ℕ) : ℂ) * z ∈ Metric.ball b_d (R_mac * (d : ℝ)) := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hsub : ((d : ℕ) : ℂ) * z - b_d = ((d : ℕ) : ℂ) * (z - z₀) := by dsimp [z₀]; field_simp [hd_cne]
      rw [hsub, norm_mul, Complex.norm_natCast, mul_comm R_mac]
      exact mul_lt_mul_of_pos_left hz hd_pos
    dsimp [p_d, n_d]
    have h0 := hdisj_full _ hdz
    linear_combination ((d : ℝ)⁻¹) ^ 2 * h0

  obtain ⟨δ₂, h₂_raw, hδ₂_pos, _, hh₂_cd, hh₂_0, hh₂_max, hh₂_grad⟩ :=
    hw₂_bdry b_d ⟨hbd_fr, mem_ball_self (mul_pos hRmac_pos hd_pos)⟩
  have hgrad_h2_raw := hh₂_grad hA hP_bd hξd_as
  have hP_bd_nz : P.eval b_d - A_d ≠ 0 := by
    rw [hP_bd]
    have hsub : ((1 - r_d : ℝ) : ℂ) * A_d - A_d = -((r_d : ℂ) * A_d) := by push_cast; ring
    rw [hsub]
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrd_pos.ne')
      (norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_nz⟩ : ∃ δ₁ > 0, ∀ z ∈ Metric.ball z₀ δ₁, P.eval (((d : ℕ) : ℂ) * z) - A_d ≠ 0 := by
    have hne : P.eval (((d : ℕ) : ℂ) * z₀) - A_d ≠ 0 := by
      rwa [show ((d : ℕ) : ℂ) * z₀ = b_d from mul_div_cancel₀ _ hd_cne]
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
      (isOpen_ne.preimage ((P.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const)) z₀ hne
    exact ⟨r, hr, fun z hz => hb hz⟩
  set δ₀ : ℝ := min (min δ₁ (δ₂ / (d : ℝ))) R_mac
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₁_pos (div_pos hδ₂_pos hd_pos)) hRmac_pos
  obtain ⟨L₁_loc, hL1_d, _, hL1_exp⟩ := exists_holomorphic_log_on_ball hδ₀_pos (mem_ball_self hδ₀_pos)
    (g := fun z => (P.eval (((d : ℕ) : ℂ) * z) - A_d) / (r_d : ℂ))
    ((((P.differentiable.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) (mapsTo_univ _ _)).sub
      (differentiableOn_const _)).div_const _))
    (fun z hz => div_ne_zero (hδ₁_nz z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz))
      (Complex.ofReal_ne_zero.mpr hrd_pos.ne'))
    (Complex.exp_log (div_ne_zero (hδ₁_nz z₀ (mem_ball_self hδ₁_pos)) (Complex.ofReal_ne_zero.mpr hrd_pos.ne')))
  let h₁_loc : ℂ → ℝ := fun z => ((((d : ℝ)⁻¹ : ℝ) : ℂ) * L₁_loc z).re
  let h₂_loc : ℂ → ℝ := fun z => ((d : ℝ)⁻¹) * h₂_raw (((d : ℕ) : ℂ) * z)
  have hH1_d : DifferentiableOn ℂ (fun z => ((((d : ℝ)⁻¹ : ℝ) : ℂ) * L₁_loc z)) (Metric.ball z₀ δ₀) :=
    (differentiableOn_const _).mul hL1_d
  have hh1_eq : ∀ z ∈ Metric.ball z₀ δ₀,
      h₁_loc z = ((d : ℝ)⁻¹) * Real.log ‖(P.eval (((d : ℕ) : ℂ) * z) - A_d) / (r_d : ℂ)‖ := fun z hz => by
    dsimp [h₁_loc]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := congrArg norm (hL1_exp z hz); rw [Complex.norm_exp] at h1; rw [← h1, Real.log_exp]
  have hh1_cd : ContDiffOn ℝ 1 h₁_loc (Metric.ball z₀ δ₀) :=
    ((re_holomorphic_grad_and_laplacian isOpen_ball hH1_d).1).of_le (by norm_num)
  have hh1_0 : h₁_loc z₀ = 0 := by
    rw [hh1_eq z₀ (mem_ball_self hδ₀_pos), show ((d : ℕ) : ℂ) * z₀ = b_d from mul_div_cancel₀ _ hd_cne,
      hP_bd, show ((1 - r_d : ℝ) : ℂ) * A_d - A_d = -((r_d : ℂ) * A_d) by push_cast; ring,
      norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, hA, mul_one,
      div_self hrd_pos.ne', Real.log_one, mul_zero]
  have hh1_grad : gradSqReal h₁_loc z₀ = (‖P.derivative.eval b_d‖ / r_d) ^ 2 := by
    rw [((re_holomorphic_grad_and_laplacian isOpen_ball hH1_d).2 z₀ (mem_ball_self hδ₀_pos)).2.2.1]
    have hL1_at := (hL1_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))).hasDerivAt
    have hexp_d : HasDerivAt (fun z => Complex.exp (L₁_loc z)) (Complex.exp (L₁_loc z₀) * deriv L₁_loc z₀) z₀ := by
      simpa [mul_comm] using hL1_at.cexp
    have hg_d : HasDerivAt (fun z => (P.eval (((d : ℕ) : ℂ) * z) - A_d) / (r_d : ℂ))
        (P.derivative.eval b_d * ((d : ℕ) : ℂ) / (r_d : ℂ)) z₀ := by
      have h1 := (((P.hasDerivAt (((d : ℕ) : ℂ) * z₀)).comp z₀
        (by simpa using (hasDerivAt_id z₀).const_mul ((d : ℕ) : ℂ))).sub_const A_d).div_const (r_d : ℂ)
      rwa [show ((d : ℕ) : ℂ) * z₀ = b_d from mul_div_cancel₀ _ hd_cne] at h1
    have heq_d := (hexp_d.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
        fun z hz => (hL1_exp z hz).symm)).unique hg_d
    rw [hL1_exp z₀ (mem_ball_self hδ₀_pos), show ((d : ℕ) : ℂ) * z₀ = b_d from mul_div_cancel₀ _ hd_cne] at heq_d
    have h1 := congrArg norm heq_d
    rw [norm_mul, norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hrd_pos.le, hP_bd,
      show ((1 - r_d : ℝ) : ℂ) * A_d - A_d = -((r_d : ℂ) * A_d) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, hA, mul_one,
      div_self hrd_pos.ne', one_mul] at h1
    have hder_c : deriv (fun z => ((((d : ℝ)⁻¹ : ℝ) : ℂ) * L₁_loc z)) z₀ =
        ((((d : ℝ)⁻¹ : ℝ) : ℂ) * deriv L₁_loc z₀) := (hL1_at.const_mul _).deriv
    rw [hder_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), h1]
    congr 1; field_simp [hd_pos.ne', hrd_pos.ne']
  have hh2_cd_loc : ContDiffOn ℝ 1 h₂_loc (Metric.ball z₀ δ₀) := by
    have hmaps : MapsTo (fun z : ℂ => ((d : ℕ) : ℂ) * z) (Metric.ball z₀ δ₀) (Metric.ball b_d δ₂) := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hsub : ((d : ℕ) : ℂ) * z - b_d = ((d : ℕ) : ℂ) * (z - z₀) := by dsimp [z₀]; field_simp [hd_cne]
      rw [hsub, norm_mul, Complex.norm_natCast]
      exact (lt_div_iff₀' hd_pos).mp (lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _)))
    exact contDiffOn_const.mul ((hh₂_cd.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id).contDiffOn hmaps)
  have hh2_0_loc : h₂_loc z₀ = 0 := by
    dsimp [h₂_loc]; rw [show ((d : ℕ) : ℂ) * z₀ = b_d from mul_div_cancel₀ _ hd_cne, hh₂_0, mul_zero]
  have hh2_grad_loc : gradSqReal h₂_loc z₀ =
      (((K₁.map (fun ck => 2 * (ξ_d ck).re)).sum) * (‖P.derivative.eval b_d‖ / r_d)) ^ 2 := by
    have hmaps : ((d : ℕ) : ℂ) * z₀ = b_d := mul_div_cancel₀ _ hd_cne
    have hd_raw : DifferentiableAt ℝ h₂_raw b_d :=
      (hh₂_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₂_pos))
    let L : ℂ →L[ℝ] ℂ := (d : ℝ) • ContinuousLinearMap.id ℝ ℂ
    have hL : HasFDerivAt (fun u : ℂ => ((d : ℕ) : ℂ) * u) L z₀ :=
      (L.hasFDerivAt (x := z₀)).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [L, Complex.real_smul])
    have hcomp := ((hmaps ▸ hd_raw).hasFDerivAt.comp z₀ hL).const_mul ((d : ℝ)⁻¹)
    have hpx : partialX h₂_loc z₀ = partialX h₂_raw b_d := by
      simpa [partialX, h₂_loc, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hd_pos.ne', hmaps] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hcomp.fderiv
    have hpy : partialY h₂_loc z₀ = partialY h₂_raw b_d := by
      simpa [partialY, h₂_loc, Function.comp_def, L, map_smul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hd_pos.ne', hmaps] using congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hcomp.fderiv
    unfold gradSqReal; rw [hpx, hpy]; exact hgrad_h2_raw
  have hloc1 : ∀ z ∈ Metric.ball z₀ δ₀, p_d z = max (h₁_loc z) 0 := fun z hz => by
    rw [hh1_eq z hz]; dsimp [p_d, w₁, logPos]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le,
      mul_max_of_nonneg _ _ (inv_nonneg.mpr hd_pos.le), mul_zero, max_comm]
  have hloc2 : ∀ z ∈ Metric.ball z₀ δ₀, n_d z = max (h₂_loc z) 0 := fun z hz => by
    have hz' : ‖z - z₀‖ < δ₀ := by simpa [mem_ball, dist_eq_norm] using hz
    have hdz : ((d : ℕ) : ℂ) * z ∈ Metric.ball b_d δ₂ := by
      rw [mem_ball, dist_eq_norm]
      have hsub : ((d : ℕ) : ℂ) * z - b_d = ((d : ℕ) : ℂ) * (z - z₀) := by dsimp [z₀]; field_simp [hd_cne]
      rw [hsub, norm_mul, Complex.norm_natCast]
      exact (lt_div_iff₀' hd_pos).mp (lt_of_lt_of_le hz' ((min_le_left _ _).trans (min_le_right _ _)))
    have hmax := hh₂_max (((d : ℕ) : ℂ) * z) hdz
    change ((d : ℝ)⁻¹) * w₂ (((d : ℕ) : ℂ) * z) = max (((d : ℝ)⁻¹) * h₂_raw (((d : ℕ) : ℂ) * z)) 0
    exact (congrArg (fun r => ((d : ℝ)⁻¹) * r) hmax).trans
      (by rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hd_pos.le), mul_zero])
  have hg1_pos : 0 < gradSqReal h₁_loc z₀ := by
    rw [hh1_grad]; exact sq_pos_of_pos (div_pos (by linarith only [hP'bd_lo, hδ_lt]) hrd_pos)
  have hg2_pos : 0 < gradSqReal h₂_loc z₀ := by
    rw [hh2_grad_loc]
    exact sq_pos_of_pos (mul_pos (by linarith only [hsl_d, hδ_lt]) (div_pos (by linarith only [hP'bd_lo, hδ_lt]) hrd_pos))
  have hacf := lemma_4_1_c_acf_monotone_and_lower hp_phase hn_phase hdisj_mac hδ₀_pos (min_le_right _ _)
    hh1_cd hh2_cd_loc hh1_0 hh2_0_loc hg1_pos hg2_pos hloc1 hloc2
  have hg_prod_ge : 1 - 34 * δ ≤ Real.sqrt (gradSqReal h₁_loc z₀) * Real.sqrt (gradSqReal h₂_loc z₀) := by
    have ha_ge : 1 - 16 * δ ≤ ‖P.derivative.eval b_d‖ / r_d := by
      rw [le_div_iff₀ hrd_pos]; nlinarith only [hP'bd_lo, hrd_le1, hδ_lt, hrd_pos]
    have hg1_eq : Real.sqrt (gradSqReal h₁_loc z₀) = ‖P.derivative.eval b_d‖ / r_d := by
      rw [hh1_grad, Real.sqrt_sq (by linarith only [ha_ge, hδ_lt])]
    have hg2_eq : Real.sqrt (gradSqReal h₂_loc z₀) =
        ((K₁.map (fun ck => 2 * (ξ_d ck).re)).sum) * (‖P.derivative.eval b_d‖ / r_d) := by
      rw [hh2_grad_loc, Real.sqrt_sq (mul_nonneg (by linarith only [hsl_d, hδ_lt]) (by linarith only [ha_ge, hδ_lt]))]
    rw [hg1_eq, hg2_eq]
    have h2_ge : (1 - 2 * δ) * (1 - 16 * δ) ≤
        ((K₁.map (fun ck => 2 * (ξ_d ck).re)).sum) * (‖P.derivative.eval b_d‖ / r_d) :=
      mul_le_mul hsl_d ha_ge (by linarith only [hδ_lt]) (by linarith only [hsl_d, hδ_lt])
    have hprod := mul_le_mul ha_ge h2_ge (by nlinarith only [hδ_pos, hδ_lt]) (by linarith only [ha_ge, hδ_lt])
    have hcub : 1 - 34 * δ ≤ (1 - 16 * δ) * ((1 - 2 * δ) * (1 - 16 * δ)) := by
      have hd_eq : (1 - 16 * δ) * ((1 - 2 * δ) * (1 - 16 * δ)) - (1 - 34 * δ) =
          δ ^ 2 * (320 - 512 * δ) := by ring
      have hnn : 0 ≤ δ ^ 2 * (320 - 512 * δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ_lt])
      linarith only [hd_eq, hnn]
    exact hcub.trans hprod

  have hmarkov_Ud : ∀ w ∈ U_d, ‖P.derivative.eval w‖ ≤ 40 * (d : ℝ) := by
    intro w hw
    have hK_ne : K_idx.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hK_card
      nlinarith only [hK_card, hδ_lt, hd_pos]
    obtain ⟨j₀, hj₀⟩ := hK_ne
    have hcj₀_U : c j₀ ∈ U_d := hV_sub_Ud (Finset.mem_filter.mp hj₀).2
    have hUd_bdd : Bornology.IsBounded U_d := by
      have hpre : U_d ⊆ {z : ℂ | ‖P.eval z‖ ≤ 2} := fun z hz => by
        have h1 : ‖P.eval z - A_d‖ < r_d := by
          simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A_d r_d) p₀_d hz
        calc ‖P.eval z‖ = ‖(P.eval z - A_d) + A_d‖ := by ring_nf
          _ ≤ ‖P.eval z - A_d‖ + ‖A_d‖ := norm_add_le _ _
          _ ≤ 2 := by rw [hA]; linarith only [h1, hrd_le1]
      obtain ⟨M_b, _, hMb⟩ := s2_poly_bounded_preimage hd2 hP_norm.1 2
      exact (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr
        ⟨M_b, fun z hz => mem_closedBall_zero_iff.mpr (hMb z (hpre hz))⟩
    let Q := P - C A_d
    have hQ_deg : Q.natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le _ _) (by simp [hP_norm.1])
    have hQ_der : Q.derivative.eval w = P.derivative.eval w := by dsimp [Q]; simp
    have hQ_le1 : ∀ z ∈ closure U_d, ‖Q.eval z‖ ≤ 1 := by
      intro z hz
      have hcl := closure_mono (Set.image_subset_iff.mpr (connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A_d r_d) p₀_d))
        (image_closure_subset_closure_image P.continuous ⟨z, hz, rfl⟩)
      have h1 : ‖P.eval z - A_d‖ ≤ r_d := by
        simpa [mem_closedBall, dist_eq_norm] using closure_ball_subset_closedBall hcl
      simpa [Q] using h1.trans hrd_le1
    have hdist_ge : (d : ℝ) / 2 ≤ ‖c j₀ - b_d‖ := by
      have htri := norm_sub_norm_le (c j₀) b_d
      have h1 := (hK_props j₀ hj₀).2
      have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith only [htri, h1, hd2_r, hbd_norm, hδ_lt]
    have hne_z : c j₀ ≠ b_d := fun hEq => by
      rw [hEq, sub_self, norm_zero] at hdist_ge; linarith only [hdist_ge, hd_pos]
    have hcm := ChebyshevMarkovContinuum.continuum_markov d Q (closure U_d) 1 (by omega) hQ_deg
      hUd_bdd.isCompact_closure hUd_nh.2.1.closure zero_le_one hQ_le1
      (c j₀) (subset_closure hcj₀_U) b_d hbd_fr.1 hne_z w (subset_closure hw)
    rw [hQ_der, mul_one] at hcm
    have hexp2_le : Real.exp 2 + Real.exp (-2) ≤ 20 := by
      have hnh : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
      have hph : Real.exp (1 / 2) ≤ 2 := by
        have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith only [hnh, hmul, Real.exp_pos (1 / 2)]
      have he2 : Real.exp 2 ≤ 16 := by
        have h4 : (Real.exp (1 / 2)) ^ 4 = Real.exp 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hp4 := pow_le_pow_left₀ (Real.exp_pos _).le hph 4
        norm_num at hp4; linarith only [h4, hp4]
      have hem2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith only [he2, hem2]
    have hdiv_le : (Real.exp 2 + Real.exp (-2)) * (d : ℝ) ^ 2 / ‖c j₀ - b_d‖ ≤ 40 * (d : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (half_pos hd_pos) hdist_ge)]
      nlinarith only [hexp2_le, hdist_ge, hd_pos, sq_nonneg (d : ℝ)]
    exact hcm.trans hdiv_le

  have hP'_prod : ∀ w : ℂ, P.derivative.eval (((d : ℕ) : ℂ) * w) = ∏ j : Fin (d - 1), (1 - w / u_pts j) := by
    intro w
    rw [show P = criticalPolynomial c from rfl, derivative_eval_criticalPolynomial]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [u_pts]; field_simp [hd_cne]
  have hre_sum_G : ∀ w : ℂ, ((d : ℝ)⁻¹) * (∑ j ∈ G', (w / u_pts j).re) = (μ_G * w).re := by
    intro w
    have h1 : μ_G * w = ((((d : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ j ∈ G', (w / u_pts j) := by
      dsimp [μ_G]
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [inv_mul_eq_div]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

  have hp_pt : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16),
      p_d z ≤ max 0 (-(μ_G * z).re) + (2 * ‖z‖ ^ 2 + η_B + 14 * δ) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 / 16 := mem_ball_zero_iff.mp hz
    set M_z : ℝ := Real.exp ((d : ℝ) * (max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2 + η_B))
    have hMz_ge1 : 1 ≤ M_z := Real.one_le_exp (mul_nonneg hd_pos.le (by positivity))
    have hP'_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖P.derivative.eval (((t : ℂ) * (((d : ℕ) : ℂ) * z)))‖ ≤ M_z := by
      intro t ht
      set wt : ℂ := (t : ℂ) * z
      have hwt_le : ‖wt‖ ≤ ‖z‖ := by
        dsimp [wt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg z) ht.2
      have hrew : (t : ℂ) * (((d : ℕ) : ℂ) * z) = ((d : ℕ) : ℂ) * wt := by dsimp [wt]; ring
      rw [hrew, hP'_prod wt, norm_prod, ← hGB_union, Finset.prod_union hGB_disj]
      have hG_prod : (∏ j ∈ G', ‖1 - wt / u_pts j‖) ≤
          Real.exp ((d : ℝ) * (max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2)) := by
        have hfac : ∀ j ∈ G', ‖1 - wt / u_pts j‖ ≤ Real.exp (-t * (z / u_pts j).re + 2 * ‖z‖ ^ 2) := by
          intro j hj
          have h1 := norm_one_sub_le_exp_re (wt / u_pts j)
          have hre_t : -(wt / u_pts j).re = -t * (z / u_pts j).re := by
            dsimp [wt]; rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            ring
          have hnorm_t : ‖wt / u_pts j‖ ^ 2 / 2 ≤ 2 * ‖z‖ ^ 2 := by
            have hle2 : ‖wt / u_pts j‖ ≤ 2 * ‖z‖ := by
              rw [norm_div, div_eq_mul_inv, ← norm_inv]
              have hm := mul_le_mul hwt_le (hGu_inv_le j hj) (norm_nonneg _) (norm_nonneg _)
              linarith only [hm]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hle2 2
            have h4z : (2 * ‖z‖) ^ 2 / 2 = 2 * ‖z‖ ^ 2 := by ring
            linarith only [hsq, h4z]
          exact h1.trans (Real.exp_le_exp.mpr (by linarith only [hre_t, hnorm_t]))
        have hpr : (∏ j ∈ G', ‖1 - wt / u_pts j‖) ≤
            ∏ j ∈ G', Real.exp (-t * (z / u_pts j).re + 2 * ‖z‖ ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        rw [← Real.exp_sum] at hpr
        refine hpr.trans (Real.exp_le_exp.mpr ?_)
        have hsum_eq : (∑ j ∈ G', (-t * (z / u_pts j).re + 2 * ‖z‖ ^ 2)) =
            (d : ℝ) * (-t * (μ_G * z).re) + (G'.card : ℝ) * (2 * ‖z‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          have hre := hre_sum_G z
          have hre' : (∑ j ∈ G', (z / u_pts j).re) = (d : ℝ) * (μ_G * z).re := by
            exact (inv_mul_eq_iff_eq_mul₀ hd_pos.ne').mp hre
          rw [hre']; ring
        rw [hsum_eq]
        have ht_max : -t * (μ_G * z).re ≤ max 0 (-(μ_G * z).re) := by
          by_cases hneg : 0 ≤ -(μ_G * z).re
          · rw [max_eq_right hneg]
            have : -t * (μ_G * z).re = t * (-(μ_G * z).re) := by ring
            rw [this]; exact mul_le_of_le_one_left hneg ht.2
          · push Not at hneg; rw [max_eq_left hneg.le]
            nlinarith only [hneg, ht.1]
        have h1 : (d : ℝ) * (-t * (μ_G * z).re) ≤ (d : ℝ) * max 0 (-(μ_G * z).re) :=
          mul_le_mul_of_nonneg_left ht_max hd_pos.le
        have h2 : (G'.card : ℝ) * (2 * ‖z‖ ^ 2) ≤ (d : ℝ) * (2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hG_card_le (by positivity)
        have hrew_d : (d : ℝ) * (max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2) =
            (d : ℝ) * max 0 (-(μ_G * z).re) + (d : ℝ) * (2 * ‖z‖ ^ 2) := by ring
        linarith only [h1, h2, hrew_d]
      have hB_prod : (∏ j ∈ B', ‖1 - wt / u_pts j‖) ≤ Real.exp ((d : ℝ) * η_B) := by
        have hfac : ∀ j ∈ B', ‖1 - wt / u_pts j‖ ≤ Real.exp (-Real.log ‖u_pts j‖) := by
          intro j hj
          have hu_lt := (hB'_iff j).mp hj
          have hu_pos : 0 < ‖u_pts j‖ := norm_pos_iff.mpr (hu_ne j)
          have hsub : 1 - wt / u_pts j = (u_pts j - wt) / u_pts j := by
            rw [sub_div, div_self (hu_ne j)]
          rw [hsub, norm_div, Real.exp_neg, Real.exp_log hu_pos, ← one_div]
          refine div_le_div_of_nonneg_right ?_ hu_pos.le
          calc ‖u_pts j - wt‖ ≤ ‖u_pts j‖ + ‖wt‖ := norm_sub_le _ _
            _ ≤ 1 / 2 + 1 / 16 := by linarith only [hu_lt, hwt_le, hz_lt]
            _ ≤ 1 := by norm_num
        have hpr : (∏ j ∈ B', ‖1 - wt / u_pts j‖) ≤ ∏ j ∈ B', Real.exp (-Real.log ‖u_pts j‖) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        rw [← Real.exp_sum] at hpr
        have heq : (∑ j ∈ B', (-Real.log ‖u_pts j‖)) = (d : ℝ) * η_B := by
          dsimp [η_B]; rw [mul_inv_cancel_left₀ hd_pos.ne']
        rwa [heq] at hpr
      calc (∏ j ∈ G', ‖1 - wt / u_pts j‖) * (∏ j ∈ B', ‖1 - wt / u_pts j‖)
          ≤ Real.exp ((d : ℝ) * (max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2)) * Real.exp ((d : ℝ) * η_B) :=
            mul_le_mul hG_prod hB_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
        _ = M_z := by dsimp [M_z]; rw [← Real.exp_add]; congr 1; ring
    have hP_val : ‖P.eval (((d : ℕ) : ℂ) * z)‖ ≤ (d : ℝ) * M_z := by
      let g : ℝ → ℂ := fun t => P.eval ((t : ℂ) * (((d : ℕ) : ℂ) * z))
      have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt g ((P.derivative.eval ((t : ℂ) * (((d : ℕ) : ℂ) * z))) * (((d : ℕ) : ℂ) * z))
            (Set.Icc 0 1) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (((d : ℕ) : ℂ) * z)) (((d : ℕ) : ℂ) * z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (((d : ℕ) : ℂ) * z)
        exact ((P.hasDerivAt _).comp t h1).hasDerivWithinAt
      have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(P.derivative.eval ((t : ℂ) * (((d : ℕ) : ℂ) * z))) * (((d : ℕ) : ℂ) * z)‖ ≤ (d : ℝ) * M_z := by
        intro t ht
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hP'_seg t ht
        have h2 : (d : ℝ) * ‖z‖ ≤ (d : ℝ) := mul_le_of_le_one_right hd_pos.le (by linarith only [hz_lt])
        calc ‖P.derivative.eval ((t : ℂ) * (((d : ℕ) : ℂ) * z))‖ * ((d : ℝ) * ‖z‖)
            ≤ M_z * (d : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (d : ℝ) * M_z := mul_comm _ _
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := fun t => (P.derivative.eval ((t : ℂ) * (((d : ℕ) : ℂ) * z))) * (((d : ℕ) : ℂ) * z))
        (s := Set.Icc 0 1) (C := (d : ℝ) * M_z)
        (fun t ht => hg_d t ht) hg_bd (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hg0 : g 0 = 0 := by simp [g, hP_norm.2.1]
      have hg1 : g 1 = P.eval (((d : ℕ) : ℂ) * z) := by simp [g]
      rw [hg1, hg0, sub_zero] at hmvt
      norm_num at hmvt
      exact hmvt
    have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have h40dM_ge1 : 1 ≤ (40 * (d : ℝ)) * M_z := by nlinarith only [hd2_r, hMz_ge1]
    have hquot_le : ‖P.eval (((d : ℕ) : ℂ) * z) - A_d‖ / r_d ≤ (40 * (d : ℝ)) * M_z := by
      rw [div_le_iff₀ hrd_pos]
      have h1 : ‖P.eval (((d : ℕ) : ℂ) * z) - A_d‖ ≤ (d : ℝ) * M_z + 1 := by
        calc ‖P.eval (((d : ℕ) : ℂ) * z) - A_d‖ ≤ ‖P.eval (((d : ℕ) : ℂ) * z)‖ + ‖A_d‖ := norm_sub_le _ _
          _ ≤ (d : ℝ) * M_z + 1 := by rw [hA]; linarith only [hP_val]
      have h2 : (d : ℝ) * M_z + 1 ≤ (40 * (d : ℝ)) * M_z * r_d := by
        have hr_ge : (1 / 2 : ℝ) ≤ r_d := by linarith only [hr_Ioo.1, hδ_lt]
        have hM_nn : 0 ≤ (40 * (d : ℝ)) * M_z := by positivity
        have hm := mul_le_mul_of_nonneg_left hr_ge hM_nn
        have hdM_ge2 : 2 ≤ (d : ℝ) * M_z := by nlinarith only [hd2_r, hMz_ge1]
        have hm' : 20 * ((d : ℝ) * M_z) ≤ (40 * (d : ℝ)) * M_z * r_d := by linarith only [hm]
        linarith only [hm', hdM_ge2]
      exact h1.trans h2
    dsimp [p_d, w₁, logPos]
    have hmax_le : max 0 (Real.log (‖P.eval (((d : ℕ) : ℂ) * z) - A_d‖ / r_d)) ≤
        Real.log ((40 * (d : ℝ)) * M_z) := by
      refine max_le (Real.log_nonneg h40dM_ge1) ?_
      by_cases h0 : ‖P.eval (((d : ℕ) : ℂ) * z) - A_d‖ = 0
      · rw [h0, zero_div, Real.log_zero]
        exact Real.log_nonneg h40dM_ge1
      · exact Real.log_le_log (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hrd_pos) hquot_le
    have hmul := mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hd_pos.le)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hmul
    have hrew : ((d : ℝ)⁻¹) * (Real.log (40 * (d : ℝ)) +
        (d : ℝ) * (max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2 + η_B)) =
        ((d : ℝ)⁻¹) * Real.log (40 * (d : ℝ)) + max 0 (-(μ_G * z).re) + 2 * ‖z‖ ^ 2 + η_B := by
      field_simp [hd_pos.ne']; ring
    rw [hrew] at hmul
    linarith only [hmul, hlog40d]

  have hn_pt : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16), P.derivative.eval (((d : ℕ) : ℂ) * z) ≠ 0 →
      n_d z ≤ max 0 ((μ_G * z).re) + (12 * ‖z‖ ^ 2 + 14 * δ) +
        ((d : ℝ)⁻¹) * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|) := by
    intro z hz hnz
    have hz_lt : ‖z‖ < 1 / 16 := mem_ball_zero_iff.mp hz
    by_cases hdz : ((d : ℕ) : ℂ) * z ∈ U_d
    · have hK₁_le : K₁ ≤ (criticalCopies P).filter (fun ck => ck ∈ U_d) :=
        Multiset.le_iff_count.mpr fun ck => by
          by_cases hck : ck ∈ V
          · simp [K₁, hck, hV_sub_Ud hck]
          · simp [K₁, hck]
      have hle_u := greenSum_le_log_markov_div_deriv hd2 hP_norm hrd_pos (by positivity : 0 < 40 * (d : ℝ))
        hp₀_bd hmarkov_Ud hξd_d hξd_b K₁ hK₁_le hdz hnz
      have hn_le1 : n_d z ≤ ((d : ℝ)⁻¹) * Real.log (40 * (d : ℝ)) -
          ((d : ℝ)⁻¹) * Real.log ‖P.derivative.eval (((d : ℕ) : ℂ) * z)‖ := by
        dsimp [n_d, w₂]; rw [if_pos hdz, ← mul_sub]
        exact mul_le_mul_of_nonneg_left hle_u (inv_nonneg.mpr hd_pos.le)
      have hfac_nz : ∀ j : Fin (d - 1), 1 - z / u_pts j ≠ 0 := by
        intro j h0
        apply hnz; rw [hP'_prod z]
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have hlog_prod : -Real.log ‖P.derivative.eval (((d : ℕ) : ℂ) * z)‖ =
          (∑ j ∈ G', (-Real.log ‖1 - z / u_pts j‖)) + (∑ j ∈ B', (-Real.log ‖1 - z / u_pts j‖)) := by
        rw [hP'_prod z, norm_prod]
        have hsum_log : ∀ (S : Finset (Fin (d - 1))),
            Real.log (∏ j ∈ S, ‖1 - z / u_pts j‖) = ∑ j ∈ S, Real.log ‖1 - z / u_pts j‖ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S' haS ih =>
            rw [Finset.prod_insert haS, Finset.sum_insert haS,
              Real.log_mul (norm_ne_zero_iff.mpr (hfac_nz a))
                (Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hfac_nz j)), ih]
        rw [hsum_log Finset.univ, ← hGB_union, Finset.sum_union hGB_disj, neg_add,
          ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      have hG_sum : ((d : ℝ)⁻¹) * (∑ j ∈ G', (-Real.log ‖1 - z / u_pts j‖)) ≤
          (μ_G * z).re + 12 * ‖z‖ ^ 2 := by
        have hfac : ∀ j ∈ G', -Real.log ‖1 - z / u_pts j‖ ≤ (z / u_pts j).re + 12 * ‖z‖ ^ 2 := by
          intro j hj
          have hw_le : ‖z / u_pts j‖ ≤ 2 * ‖z‖ := by
            rw [norm_div, div_eq_mul_inv, ← norm_inv, mul_comm 2]
            exact mul_le_mul_of_nonneg_left (hGu_inv_le j hj) (norm_nonneg z)
          have hw14 : ‖z / u_pts j‖ ≤ 1 / 4 := by linarith only [hw_le, hz_lt]
          have hexp := exp_re_le_norm_one_sub hw14
          have hlg := Real.log_le_log (Real.exp_pos _) hexp
          rw [Real.log_exp] at hlg
          have hsq : 3 * ‖z / u_pts j‖ ^ 2 ≤ 12 * ‖z‖ ^ 2 := by
            have h0 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
            have hr : (2 * ‖z‖) ^ 2 = 4 * ‖z‖ ^ 2 := by ring
            linarith only [h0, hr]
          linarith only [hlg, hsq]
        have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfac) (inv_nonneg.mpr hd_pos.le)
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, hre_sum_G z] at h1
        have h2 : ((d : ℝ)⁻¹) * ((G'.card : ℝ) * (12 * ‖z‖ ^ 2)) ≤ 12 * ‖z‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right ((inv_mul_le_one₀ hd_pos).mpr hG_card_le) (by positivity : 0 ≤ 12 * ‖z‖ ^ 2)
          have hr : ((d : ℝ)⁻¹) * ((G'.card : ℝ) * (12 * ‖z‖ ^ 2)) =
              (((d : ℝ)⁻¹) * (G'.card : ℝ)) * (12 * ‖z‖ ^ 2) := by ring
          linarith only [hm, hr]
        linarith only [h1, h2]
      have hB_sum : ∀ j ∈ B', -Real.log ‖1 - z / u_pts j‖ ≤ |Real.log ‖z - u_pts j‖| := by
        intro j hj
        have hu_lt := (hB'_iff j).mp hj
        have hu_pos : 0 < ‖u_pts j‖ := norm_pos_iff.mpr (hu_ne j)
        have hsub : 1 - z / u_pts j = (u_pts j - z) / u_pts j := by
          rw [sub_div, div_self (hu_ne j)]
        have hzu_pos : 0 < ‖z - u_pts j‖ := by
          rw [norm_sub_rev]; exact norm_pos_iff.mpr fun h0 => hfac_nz j (by rw [hsub, h0, zero_div])
        have hge : ‖z - u_pts j‖ ≤ ‖1 - z / u_pts j‖ := by
          rw [hsub, norm_div, norm_sub_rev, le_div_iff₀ hu_pos]
          exact mul_le_of_le_one_right (norm_nonneg _) (by linarith only [hu_lt])
        have hlt1 : ‖z - u_pts j‖ < 1 := by
          calc ‖z - u_pts j‖ ≤ ‖z‖ + ‖u_pts j‖ := norm_sub_le _ _
            _ < 1 / 16 + 1 / 2 := by linarith only [hz_lt, hu_lt]
            _ < 1 := by norm_num
        have hlg := Real.log_le_log hzu_pos hge
        rw [abs_of_neg (Real.log_neg hzu_pos hlt1)]
        linarith only [hlg]
      have hB_mul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB_sum) (inv_nonneg.mpr hd_pos.le)
      have htot : n_d z ≤ ((d : ℝ)⁻¹) * Real.log (40 * (d : ℝ)) + ((μ_G * z).re + 12 * ‖z‖ ^ 2) +
          ((d : ℝ)⁻¹) * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|) := by
        have hrew : -((d : ℝ)⁻¹ * Real.log ‖P.derivative.eval (((d : ℕ) : ℂ) * z)‖) =
            ((d : ℝ)⁻¹) * (-Real.log ‖P.derivative.eval (((d : ℕ) : ℂ) * z)‖) := by ring
        rw [sub_eq_add_neg, hrew, hlog_prod, mul_add] at hn_le1
        linarith only [hn_le1, hG_sum, hB_mul]
      have hre_le : (μ_G * z).re ≤ max 0 ((μ_G * z).re) := le_max_right _ _
      linarith only [htot, hre_le, hlog40d]
    · have h0 : n_d z = 0 := by dsimp [n_d, w₂]; rw [if_neg hdz, mul_zero]
      rw [h0]
      have hnn : 0 ≤ ((d : ℝ)⁻¹) * (∑ j ∈ B', |Real.log ‖z - u_pts j‖|) :=
        mul_nonneg (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hmax_nn : 0 ≤ max 0 ((μ_G * z).re) := le_max_left _ _
      have hz2_nn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      linarith only [hnn, hmax_nn, hz2_nn, hδ_pos]

  have hP_fin : (criticalPoints P).Finite :=
    (dualSmaleD_attained d hd2 P hP_norm.1 0 (by rw [hP_norm.2.2]; exact one_ne_zero)).1
  have hdisc_upper : ∀ t : ℝ, s_mac ≤ t → t ≤ 1 / 32 →
      discAvgSq p_d z₀ t + discAvgSq n_d z₀ t ≤ ‖μ_G‖ ^ 2 * (t ^ 2 / 4) + 1100 * t ^ 3 :=
    fun t ht_lo ht_hi =>
      disc_upper_bound_helper hd_pos hd_cne hP_fin (fun j hj => (hB'_iff j).mp hj) hS
        rfl rfl hsmac_pos rfl hB_card hηB_le (by linarith only [hμG_hi, hδ_lt]) hz₀_le_4δ
        hp_phase hn_phase hp_pt hn_pt ht_lo ht_hi

  have hμG_lo : 1 - 4500 * s_mac ≤ ‖μ_G‖ := by
    have hlow := lemma_4_1_c_disc_avg_lower hp_phase hn_phase hsmac_pos
      (by dsimp [R_mac]; linarith only [hsmac_lt] : s_mac < R_mac)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hacf.2.2.2.1
    have hhi := hdisc_upper s_mac le_rfl (by linarith only [hsmac_lt])
    have hcomb : (1 - 34 * δ) * s_mac ^ 2 / 4 ≤ ‖μ_G‖ ^ 2 * (s_mac ^ 2 / 4) + 1100 * s_mac ^ 3 := by
      have h1 : (1 - 34 * δ) * s_mac ^ 2 / 4 ≤
          Real.sqrt (gradSqReal h₁_loc z₀) * Real.sqrt (gradSqReal h₂_loc z₀) * s_mac ^ 2 / 4 := by
        have hs2 : 0 < s_mac ^ 2 := sq_pos_of_pos hsmac_pos
        nlinarith only [hg_prod_ge, hs2]
      exact h1.trans (hlow.trans hhi)
    have hsq_lo : 1 - 4500 * s_mac ≤ ‖μ_G‖ ^ 2 := by
      have hpos4 : 0 < s_mac ^ 2 / 4 := by positivity
      have h1 : 1 - 34 * δ - 4400 * s_mac ≤ ‖μ_G‖ ^ 2 := by
        have hmul : (1 - 34 * δ - 4400 * s_mac) * (s_mac ^ 2 / 4) =
            (1 - 34 * δ) * s_mac ^ 2 / 4 - 1100 * s_mac ^ 3 := by ring
        nlinarith only [hcomb, hmul, hpos4]
      linarith only [h1, hδ_le_smac, hsmac_pos]
    by_cases hge1 : 1 ≤ ‖μ_G‖
    · linarith only [hge1, hsmac_pos]
    · push Not at hge1
      have hnn_μ : 0 ≤ ‖μ_G‖ := norm_nonneg μ_G
      have hsq_le : ‖μ_G‖ ^ 2 ≤ ‖μ_G‖ := by nlinarith only [hge1, hnn_μ]
      linarith only [hsq_lo, hsq_le]
  have hμG_pos : 0 < ‖μ_G‖ := by linarith only [hμG_lo, hsmac_lt]
  set u₀ : ℂ := star μ_G / (‖μ_G‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖star μ_G / (‖μ_G‖ : ℂ)‖ = 1
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hμG_pos.le, div_self hμG_pos.ne']
  have hvarG : Finset.sum G' (fun j => ‖u₀ / u_pts j - 1‖ ^ 2) ≤ 9100 * s_mac * (d : ℝ) := by
    have hpt_id : ∀ j ∈ G', ‖u₀ / u_pts j - 1‖ ^ 2 =
        (‖(u_pts j)⁻¹‖ ^ 2 - 1) + 2 * (1 - (u₀ * (u_pts j)⁻¹).re) := by
      intro j _
      rw [div_eq_mul_inv]
      have hn : ‖u₀ * (u_pts j)⁻¹‖ = ‖(u_pts j)⁻¹‖ := by rw [norm_mul, hu₀_norm, one_mul]
      have hsq : ‖u₀ * (u_pts j)⁻¹ - 1‖ ^ 2 = ‖u₀ * (u_pts j)⁻¹‖ ^ 2 - 2 * (u₀ * (u_pts j)⁻¹).re + 1 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        ring
      rw [hsq, hn]; ring
    rw [Finset.sum_congr rfl hpt_id, Finset.sum_add_distrib]
    have hsum1 : (∑ j ∈ G', (‖(u_pts j)⁻¹‖ ^ 2 - 1)) ≤ 17 * δ * (d : ℝ) := by
      have hunion : K_idx ∪ (G' \ K_idx) = G' := Finset.union_sdiff_of_subset hK_sub_G
      rw [← hunion, Finset.sum_union Finset.disjoint_sdiff]
      have hK_s : (∑ j ∈ K_idx, (‖(u_pts j)⁻¹‖ ^ 2 - 1)) ≤ 5 * δ * (d : ℝ) := by
        have hterm : ∀ j ∈ K_idx, ‖(u_pts j)⁻¹‖ ^ 2 - 1 ≤ 5 * δ := fun j hj => by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hKu_inv_le j hj) 2
          nlinarith only [h1, hδ_lt, hδ_pos]
        calc (∑ j ∈ K_idx, (‖(u_pts j)⁻¹‖ ^ 2 - 1))
            ≤ ∑ _j ∈ K_idx, 5 * δ := Finset.sum_le_sum hterm
          _ = (K_idx.card : ℝ) * (5 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (5 * δ) := mul_le_mul_of_nonneg_right hK_card_le (by positivity)
          _ = 5 * δ * (d : ℝ) := by ring
      have hGK_s : (∑ j ∈ G' \ K_idx, (‖(u_pts j)⁻¹‖ ^ 2 - 1)) ≤ 12 * δ * (d : ℝ) := by
        have hterm : ∀ j ∈ G' \ K_idx, ‖(u_pts j)⁻¹‖ ^ 2 - 1 ≤ 3 := fun j hj => by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hGu_inv_le j (Finset.sdiff_subset hj)) 2
          have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
          linarith only [h1, h4]
        calc (∑ j ∈ G' \ K_idx, (‖(u_pts j)⁻¹‖ ^ 2 - 1))
            ≤ ∑ _j ∈ G' \ K_idx, (3 : ℝ) := Finset.sum_le_sum hterm
          _ = ((G' \ K_idx).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * δ * (d : ℝ)) * 3 := mul_le_mul_of_nonneg_right hGK_card (by norm_num)
          _ = 12 * δ * (d : ℝ) := by ring
      linarith only [hK_s, hGK_s]
    have hsum2 : (∑ j ∈ G', 2 * (1 - (u₀ * (u_pts j)⁻¹).re)) ≤ 9000 * s_mac * (d : ℝ) := by
      have hre_tot : (∑ j ∈ G', (u₀ * (u_pts j)⁻¹).re) = (d : ℝ) * ‖μ_G‖ := by
        rw [← Complex.re_sum, ← Finset.mul_sum]
        have hsum_G : (∑ j ∈ G', (u_pts j)⁻¹) = ((d : ℕ) : ℂ) * μ_G := by
          dsimp [μ_G]; rw [mul_inv_cancel_left₀ hd_cne]
        rw [hsum_G]
        have hstar_mul : u₀ * (((d : ℕ) : ℂ) * μ_G) = (((d : ℝ) * ‖μ_G‖ : ℝ) : ℂ) := by
          dsimp [u₀]
          have h1 : star μ_G * μ_G = ((‖μ_G‖ ^ 2 : ℝ) : ℂ) := by
            simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' μ_G
          have hnc : (‖μ_G‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμG_pos.ne'
          calc (star μ_G / (‖μ_G‖ : ℂ)) * (((d : ℕ) : ℂ) * μ_G)
              = ((d : ℕ) : ℂ) * ((star μ_G * μ_G) / (‖μ_G‖ : ℂ)) := by ring
            _ = ((d : ℕ) : ℂ) * (((‖μ_G‖ ^ 2 : ℝ) : ℂ) / (‖μ_G‖ : ℂ)) := by rw [h1]
            _ = (((d : ℝ) * ‖μ_G‖ : ℝ) : ℂ) := by
                push_cast; field_simp [hnc]
        rw [hstar_mul, Complex.ofReal_re]
      have hrew : (∑ j ∈ G', 2 * (1 - (u₀ * (u_pts j)⁻¹).re)) =
          2 * ((G'.card : ℝ) - (d : ℝ) * ‖μ_G‖) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hre_tot]
      rw [hrew]
      nlinarith only [hG_card_le, hμG_lo, hd_pos]
    nlinarith only [hsum1, hsum2, hδ_le_smac, hsmac_pos, hd_pos]

  set T_mac : ℝ := Real.exp (-S / 36)
  have hTmac_pos : 0 < T_mac := Real.exp_pos _
  have hs_le_T : s_mac ≤ T_mac := Real.exp_le_exp.mpr (by linarith only [hS])
  have hT_lt_Rmac : T_mac < R_mac := by dsimp [R_mac]; linarith only [hT36_small]
  set J_mac : ℝ := dirichletEnergy p_d z₀ s_mac * dirichletEnergy n_d z₀ s_mac / s_mac ^ 4
  have hJmac_nn : 0 ≤ J_mac :=
    div_nonneg (mul_nonneg (hp_phase.dirichletEnergy_nonneg hsmac_pos.le)
      (hn_phase.dirichletEnergy_nonneg hsmac_pos.le)) (by positivity)
  have hJ_ge_on : ∀ r, s_mac ≤ r → r ≤ T_mac →
      J_mac * r ^ 4 ≤ dirichletEnergy p_d z₀ r * dirichletEnergy n_d z₀ r := by
    intro r hr_lo hr_hi
    have hr0 : 0 < r := lt_of_lt_of_le hsmac_pos hr_lo
    have hm := hacf.1 s_mac r hsmac_pos hr_lo (lt_of_le_of_lt hr_hi hT_lt_Rmac)
    exact (le_div_iff₀ (by positivity : 0 < r ^ 4)).mp hm
  have hann := lemma_4_1_c_annulus_avg_lower hp_phase hn_phase hsmac_pos hs_le_T hT_lt_Rmac hJmac_nn hJ_ge_on
  have hdisc_T := hdisc_upper T_mac hs_le_T (by linarith only [hT36_small])
  have hJmac_hi : J_mac ≤ (Real.pi / 2) ^ 2 * (1 + 10000 * T_mac) := by
    have hcomb := hann.trans hdisc_T
    have hs_div_T : s_mac ^ 2 / T_mac ^ 2 = T_mac ^ 2 := by
      rw [hsmac_eq_sq]; field_simp [hTmac_pos.ne']
    rw [hs_div_T] at hcomb
    have hfac_ge : 1 - 2 * T_mac ≤ (1 - T_mac ^ 2) ^ 2 := by
      have hid : (1 - T_mac ^ 2) ^ 2 = 1 - 2 * T_mac ^ 2 + T_mac ^ 4 := by ring
      have hT4 : 0 ≤ T_mac ^ 4 := by positivity
      nlinarith only [hid, hT4, hTmac_pos, hT36_small]
    have hμG_sq_T : ‖μ_G‖ ^ 2 + 4400 * T_mac ≤ 1 + 4450 * T_mac := by
      have hδ_le_T : δ ≤ T_mac := hδ_le_smac.trans hs_le_T
      have h1 : ‖μ_G‖ ≤ 1 + 10 * T_mac := by linarith only [hμG_hi, hδ_le_T]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hr : (1 + 10 * T_mac) ^ 2 = 1 + 20 * T_mac + 100 * T_mac ^ 2 := by ring
      nlinarith only [h2, hr, hTmac_pos, hT36_small]
    have hdiv_T : (Real.sqrt J_mac / (2 * Real.pi)) * (1 - 2 * T_mac) ≤ (1 + 4450 * T_mac) / 4 := by
      have h1 : (Real.sqrt J_mac / (2 * Real.pi)) * T_mac ^ 2 * (1 - 2 * T_mac) ≤
          (1 + 4450 * T_mac) * (T_mac ^ 2 / 4) := by
        have hm1 : (Real.sqrt J_mac / (2 * Real.pi)) * T_mac ^ 2 * (1 - 2 * T_mac) ≤
            (Real.sqrt J_mac / (2 * Real.pi)) * T_mac ^ 2 * (1 - T_mac ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hfac_ge (by positivity)
        have hm2 : ‖μ_G‖ ^ 2 * (T_mac ^ 2 / 4) + 1100 * T_mac ^ 3 ≤ (1 + 4450 * T_mac) * (T_mac ^ 2 / 4) := by
          have hT2_p : 0 < T_mac ^ 2 := sq_pos_of_pos hTmac_pos
          have hr : 1100 * T_mac ^ 3 = (4400 * T_mac) * (T_mac ^ 2 / 4) := by ring
          nlinarith only [hT2_p, hr, hμG_sq_T]
        exact hm1.trans (hcomb.trans hm2)
      have hT2_pos : 0 < T_mac ^ 2 := sq_pos_of_pos hTmac_pos
      nlinarith only [h1, hT2_pos]
    have hrt_le : Real.sqrt J_mac ≤ (Real.pi / 2) * (1 + 4600 * T_mac) := by
      have hpos1 : 0 < 1 - 2 * T_mac := by linarith only [hT36_small]
      have h1 : Real.sqrt J_mac * (1 - 2 * T_mac) ≤ (Real.pi / 2) * (1 + 4450 * T_mac) := by
        have hm := mul_le_mul_of_nonneg_left hdiv_T (by positivity : 0 ≤ 2 * Real.pi)
        have hl : 2 * Real.pi * ((Real.sqrt J_mac / (2 * Real.pi)) * (1 - 2 * T_mac)) =
            Real.sqrt J_mac * (1 - 2 * T_mac) := by field_simp [Real.pi_pos.ne']
        have hr : 2 * Real.pi * ((1 + 4450 * T_mac) / 4) = (Real.pi / 2) * (1 + 4450 * T_mac) := by ring
        linarith only [hm, hl, hr]
      have h2 : (1 + 4450 * T_mac) ≤ (1 + 4600 * T_mac) * (1 - 2 * T_mac) := by
        nlinarith only [hTmac_pos, hT36_small]
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 hpos1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    rw [Real.sq_sqrt hJmac_nn, mul_pow] at hsq
    have hpoly_T : (1 + 4600 * T_mac) ^ 2 ≤ 1 + 10000 * T_mac := by nlinarith only [hTmac_pos, hT36_small]
    exact hsq.trans (mul_le_mul_of_nonneg_left hpoly_T (sq_nonneg _))

  refine ⟨⟨u₀, hu₀_norm, hvarG⟩, r_d, hr_Ioo, hbd_norm, hP'bd_lo, hP'bd_hi, hP_bd,
    w₁, w₂, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · have hsub : s_mac * (d : ℝ) ≤ R_mac * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [R_mac]; linarith only [hsmac_lt]) hd_pos.le
    exact IsSubharmonicPhase.mono_radius hw₁_full hsub
  · have hsub : s_mac * (d : ℝ) ≤ R_mac * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [R_mac]; linarith only [hsmac_lt]) hd_pos.le
    exact IsSubharmonicPhase.mono_radius hw₂_full hsub
  · intro w hw
    have hsub : s_mac * (d : ℝ) ≤ R_mac * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [R_mac]; linarith only [hsmac_lt]) hd_pos.le
    exact hdisj_full w (Metric.ball_subset_ball hsub hw)
  · intro R hR0 hR_lt
    set r : ℝ := R / (d : ℝ)
    have hr0 : 0 < r := div_pos hR0 hd_pos
    have hr_smac : r < s_mac := (div_lt_iff₀ hd_pos).mpr hR_lt
    have hr_Rmac : r < R_mac := lt_trans hr_smac (by dsimp [R_mac]; linarith only [hsmac_lt])
    have hR_eq : (d : ℝ) * r = R := mul_div_cancel₀ R hd_pos.ne'
    have hsc1 := dirichletEnergy_comp_scale hw₁_full hd_pos hr0
      (by rwa [mul_div_cancel_right₀ R_mac hd_pos.ne'])
    have hsc2 := dirichletEnergy_comp_scale hw₂_full hd_pos hr0
      (by rwa [mul_div_cancel_right₀ R_mac hd_pos.ne'])
    rw [hR_eq] at hsc1 hsc2
    have hprod_eq : dirichletEnergy w₁ b_d R * dirichletEnergy w₂ b_d R =
        ((d : ℝ) ^ 4) * (dirichletEnergy p_d z₀ r * dirichletEnergy n_d z₀ r) := by
      change dirichletEnergy w₁ b_d R = (d : ℝ) ^ 2 * dirichletEnergy p_d z₀ r at hsc1
      change dirichletEnergy w₂ b_d R = (d : ℝ) ^ 2 * dirichletEnergy n_d z₀ r at hsc2
      rw [hsc1, hsc2]; ring
    have hR4_eq : R ^ 4 = ((d : ℝ) ^ 4) * (r ^ 4) := by rw [← hR_eq, mul_pow]
    constructor
    · have hlo_r := hacf.2.2.1 r hr0 hr_Rmac
      have hg_sq_ge : 1 - 68 * δ ≤ gradSqReal h₁_loc z₀ * gradSqReal h₂_loc z₀ := by
        have h1 := pow_le_pow_left₀ (by linarith only [hδ_lt]) hg_prod_ge 2
        rw [mul_pow, Real.sq_sqrt hg1_pos.le, Real.sq_sqrt hg2_pos.le] at h1
        have hd2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
        have hr : (1 - 34 * δ) ^ 2 = 1 - 68 * δ + 1156 * δ ^ 2 := by ring
        linarith only [h1, hd2_nn, hr]
      have h1 : (Real.pi / 2) ^ 2 * (1 - 68 * δ) ≤
          dirichletEnergy p_d z₀ r * dirichletEnergy n_d z₀ r / r ^ 4 := by
        have hm : (Real.pi / 2) ^ 2 * (1 - 68 * δ) ≤
            (Real.pi / 2) ^ 2 * gradSqReal h₁_loc z₀ * gradSqReal h₂_loc z₀ := by
          have hm0 := mul_le_mul_of_nonneg_left hg_sq_ge (sq_nonneg (Real.pi / 2))
          have hr : (Real.pi / 2) ^ 2 * (gradSqReal h₁_loc z₀ * gradSqReal h₂_loc z₀) =
              (Real.pi / 2) ^ 2 * gradSqReal h₁_loc z₀ * gradSqReal h₂_loc z₀ := by ring
          linarith only [hm0, hr]
        exact hm.trans hlo_r
      have h2 := (le_div_iff₀ (by positivity : 0 < r ^ 4)).mp h1
      rw [hprod_eq, hR4_eq]
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (d : ℝ) ^ 4)
      have hr : (d : ℝ) ^ 4 * (((Real.pi / 2) ^ 2 * (1 - 68 * δ)) * r ^ 4) =
          ((Real.pi / 2) ^ 2 * (1 - 68 * δ)) * ((d : ℝ) ^ 4 * r ^ 4) := by ring
      linarith only [hm, hr]
    · have hhi_r := (hacf.1 r s_mac hr0 hr_smac.le (by dsimp [R_mac]; linarith only [hsmac_lt])).trans hJmac_hi
      have h2 := (div_le_iff₀ (by positivity : 0 < r ^ 4)).mp hhi_r
      rw [hprod_eq, hR4_eq]
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (d : ℝ) ^ 4)
      have hr : (d : ℝ) ^ 4 * (((Real.pi / 2) ^ 2 * (1 + 10000 * T_mac)) * r ^ 4) =
          ((Real.pi / 2) ^ 2 * (1 + 10000 * T_mac)) * ((d : ℝ) ^ 4 * r ^ 4) := by ring
      linarith only [hm, hr]

end DualSmale.Step5a
end
