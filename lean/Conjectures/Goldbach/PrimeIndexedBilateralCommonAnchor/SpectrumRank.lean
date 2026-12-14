import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSieve
import Mathlib

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

private theorem spec_gram (u : ZMod M → ℝ) (B : Finset (ZMod M)) (a : ZMod M → ℂ) :
    ((∑ n, u n * ‖∑ r ∈ B, a r * ZMod.stdAddChar (n*r)‖^2 : ℝ) : ℂ) =
      ∑ x ∈ B, ∑ y ∈ B, a x * conj (a y) * ((M : ℂ) * specHat u (x-y)) := by
  rw [Complex.ofReal_sum]
  trans ∑ n : ZMod M, ∑ x ∈ B, ∑ y ∈ B, a x * conj (a y) *
    ((u n : ℂ) * ZMod.stdAddChar (n*(x-y)))
  · refine sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, specHat_sum]

private theorem spec_gram_norm (u : ZMod M → ℝ) (B : Finset (ZMod M)) (C δ : ℝ)
    (hδ : 0 ≤ δ) (h0 : ‖specHat u 0‖ ≤ C)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖specHat u (x-y)‖ ≤ δ)
    (a : ZMod M → ℂ) :
    (∑ x ∈ B, ∑ y ∈ B, ‖a x‖ * ‖a y‖ * ‖specHat u (x-y)‖) ≤
      (C + B.card * δ) * ∑ x ∈ B, ‖a x‖^2 := by
  have hrow (x : ZMod M) (hx : x ∈ B) :
      (∑ y ∈ B, ‖a x‖ * ‖a y‖ * ‖specHat u (x-y)‖) ≤
        C * ‖a x‖^2 + δ * ‖a x‖ * ∑ y ∈ B, ‖a y‖ := by
    calc
      _ ≤ ∑ y ∈ B, ((if y = x then C * ‖a x‖^2 else 0) + δ * ‖a x‖ * ‖a y‖) := by
        refine sum_le_sum fun y hy => ?_
        by_cases he : y = x
        · subst y
          rw [ite_eq_left rfl, sub_self]
          refine le_add_of_le_of_nonneg ?_ (by positivity)
          rw [mul_comm C, sq]
          exact mul_le_mul_of_nonneg_left h0 (by positivity)
        · rw [ite_eq_right he, zero_add, mul_assoc δ, mul_comm δ]
          exact mul_le_mul_of_nonneg_left (hoff x hx y hy (Ne.symm he)) (by positivity)
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [hx]
  have hcs : (∑ x ∈ B, ‖a x‖)^2 ≤ (B.card : ℝ) * ∑ x ∈ B, ‖a x‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun x => ‖a x‖)
  calc
    _ ≤ ∑ x ∈ B, (C * ‖a x‖^2 + δ * ‖a x‖ * ∑ y ∈ B, ‖a y‖) := sum_le_sum hrow
    _ = C * (∑ x ∈ B, ‖a x‖^2) + δ * (∑ x ∈ B, ‖a x‖)^2 := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hcs hδ]

/-- Weighted Bessel inequality with uniform bounds on the diagonal
and off-diagonal entries of the Fourier Gram matrix. -/
theorem spec_bessel (u : ZMod M → ℝ) (hu : ∀ n, 0 ≤ u n)
    (B : Finset (ZMod M)) (C δ : ℝ) (hδ : 0 ≤ δ) (h0 : ‖specHat u 0‖ ≤ C)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖specHat u (x-y)‖ ≤ δ)
    (a : ZMod M → ℂ) :
    (∑ n, u n * ‖∑ r ∈ B, a r * ZMod.stdAddChar (n*r)‖^2) ≤
      (M : ℝ) * (C + B.card * δ) * ∑ r ∈ B, ‖a r‖^2 := by
  have h := congrArg norm (spec_gram u B a)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sum_nonneg fun n _ => mul_nonneg (hu n) (sq_nonneg _))] at h
  rw [h, mul_assoc (M : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (spec_gram_norm u B C δ hδ h0 hoff a)
    (Nat.cast_nonneg M))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [norm_mul, Complex.norm_conj, Complex.norm_natCast]
  exact le_of_eq (by ring)

private theorem spec_energy_pair (f : ZMod M → ℝ) (B : Finset (ZMod M)) :
    (∑ n, (f n : ℂ) * ∑ r ∈ B, conj (specHat f r) * ZMod.stdAddChar (n*r)) =
      (((M : ℝ) * ∑ r ∈ B, ‖specHat f r‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [mul_left_comm (f _ : ℂ) (conj (specHat f r)), ← mul_sum]
  rw [specHat_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_natCast]
  ring

theorem spec_energy (u : ZMod M → ℝ) (hu : ∀ n, 0 ≤ u n)
    (B : Finset (ZMod M)) (C δ : ℝ) (hδ : 0 ≤ δ) (h0 : ‖specHat u 0‖ ≤ C)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖specHat u (x-y)‖ ≤ δ)
    (f : ZMod M → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ A * u n) :
    (∑ r ∈ B, ‖specHat f r‖^2) ≤ ((∑ n, f n) / (M : ℝ)) * A * (C + B.card * δ) := by
  let S := ∑ r ∈ B, ‖specHat f r‖^2
  let G (n : ZMod M) := ∑ r ∈ B, conj (specHat f r) * ZMod.stdAddChar (n*r)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hC : 0 ≤ C := (norm_nonneg _).trans h0
  have hmass : 0 ≤ ∑ n, f n := sum_nonneg fun n _ => (hf n).1
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with hzero | hpos
  · change S ≤ _
    rw [← hzero]
    positivity
  have hpair : (M : ℝ) * S ≤ ∑ n, f n * ‖G n‖ := by
    have h := congrArg norm (spec_energy_pair f B)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM.le hS)] at h
    refine h.ge.trans ((norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf n).1]
  have hg : (∑ n, u n * ‖G n‖^2) ≤ (M : ℝ) * (C + B.card * δ) * S := by
    have h := spec_bessel u hu B C δ hδ h0 hoff (fun r => conj (specHat f r))
    simpa only [Complex.norm_conj] using h
  have hupp : (∑ n, f n * ‖G n‖^2) ≤ A * ((M : ℝ) * (C + B.card * δ) * S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hA)
    rw [mul_sum]
    exact sum_le_sum fun n _ => (mul_le_mul_of_nonneg_right (hf n).2 (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  apply le_of_mul_le_mul_right _ (show 0 < (M : ℝ)^2 * S by positivity)
  calc
    S * ((M : ℝ)^2 * S) = ((M : ℝ) * S)^2 := by ring
    _ ≤ (∑ n, f n * ‖G n‖)^2 := pow_le_pow_left₀ (mul_nonneg hM.le hS) hpair 2
    _ ≤ (∑ n, f n) * ∑ n, f n * ‖G n‖^2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun n _ => (hf n).1)
        (fun n _ => mul_nonneg (hf n).1 (sq_nonneg _)) (fun n _ => le_of_eq (by ring))
    _ ≤ (∑ n, f n) * (A * ((M : ℝ) * (C + B.card * δ) * S)) :=
      mul_le_mul_of_nonneg_left hupp hmass
    _ = _ := by field_simp

theorem spec_energy_of_domination (u : ZMod M → ℝ) (hu : ∀ n, 0 ≤ u n)
    (B : Finset (ZMod M)) (C δ : ℝ) (hδ : 0 ≤ δ) (h0 : ‖specHat u 0‖ ≤ C)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖specHat u (x-y)‖ ≤ δ)
    (f : ZMod M → ℝ) (A : ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ A * u n) :
    (∑ r ∈ B, ‖specHat f r‖^2) ≤ ((∑ n, f n) / (M : ℝ)) * A * (C + B.card * δ) := by
  rcases le_total 0 A with ha | ha
  · exact spec_energy u hu B C δ hδ h0 hoff f A ha hf
  have hz (n : ZMod M) : f n = 0 :=
    le_antisymm ((hf n).2.trans (mul_nonpos_of_nonpos_of_nonneg ha (hu n))) (hf n).1
  simp [specHat, hz]

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {α : Type*} [Fintype α]

/-- Every term in a descending enumeration is bounded by the average of its
initial segment, with multiplicity retained even when values coincide. -/
theorem spec_rank_prefix (w : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Antitone (w ∘ e) ∧
      ∀ i : Fin (Fintype.card α),
        let B := (univ.filter fun j => j ≤ i).map e.toEmbedding
        B.card = i.val + 1 ∧ ((i.val : ℝ)+1) * w (e i) ≤ ∑ x ∈ B, w x := by
  let a := (Fintype.equivFin α).symm
  let e := (Tuple.sortDesc (w ∘ a)).trans a
  have he : Antitone (w ∘ e) := Tuple.antitone_sortDesc (w ∘ a)
  refine ⟨e, he, ?_⟩
  intro i
  dsimp only
  rw [show (univ.filter fun j => j ≤ i) = Iic i by ext; simp, card_map, Fin.card_Iic]
  refine ⟨rfl, ?_⟩
  rw [sum_map]
  have h := sum_le_sum (s := Iic i) (fun j hj =>
    show w (e i) ≤ w (e j) from he (mem_Iic.mp hj))
  simpa [sum_const, Fin.card_Iic, nsmul_eq_mul] using h

theorem spec_rank (w : α → ℝ) {C : ℝ}
    (h : ∀ B : Finset α, (∑ x ∈ B, w x) ≤ C * (B.card : ℝ)^(1/8 : ℝ)) :
    ∃ e : Fin (Fintype.card α) ≃ α, Antitone (w ∘ e) ∧
      ∀ i : Fin (Fintype.card α), w (e i) ≤ C * ((i.val : ℝ)+1)^(-7/8 : ℝ) := by
  obtain ⟨e, he, hb⟩ := spec_rank_prefix w
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hc, hw⟩ := hb i
  have hsum := hw.trans (h _)
  rw [hc, Nat.cast_add, Nat.cast_one] at hsum
  have hp : 0 < (i.val : ℝ)+1 := by positivity
  rw [show (-7/8 : ℝ) = 1/8-1 by norm_num, Real.rpow_sub hp, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact hsum

end BilateralAnchor

open Finset Filter
open scoped Topology

namespace BilateralAnchor

private theorem spec_shift_summable {p : ℝ} (hp : p < -1) (J : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + J + 1)^p) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^p) (J+1)).mpr
    (Real.summable_nat_rpow.mpr hp)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h

theorem spec_series_summable :
    Summable (fun n : ℕ => ((n : ℝ)+1)^(-35/32 : ℝ)) := by
  simpa using spec_shift_summable (by norm_num : (-35/32 : ℝ) < -1) 0

theorem spec_series_tail_summable (J : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ)+J+1)^(-21/16 : ℝ)) :=
  spec_shift_summable (by norm_num) J

theorem spec_series_tail_zero :
    Tendsto (fun J : ℕ => ∑' n : ℕ, ((n : ℝ)+J+1)^(-21/16 : ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_add] using
    (tendsto_sum_nat_add (fun n : ℕ => ((n : ℝ)+1)^(-21/16 : ℝ)))

theorem spec_series_tail_tendsto (C : ℝ) :
    Tendsto (fun J : ℕ => C^(3/2 : ℝ) *
      ∑' n : ℕ, ((n : ℝ)+J+1)^(-21/16 : ℝ)) atTop (𝓝 0) := by
  simpa only [mul_zero] using spec_series_tail_zero.const_mul (C^(3/2 : ℝ))

private theorem spec_series_pow {a C y t : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (h : a^2 ≤ C * y^(-7/8 : ℝ)) :
    a^(2*t) ≤ C^t * y^((-7/8 : ℝ)*t) := by
  have h' := Real.rpow_le_rpow (sq_nonneg a) h ht
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hy,
    ← Real.rpow_natCast_mul ha] at h'
  simpa only [Nat.cast_ofNat] using h'

variable {α : Type*} [Fintype α]

/-- Rearrangement decay of the squared magnitudes implies a uniform
bound for the moment of order five halves. -/
theorem spec_series (f : α → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∃ e : Fin (Fintype.card α) ≃ α,
      ∀ i, ‖f (e i)‖^2 ≤ C * ((i.val : ℝ)+1)^(-7/8 : ℝ)) :
    (∑ x, ‖f x‖^(5/2 : ℝ)) ≤ C^(5/4 : ℝ) *
      ∑' n : ℕ, ((n : ℝ)+1)^(-35/32 : ℝ) := by
  obtain ⟨e,he⟩ := hf
  rw [← e.sum_comp (fun x => ‖f x‖^(5/2 : ℝ))]
  calc
    _ ≤ ∑ i : Fin (Fintype.card α), C^(5/4 : ℝ) * ((i.val : ℝ)+1)^(-35/32 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have h := spec_series_pow (norm_nonneg _) hC (by positivity)
        (by norm_num : (0 : ℝ) ≤ 5/4) (he i)
      rwa [show (2 : ℝ)*(5/4) = 5/2 by norm_num,
        show (-7/8 : ℝ)*(5/4) = -35/32 by norm_num] at h
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := spec_series_summable.sum_le_tsum
        ((univ : Finset (Fin (Fintype.card α))).image Fin.val) (fun _ _ => by positivity)
      rw [sum_image Fin.val_injective.injOn] at h
      exact h

/-- The cubic mass beyond the first J terms is bounded by a summable tail,
uniformly in the ambient finite type. -/
theorem spec_series_tail (f : α → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (e : Fin (Fintype.card α) ≃ α)
    (he : ∀ i, ‖f (e i)‖^2 ≤ C * ((i.val : ℝ)+1)^(-7/8 : ℝ)) (J : ℕ) :
    (∑ i ∈ (univ.filter fun i : Fin (Fintype.card α) => J ≤ i.val), ‖f (e i)‖^3) ≤
      C^(3/2 : ℝ) * ∑' n : ℕ, ((n : ℝ)+J+1)^(-21/16 : ℝ) := by
  let T := univ.filter fun i : Fin (Fintype.card α) => J ≤ i.val
  let g (i : Fin (Fintype.card α)) := i.val - J
  have hg : Set.InjOn g (T : Set (Fin (Fintype.card α))) := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    unfold g at h
    omega
  calc
    _ ≤ ∑ i ∈ T, C^(3/2 : ℝ) * (((g i : ℕ) : ℝ)+J+1)^(-21/16 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : ((g i : ℕ) : ℝ) + J = i.val := by
        rw [← Nat.cast_add, show g i + J = i.val from Nat.sub_add_cancel (mem_filter.mp hi).2]
      rw [hi']
      have h := spec_series_pow (norm_nonneg _) hC (by positivity)
        (by norm_num : (0 : ℝ) ≤ 3/2) (he i)
      rwa [show (2 : ℝ)*(3/2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (-7/8 : ℝ)*(3/2) = -21/16 by norm_num] at h
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := (spec_series_tail_summable J).sum_le_tsum (T.image g) (fun _ _ => by positivity)
      rw [sum_image hg] at h
      exact h

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specMass : ℝ := specLoss 1 * specConstant

theorem specMass_nonneg : 0 ≤ specMass :=
  mul_nonneg (specLoss_nonneg _) (zero_le_one.trans specConstant_ge)

noncomputable def specPrice : ℝ := 320000 * (60 * 100 * Real.exp 2)
noncomputable def specBudget : ℝ := specMass * specPrice * (specConstant+1)

theorem specBudget_nonneg : 0 ≤ specBudget :=
  mul_nonneg (mul_nonneg specMass_nonneg (by unfold specPrice; positivity))
    (add_nonneg (zero_le_one.trans specConstant_ge) zero_le_one)

theorem specLoss_bound {L : ℕ} (hL : 0 < L) :
    specLoss L ≤ specPrice * (L:ℝ)^(1/8:ℝ) := by
  unfold specLoss specPrice
  calc
    _ ≤ 320000 * (60 * (100 * (L:ℝ)^(1/8:ℝ)) * Real.exp 2) := by
      gcongr
      exact specZ_log_le hL
    _ = _ := by ring

theorem spec_mean_bound (f : ZMod M → ℝ)
    (h : ∀ B : Finset (ZMod M), ∃ u, specCovered B f u) :
    (∑ n, f n) / (M:ℝ) ≤ specMass := by
  obtain ⟨u,hu,hf,h₀,_⟩ := h {0}
  rw [norm_specHat_zero u hu] at h₀
  have hx := sum_le_sum (s := univ) (fun x _ => hf x)
  rw [← mul_sum,card_singleton] at hx
  refine (div_le_div_of_nonneg_right hx (Nat.cast_nonneg M)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₀ (specLoss_nonneg _)

theorem spec_partial_bound (f : ZMod M → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ B : Finset (ZMod M), ∃ u, specCovered B f u) (B : Finset (ZMod M)) :
    (∑ x ∈ B, ‖specHat f x‖^2) ≤ specBudget * (B.card:ℝ)^(1/8:ℝ) := by
  by_cases hB : B = ∅
  · rw [hB,sum_empty]
    exact mul_nonneg specBudget_nonneg (by positivity)
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
  obtain ⟨u,hu,hv,h₀,h₁⟩ := h B
  have he := spec_energy u hu B specConstant (1 / (B.card:ℝ)) (by positivity) h₀ h₁ f
    (specLoss B.card) (specLoss_nonneg _) (fun x => ⟨hf x,hv x⟩)
  rw [mul_one_div_cancel (by positivity : (B.card:ℝ) ≠ 0)] at he
  refine he.trans ?_
  have hh := mul_le_mul (spec_mean_bound f h) (specLoss_bound hp)
    (specLoss_nonneg _) specMass_nonneg
  refine (mul_le_mul_of_nonneg_right hh
    (add_nonneg (zero_le_one.trans specConstant_ge) zero_le_one)).trans_eq ?_
  unfold specBudget
  ring

/-- The rank bound and the ordering hold simultaneously. No ordering
of ties has to be fixed in advance. -/
theorem spec_order : ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (b : ℤ) (f : ZMod M → ℝ),
    specSupported b f →
    ∃ e : Fin (Fintype.card (ZMod M)) ≃ ZMod M,
      Antitone (fun i => ‖specHat f (e i)‖^2) ∧
      ∀ i, ‖specHat f (e i)‖^2 ≤ specBudget * ((i.val:ℝ)+1)^(-7/8:ℝ) := by
  filter_upwards [spec_construct] with M h
  intro _ b f hf
  exact spec_rank (fun x => ‖specHat f x‖^2)
    (spec_partial_bound f (fun x => (hf x).1) (h b f hf))

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

noncomputable def specRestriction : ℝ := specBudget ^ (5/4 : ℝ) *
  ∑' n : ℕ, ((n : ℝ)+1)^(-35/32 : ℝ)

noncomputable def specTail (J : ℕ) : ℝ := specBudget ^ (3/2 : ℝ) *
  ∑' n : ℕ, ((n : ℝ)+J+1)^(-21/16 : ℝ)

theorem specTail_top : Tendsto specTail atTop (𝓝 0) :=
  spec_series_tail_tendsto specBudget

theorem specTail_nonneg (J : ℕ) : 0 ≤ specTail J :=
  mul_nonneg (Real.rpow_nonneg specBudget_nonneg _)
    (tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _)

def specRanked {α : Type*} [Fintype α] (f : α → ℂ)
    (e : Fin (Fintype.card α) ≃ α) : Prop :=
  Antitone (fun i => ‖f (e i)‖^2) ∧
    ∀ J : ℕ, (∑ x ∈ univ.filter (fun x => J ≤ (e.symm x).val), ‖f x‖^3) ≤ specTail J

theorem specRanked_total {α : Type*} [Fintype α] {f : α → ℂ}
    {e : Fin (Fintype.card α) ≃ α} (h : specRanked f e) :
    ∑ x, ‖f x‖^3 ≤ specTail 0 := by simpa using h.2 0

/-- Uniform restriction and a uniform cubic tail after decreasing rearrangement.
The translating integer may be arbitrarily large. -/
theorem spec_restriction : ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (b : ℤ) (f : ZMod M → ℝ),
    specSupported b f →
      (∑ x, ‖specHat f x‖^(5/2:ℝ)) ≤ specRestriction ∧
      ∃ e : Fin (Fintype.card (ZMod M)) ≃ ZMod M, specRanked (specHat f) e := by
  filter_upwards [spec_order] with M h
  intro _ b f hf
  obtain ⟨e,he,hb⟩ := h b f hf
  refine ⟨spec_series _ _ specBudget_nonneg ⟨e,hb⟩,e,he,fun J => ?_⟩
  rw [sum_filter,← e.sum_comp]
  simp only [Equiv.symm_apply_apply,← sum_filter]
  exact spec_series_tail _ _ specBudget_nonneg e hb J

end BilateralAnchor
