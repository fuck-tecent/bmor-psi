import Conjectures.Cuts.Task31e1f893f221331ee19710f3

/-!
The finite Fourier arguments for an individual interval below adapt the proof of
PSScratch.FiniteFourierCutoff.indicator_Ioc_fourier_sum in the official community
module Task31e1f893f221331ee19710f3, distributed under Apache 2.0, copyright
2026 Jason Hickey and Steve Hubbard. The common coefficient envelope also
handles independently varying cutoffs across the rows of the trilinear sum.
-/

namespace RivatSargos2001

open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
open PSScratch.FiniteFourierCutoff

noncomputable section

private def c (Q A B q : ℕ) : ℂ :=
  (1 / (Q : ℂ)) * ∑ t ∈ Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ)))

private def harmonicWeight (Q q : ℕ) : ℝ := if q = 0 then 1 else
  1 / (2 * ((min q (Q - q) : ℕ) : ℝ))

private theorem expansion {Q A B : ℕ} (hQ : 1 ≤ Q) (hBQ : B < Q) {s : Finset ℕ}
    (hs : ∀ k ∈ s, k < Q) (F : ℕ → ℂ) :
    ∑ k ∈ s.filter (fun k => A < k ∧ k ≤ B), F k =
      ∑ q ∈ range Q, c Q A B q * ∑ k ∈ s, eK (((q : ℝ) / Q) * k) * F k := by
  have hswap : ∑ q ∈ Finset.range Q, c Q A B q * ∑ k ∈ s, eK (((q : ℝ) / (Q : ℝ)) * (k : ℝ)) * F k =
      ∑ k ∈ s, (∑ q ∈ Finset.range Q, c Q A B q * eK (((q : ℝ) / (Q : ℝ)) * (k : ℝ))) * F k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hswap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkQ : k < Q := hs k hk
  have hcoeff : ∑ q ∈ Finset.range Q, c Q A B q * eK (((q : ℝ) / (Q : ℝ)) * (k : ℝ)) =
      if (A < k ∧ k ≤ B) then 1 else 0 := by
    dsimp [c]
    have h1 : ∑ q ∈ Finset.range Q, (1 / (Q : ℂ)) * (∑ t ∈ Finset.Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ)))) *
          eK (((q : ℝ) / (Q : ℝ)) * (k : ℝ)) =
        (1 / (Q : ℂ)) * ∑ t ∈ Finset.Ioc A B, ∑ q ∈ Finset.range Q,
          eK ((q : ℝ) * ((k : ℝ) - (t : ℝ)) / (Q : ℝ)) := by
      rw [Finset.mul_sum]
      have hstep : ∀ q ∈ Finset.range Q,
          (1 / (Q : ℂ)) * (∑ t ∈ Finset.Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ)))) *
            eK (((q : ℝ) / (Q : ℝ)) * (k : ℝ)) =
          ∑ t ∈ Finset.Ioc A B, (1 / (Q : ℂ)) * eK ((q : ℝ) * ((k : ℝ) - (t : ℝ)) / (Q : ℝ)) := by
        intro q _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← eK_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    rw [h1]
    have h2 : ∑ t ∈ Finset.Ioc A B, ∑ q ∈ Finset.range Q, eK ((q : ℝ) * ((k : ℝ) - (t : ℝ)) / (Q : ℝ)) =
        ∑ t ∈ Finset.Ioc A B, if k = t then (Q : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htQ : t < Q := lt_of_le_of_lt (Finset.mem_Ioc.mp ht).2 hBQ
      exact discrete_orthogonality hkQ htQ
    rw [h2, Finset.sum_ite_eq]
    have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    by_cases hmem : k ∈ Finset.Ioc A B
    · rw [ite_eq_left hmem, ite_eq_left (Finset.mem_Ioc.mp hmem), one_div_mul_cancel hQne]
    · rw [ite_eq_right hmem, ite_eq_right (by simpa [Finset.mem_Ioc] using hmem), mul_zero]
  rw [hcoeff]
  split_ifs <;> simp

private theorem coeff_bound {Q A B : ℕ} (hQ : 1 ≤ Q) (hBQ : B < Q)
    (q : ℕ) (hq : q < Q) : ‖c Q A B q‖ ≤ harmonicWeight Q q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hc0 : ‖c Q A B 0‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ t ∈ Finset.Ioc A B, eK (-((0 : ℝ) * (t : ℝ) / (Q : ℝ)))‖ ≤ (Q : ℝ) := by
      calc
        _ ≤ ∑ _t ∈ Finset.Ioc A B, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by rw [eK_norm])
        _ = ((Finset.Ioc A B).card : ℝ) := by simp
        _ ≤ (Q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show B - A ≤ Q by omega)
    calc (1 / (Q : ℝ)) * _ ≤ (1 / (Q : ℝ)) * (Q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hQpos.ne'
  have hcq : ∀ q ∈ Finset.Ico 1 Q, ‖c Q A B q‖ ≤ 1 / (2 * ((min q (Q - q) : ℕ) : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Ico.mp hq
    have hmin_pos : (0 : ℝ) < ((min q (Q - q) : ℕ) : ℝ) := by
      exact_mod_cast (lt_min (by omega : 0 < q) (by omega : 0 < Q - q))
    have hθ0 : (0 : ℝ) ≤ (q : ℝ) / (Q : ℝ) := by positivity
    have hθ1 : (q : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hqQ.le)
    have hsin_lo : 2 * (((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ)) ≤ Real.sin (Real.pi * ((q : ℝ) / (Q : ℝ))) := by
      have hmin_eq : min ((q : ℝ) / (Q : ℝ)) (1 - (q : ℝ) / (Q : ℝ)) = ((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ) := by
        have hsub : 1 - (q : ℝ) / (Q : ℝ) = ((Q - q : ℕ) : ℝ) / (Q : ℝ) := by
          rw [Nat.cast_sub hqQ.le]; field_simp [hQpos.ne']
        rw [hsub]
        by_cases hle : q ≤ Q - q
        · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hQpos.le)]
        · rw [min_eq_right (le_of_not_ge hle), min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_ge hle) hQpos.le)]
      rw [← hmin_eq]
      exact sin_pi_mul_ge_two_min hθ0 hθ1
    have hden_lo : 4 * (((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ)) ≤ ‖(1 : ℂ) - eK (-((q : ℝ) / (Q : ℝ)))‖ := by
      rw [norm_one_sub_eK_neg]
      have hsin_pos : 0 ≤ Real.sin (Real.pi * ((q : ℝ) / (Q : ℝ))) := by
        linarith [show 0 < ((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ) by positivity]
      rw [abs_of_nonneg hsin_pos]; linarith
    have hden_ne : (1 : ℂ) - eK (-((q : ℝ) / (Q : ℝ))) ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hden_lo
      have : 0 < 4 * (((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ)) := by positivity
      linarith

    have hgeom : ‖∑ t ∈ Finset.Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ)))‖ ≤
        2 / ‖(1 : ℂ) - eK (-((q : ℝ) / (Q : ℝ)))‖ := by
      by_cases hAB : B ≤ A
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
      · push Not at hAB
        let r : ℂ := eK (-((q : ℝ) / (Q : ℝ)))
        have hr_ne : r ≠ 1 := fun h => hden_ne (by rw [show eK (-((q : ℝ) / (Q : ℝ))) = r from rfl, h, sub_self])
        have hsum_eq : ∑ t ∈ Finset.Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ))) =
            eK (-((q : ℝ) * ((A + 1 : ℕ) : ℝ) / (Q : ℝ))) * ∑ j ∈ Finset.range (B - A), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun t _ => t - (A + 1)) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_Ioc, Finset.mem_range] at ht ⊢; omega
          · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Ioc] at ht1 ht2; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨A + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro t ht
            have ht1 : A + 1 ≤ t := (Finset.mem_Ioc.mp ht).1
            have hrj : r ^ (t - (A + 1)) = eK (-((q : ℝ) * ((t - (A + 1) : ℕ) : ℝ) / (Q : ℝ))) := by
              dsimp [r, eK]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            rw [hrj, ← eK_add]
            congr 1
            have hcast : ((A + 1 : ℕ) : ℝ) + ((t - (A + 1) : ℕ) : ℝ) = (t : ℝ) := by
              exact_mod_cast (Nat.add_sub_of_le ht1)
            have : -((q : ℝ) * ((A + 1 : ℕ) : ℝ) / (Q : ℝ)) + -((q : ℝ) * ((t - (A + 1) : ℕ) : ℝ) / (Q : ℝ)) =
                -((q : ℝ) * (((A + 1 : ℕ) : ℝ) + ((t - (A + 1) : ℕ) : ℝ)) / (Q : ℝ)) := by ring
            rw [this, hcast]
        rw [hsum_eq, norm_mul, eK_norm, one_mul, geom_sum_eq hr_ne]
        have hflip : (r ^ (B - A) - 1) / (r - 1) = (1 - r ^ (B - A)) / (1 - r) := by
          field_simp [sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hr_ne.symm]; ring
        rw [hflip, norm_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(1 : ℂ) - r ^ (B - A)‖ ≤ ‖(1 : ℂ)‖ + ‖r ^ (B - A)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_one, norm_pow, show ‖r‖ = 1 from eK_norm _, one_pow]
          _ = 2 := by norm_num
    dsimp [c]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      1 / (Q : ℝ) * ‖∑ t ∈ Finset.Ioc A B, eK (-((q : ℝ) * (t : ℝ) / (Q : ℝ)))‖
        ≤ 1 / (Q : ℝ) * (2 / ‖(1 : ℂ) - eK (-((q : ℝ) / (Q : ℝ)))‖) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 1 / (Q : ℝ) * (2 / (4 * (((min q (Q - q) : ℕ) : ℝ) / (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lo) (by positivity)
      _ = 1 / (2 * ((min q (Q - q) : ℕ) : ℝ)) := by field_simp [hQpos.ne', hmin_pos.ne']; ring
  by_cases hz : q = 0
  · subst q; simpa [harmonicWeight] using hc0
  · simpa only [harmonicWeight, hz, ↓reduceIte] using hcq q (mem_Ico.mpr ⟨by omega, hq⟩)

private theorem weight_nonneg (Q q : ℕ) : 0 ≤ harmonicWeight Q q := by
  unfold harmonicWeight; split <;> positivity

private theorem weight_sum {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ range Q, harmonicWeight Q q ≤ 2 + Real.log (Q : ℝ) := by
  have hsplit : range Q = insert 0 (Ico 1 Q) := by
    ext q; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)]
  have hcq (q : ℕ) (hq : q ∈ Ico 1 Q) :
      harmonicWeight Q q ≤ 1 / (2 * ((min q (Q-q) : ℕ) : ℝ)) := by
    have hz : q ≠ 0 := by have := (mem_Ico.mp hq).1; omega
    simp only [harmonicWeight, hz, ↓reduceIte, le_refl]
  have hsum_q : ∑ q ∈ Finset.Ico 1 Q, harmonicWeight Q q ≤ 1 + Real.log (Q : ℝ) := by
    have h1 : ∑ q ∈ Finset.Ico 1 Q, harmonicWeight Q q ≤
        ∑ q ∈ Finset.Ico 1 Q, ((1 : ℝ) / (2 * (q : ℝ)) + (1 : ℝ) / (2 * ((Q - q : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun q hq => (hcq q hq).trans ?_
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Ico.mp hq
      by_cases hle : q ≤ Q - q
      · rw [min_eq_left hle]
        linarith [show (0 : ℝ) ≤ 1 / (2 * ((Q - q : ℕ) : ℝ)) by positivity]
      · rw [min_eq_right (le_of_not_ge hle)]
        linarith [show (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) by positivity]
    have h2 : ∑ q ∈ Finset.Ico 1 Q, ((1 : ℝ) / (2 * (q : ℝ)) + (1 : ℝ) / (2 * ((Q - q : ℕ) : ℝ))) =
        ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hrev : ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (2 * ((Q - q : ℕ) : ℝ)) =
          ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (2 * (q : ℝ)) := by
        refine Finset.sum_bij (fun q _ => Q - q) ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Ico] at hq ⊢; omega
        · intro q1 hq1 q2 hq2 heq; simp only [Finset.mem_Ico] at hq1 hq2; omega
        · intro r hr; simp only [Finset.mem_Ico] at hr
          exact ⟨Q - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro q _; rfl
      rw [hrev, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => by ring
    have h3 : ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ) ≤ ∑ j ∈ Finset.Icc 1 Q, (1 : ℝ) / (j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega) (fun _ _ _ => by positivity)
    exact h1.trans (by rw [h2]; exact h3.trans (harmonic_sum_le_one_add_log hQ))
  have hw : harmonicWeight Q 0 = 1 := by simp [harmonicWeight]
  rw [hw]
  linarith only [hsum_q]

/-- A different interval may be used in every row. All the rows on the right
    are tested at the same additive frequency. -/
theorem row_interval_completion {ι : Type*} (I : Finset ι) (s : Finset ℕ)
    {Q : ℕ} (hQ : 1 ≤ Q) (hs : ∀ k ∈ s, k < Q) (A B : ι → ℕ)
    (hB : ∀ i ∈ I, B i < Q) (F : ι → ℕ → ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hb : ∀ θ : ℝ, ∑ i ∈ I, ‖∑ k ∈ s, eK (θ * k) * F i k‖ ≤ T) :
    ∑ i ∈ I, ‖∑ k ∈ s.filter (fun k => A i < k ∧ k ≤ B i), F i k‖ ≤
      (2 + Real.log (Q : ℝ)) * T := by
  let Z (q : ℕ) (i : ι) := ∑ k ∈ s, eK (((q : ℝ) / Q) * k) * F i k
  calc
    _ ≤ ∑ i ∈ I, ∑ q ∈ range Q, harmonicWeight Q q * ‖Z q i‖ := by
      apply sum_le_sum
      intro i hi
      rw [expansion hQ (hB i hi) hs]
      apply (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (coeff_bound hQ (hB i hi) q (mem_range.mp hq)) (norm_nonneg _)
    _ = ∑ q ∈ range Q, harmonicWeight Q q * ∑ i ∈ I, ‖Z q i‖ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => (mul_sum ..).symm)
    _ ≤ ∑ q ∈ range Q, harmonicWeight Q q * T := by
      exact sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hb ((q : ℝ)/Q)) (weight_nonneg Q q))
    _ = (∑ q ∈ range Q, harmonicWeight Q q) * T := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_sum hQ) hT

end
end RivatSargos2001
