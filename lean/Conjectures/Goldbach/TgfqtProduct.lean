import Mathlib

open Polynomial Finset Filter
namespace Conjectures.Goldbach.TgfqtProduct_aux
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma coeff_inj (d : ℕ) :
    Set.InjOn (fun P : K[X] => fun i : Fin (d+1) => P.coeff i)
      {P | P.natDegree ≤ d} := by
  intro P hP Q hQ e
  change P.natDegree ≤ d at hP
  change Q.natDegree ≤ d at hQ
  ext i
  by_cases hi : i < d+1
  · exact congrFun e ⟨i, hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

lemma majorant (q : ℝ) (hq : 1 < q) (he : (Fintype.card K : ℝ) = q) :
    Summable (fun P : K[X] => 4 / (q ^ P.natDegree)^2) := by
  classical
  have hq0 : 0 < q := by linarith
  have g := (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
    (inv_lt_one_of_one_lt₀ hq)).mul_left (4*q)
  refine summable_of_sum_le (c := ∑' d : ℕ, 4*q*(q⁻¹)^d) (fun P => by positivity) ?_
  intro s
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image natDegree)
    (g := natDegree) (fun P hP => mem_image_of_mem _ hP)]
  refine le_trans (sum_le_sum ?_) (g.sum_le_tsum _ (fun d _ => by positivity))
  intro d _
  let t := s.filter (fun P => P.natDegree = d)
  have hc : t.card ≤ Fintype.card K ^ (d+1) := by
    have hh := card_le_card_of_injOn (s := t) (t := univ)
      (fun P : K[X] => fun i : Fin (d+1) => P.coeff i)
      (fun P _ => mem_univ _) ((coeff_inj d).mono
        (fun P hP => (mem_filter.mp hP).2.le))
    simpa [Fintype.card_fun] using hh
  have hc' : (t.card : ℝ) ≤ q ^ (d+1) := by rw [← he]; exact_mod_cast hc
  refine le_trans (sum_le_card_nsmul t _ (4 / (q ^ d)^2) ?_) ?_
  · intro P hP
    rw [(mem_filter.mp hP).2]
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 4 / (q ^ d)^2)).trans_eq ?_
  rw [pow_succ, inv_pow]
  field_simp

end Conjectures.Goldbach.TgfqtProduct_aux

open Conjectures.Goldbach.TgfqtProduct_aux
set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.TgfqtProduct : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    Odd (Fintype.card K) → ∃ b : ℝ, 0 < b ∧ ∀ h : Polynomial K, h ≠ 0 → HasProd (factor h) (S h) ∧ b ≤ S h) := by
  classical
  intro K _ _ q factor S ho
  have hq : 3 ≤ q := by
    have hh : 1 < Fintype.card K := Fintype.one_lt_card
    have hn : 3 ≤ Fintype.card K := by obtain ⟨m, hm⟩ := ho; omega
    unfold q
    exact_mod_cast hn
  have hq1 : 1 < q := by linarith
  have hr (P : K[X]) (hp : Irreducible P) : 3 ≤ q ^ P.natDegree :=
    hq.trans (le_self_pow₀ hq1.le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)).ne')
  let u := fun P : K[X] => if P.Monic ∧ Irreducible P then
    -(1 / (q ^ P.natDegree - 1)^2) else (0 : ℝ)
  have hu : Summable u := by
    refine (majorant (K := K) q hq1 rfl).of_norm_bounded ?_
    intro P
    dsimp [u]
    split_ifs with hp
    · have hh := hr P hp.2
      generalize q ^ P.natDegree = r at *
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have ht : 0 < r - 1 := by linarith
      field_simp
      nlinarith
    · rw [abs_zero]; positivity
  have hp (P : K[X]) : 0 < 1 + u P := by
    dsimp [u]
    split_ifs with hp
    · have hh := hr P hp.2
      have ht : 1 < (q ^ P.natDegree - 1)^2 := by nlinarith
      rw [← sub_eq_add_neg, sub_pos]
      exact (div_lt_iff₀ (by linarith : 0 < (q ^ P.natDegree - 1)^2)).mpr (by linarith)
    · norm_num
  have hl := Real.summable_log_one_add_of_summable hu
  refine ⟨Real.exp (∑' P, Real.log (1 + u P)), Real.exp_pos _, ?_⟩
  intro h hne
  have hle (P : K[X]) : 1 + u P ≤ factor h P := by
    dsimp [u, factor]
    split_ifs with hP hd
    · have hh := hr P hP.2
      have ht : 0 < q ^ P.natDegree - 1 := by linarith
      apply le_trans (b := (1 : ℝ))
      · exact add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))
      exact (le_div_iff₀ ht).mpr (by linarith)
    · exact le_of_eq (sub_eq_add_neg _ _).symm
    · simp
  have hfin : {P : K[X] | P.natDegree ≤ h.natDegree}.Finite :=
    Set.Finite.of_finite_image (Set.toFinite _) (coeff_inj _)
  have hh : Summable (fun P => Real.log (factor h P)) := by
    apply hl.congr_cofinite
    filter_upwards [hfin.eventually_cofinite_notMem] with P hP
    have hn : ¬ P ∣ h := fun hd => hP (natDegree_le_of_dvd hd hne)
    dsimp [u, factor]
    simp only [if_neg hn, sub_eq_add_neg]
    split_ifs <;> simp
  have hm := Real.hasProd_of_hasSum_log (f := factor h) (fun P => (hp P).trans_le (hle P)) hh.hasSum
  change HasProd (factor h) (∏' P, factor h P) ∧ _ ≤ ∏' P, factor h P
  rw [hm.tprod_eq]
  exact ⟨hm, Real.exp_le_exp.mpr (hl.tsum_le_tsum (fun P => Real.log_le_log (hp P) (hle P)) hh)⟩
