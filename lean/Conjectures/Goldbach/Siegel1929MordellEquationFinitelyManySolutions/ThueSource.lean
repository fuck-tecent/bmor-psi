import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @meishijin10086, verified commit 701715986.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Thue1909BinaryFormFinitelyManySolutions.lean
-- Original SHA256: 0bbf3014773b6926c345dde3212aaaff6eb0041655751a51c080ac500f51b1a5.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909

open scoped BigOperators

private lemma irreducible_isPrimitive_of_natDegree_pos {f : Polynomial ℤ}
    (hf : Irreducible f) (hdeg : 1 ≤ f.natDegree) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  obtain ⟨q, hfq⟩ := hc
  rcases hf.isUnit_or_isUnit hfq with hcu | hqu
  · exact Polynomial.isUnit_C.mp hcu
  · exfalso
    have hdeg_q := Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hfq
      exact hf.ne_zero hfq
    have hcq : (Polynomial.C c * q).natDegree = q.natDegree := by
      rw [Polynomial.natDegree_C_mul]
      intro hc0
      rw [hc0, map_zero, zero_mul] at hfq
      exact hf.ne_zero hfq
    rw [hfq, hcq, hdeg_q] at hdeg
    omega

private lemma irreducible_map_rat_of_irreducible_int {f : Polynomial ℤ}
    (hf : Irreducible f) (hdeg : 1 ≤ f.natDegree) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hprim := irreducible_isPrimitive_of_natDegree_pos hf hdeg
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hf

private lemma eval_homogenized_eq {f : Polynomial ℤ} {x y : ℤ} (hy : y ≠ 0) :
    ((∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i * x ^ i * y ^ (f.natDegree - i) : ℤ) : ℂ) =
      (y : ℂ) ^ f.natDegree *
        (f.map (Int.castRingHom ℂ)).eval ((x : ℂ) / (y : ℂ)) := by
  have hyc : (y : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hdeg_le : (f.map (Int.castRingHom ℂ)).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, eq_intCast]
  rw [div_pow]
  have hpow : (y : ℂ) ^ f.natDegree * ((x : ℂ) ^ i / (y : ℂ) ^ i) =
      (x : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i) := by
    have h1 : (y : ℂ) ^ f.natDegree = (y : ℂ) ^ (f.natDegree - i) * (y : ℂ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [h1, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hyc)]
    ring
  calc (f.coeff i : ℂ) * (x : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i)
      = (f.coeff i : ℂ) * ((x : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i)) := by ring
    _ = (f.coeff i : ℂ) * ((y : ℂ) ^ f.natDegree * ((x : ℂ) ^ i / (y : ℂ) ^ i)) := by rw [hpow]
    _ = (y : ℂ) ^ f.natDegree * ((f.coeff i : ℂ) * ((x : ℂ) ^ i / (y : ℂ) ^ i)) := by ring

private lemma exists_min_dist_roots {R : Finset ℂ} (hcard : 2 ≤ R.card) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ R, ∀ β ∈ R, α ≠ β → δ ≤ ‖α - β‖ := by
  let pairs := (R ×ˢ R).filter (fun p => p.1 ≠ p.2)
  have hp_ne : pairs.Nonempty := by
    have h1 : 1 < R.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  obtain ⟨p0, hp0, hp0_min⟩ := Finset.exists_min_image pairs (fun p => ‖p.1 - p.2‖) hp_ne
  have hp0_f := Finset.mem_filter.mp hp0
  refine ⟨‖p0.1 - p0.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr hp0_f.2), ?_⟩
  intro α hα β hβ hne
  exact hp0_min (α, β) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hβ⟩, hne⟩)

private lemma real_root_irrational_and_algebraic {f : Polynomial ℤ}
    (hf : Irreducible f) (hdeg : 3 ≤ f.natDegree) {α : ℝ}
    (hroot : Polynomial.aeval (α : ℂ) f = 0) :
    Irrational α ∧ IsAlgebraic ℚ α := by
  have hfQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_irreducible_int hf (by omega)
  have hf_ne : f ≠ 0 := hf.ne_zero
  have haeval_real : Polynomial.aeval α f = 0 := by
    have h1 : (Polynomial.aeval α f : ℂ) = Polynomial.aeval (α : ℂ) f := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rw [hroot] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have haeval_Q : Polynomial.aeval α (f.map (Int.castRingHom ℚ)) = 0 := by
    have heq : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
    rw [heq, Polynomial.aeval_map_algebraMap]
    exact haeval_real
  refine ⟨?_, ⟨f.map (Int.castRingHom ℚ), hfQ.ne_zero, haeval_Q⟩⟩
  intro ⟨r, hr⟩
  have hrootQ : (f.map (Int.castRingHom ℚ)).IsRoot r := by
    rw [Polynomial.IsRoot]
    have h1 : (((f.map (Int.castRingHom ℚ)).eval r : ℚ) : ℝ) =
        Polynomial.aeval (r : ℝ) (f.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    rw [hr, haeval_Q] at h1
    exact Rat.cast_eq_zero.mp h1
  have hdvd : Polynomial.X - Polynomial.C r ∣ f.map (Int.castRingHom ℚ) :=
    Polynomial.dvd_iff_isRoot.mpr hrootQ
  have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C r) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at h0
  obtain ⟨q, hq⟩ := hdvd
  rcases hfQ.isUnit_or_isUnit hq with hu | hu
  · exact hnotunit hu
  · have hdeg_q := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg_fQ : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree := by
      apply Polynomial.natDegree_map_eq_of_injective
      exact Int.cast_injective
    have hdeg_mul : (f.map (Int.castRingHom ℚ)).natDegree =
        (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r)]
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hfQ.ne_zero hq
    rw [hdeg_fQ, Polynomial.natDegree_X_sub_C, hdeg_q] at hdeg_mul
    omega

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909

theorem Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.ThueSource : (letI := Classical.propDecidable;
∀ f : Polynomial ℤ, Irreducible f → f.natDegree ≥ 3 → ∀ m : ℤ, m ≠ 0 →
  Set.Finite {xy : ℤ × ℤ |
    ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * xy.1 ^ i * xy.2 ^ (f.natDegree - i) = m}) := by
  classical
  intro f hf hdeg m hm
  let d := f.natDegree
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hf_lead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ : Irreducible fQ :=
    Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909.irreducible_map_rat_of_irreducible_int hf (by omega)
  have hfQ_sep : fQ.Separable := hfQ.separable
  let fC : Polynomial ℂ := f.map (Int.castRingHom ℂ)
  have hfC_eq : fC = fQ.map (algebraMap ℚ ℂ) := by
    dsimp [fC, fQ]
    rw [Polynomial.map_map]
    congr 1
  have hfC_sep : fC.Separable := by
    rw [hfC_eq]
    exact hfQ_sep.map
  have hfC_nodup : fC.roots.Nodup := Polynomial.nodup_roots hfC_sep
  have hfC_deg : fC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) f
  have hfC_ne : fC ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hfC_deg, Polynomial.natDegree_zero] at this
    omega
  have hfC_splits : Polynomial.Splits fC := IsAlgClosed.splits fC
  have hfC_card : fC.roots.card = d := by
    rw [← hfC_deg]
    exact hfC_splits.natDegree_eq_card_roots.symm
  let R : Finset ℂ := fC.roots.toFinset
  have hR_card : R.card = d := by
    rw [Multiset.toFinset_card_of_nodup hfC_nodup, hfC_card]
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨δ, hδ_pos, hδ⟩ := Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909.exists_min_dist_roots (by omega : 2 ≤ R.card)
  have hfC_lead : (fC.leadingCoeff : ℂ) = (f.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff, hfC_deg, Polynomial.coeff_map, eq_intCast]
    rfl
  let K : ℝ := (|(m : ℝ)|) / (|(f.leadingCoeff : ℝ)| * (δ / 2) ^ (d - 1))
  have hK_pos : 0 < K := by
    apply div_pos
    · exact abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    · apply mul_pos
      · exact abs_pos.mpr (Int.cast_ne_zero.mpr hf_lead)
      · exact pow_pos (by linarith) _
  have hroot_bound : ∀ α : ℂ, ∃ B : ℝ, 0 < B ∧
      (α ∈ R → ∀ x y : ℤ, y ≠ 0 → ‖(x : ℂ) / (y : ℂ) - α‖ ≤ K / (y.natAbs : ℝ) ^ d →
        (y.natAbs : ℝ) ≤ B) := by
    intro α
    by_cases hα : α ∈ R
    swap
    · exact ⟨1, zero_lt_one, fun h => absurd h hα⟩
    by_cases him : α.im = 0
    · have hα_eq : α = ((α.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      have hroot_f : Polynomial.aeval ((α.re : ℝ) : ℂ) f = 0 := by
        rw [← hα_eq]
        have hmem : α ∈ fC.roots := Multiset.mem_toFinset.mp hα
        rw [Polynomial.mem_roots hfC_ne] at hmem
        simpa [fC, Polynomial.aeval_def, Polynomial.eval_map] using hmem
      obtain ⟨hirr, halg⟩ :=
        Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909.real_root_irrational_and_algebraic hf hdeg hroot_f
      obtain ⟨C, hC_pos, hC⟩ :=
        Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource
          α.re hirr halg (1 / 2) (by norm_num)
      refine ⟨(K / C) ^ 2, pow_pos (div_pos hK_pos hC_pos) 2, fun _ x y hy hdist => ?_⟩
      let q : ℕ := y.natAbs
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
      have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      let p : ℤ := if 0 ≤ y then x else -x
      have hpq_eq : (p : ℝ) / (q : ℝ) = (x : ℝ) / (y : ℝ) := by
        dsimp [p, q]
        split_ifs with h
        · have hy_eq : (y.natAbs : ℝ) = (y : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
          rw [hy_eq]
        · have h' : y ≤ 0 := (not_le.mp h).le
          have hy_eq : (y.natAbs : ℝ) = -(y : ℝ) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h', Int.cast_neg]
          rw [hy_eq]
          push_cast
          ring
      have hroth := hC p q hq_pos
      have h25 : (2 : ℝ) + 1 / 2 = (5 / 2 : ℝ) := by norm_num
      rw [h25, hpq_eq] at hroth
      have hnorm_eq : ‖(x : ℂ) / (y : ℂ) - α‖ = |α.re - (x : ℝ) / (y : ℝ)| := by
        conv_lhs => rw [hα_eq]
        have hsub : (x : ℂ) / (y : ℂ) - ((α.re : ℝ) : ℂ) =
            ((((x : ℝ) / (y : ℝ) - α.re : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm_eq] at hdist
      have hle : C / (q : ℝ) ^ (5 / 2 : ℝ) ≤ K / (q : ℝ) ^ d := hroth.trans hdist
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have hpow_le : (q : ℝ) ^ (3 : ℝ) ≤ (q : ℝ) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by exact_mod_cast hdeg)
      have hpow_eq : (q : ℝ) ^ (d : ℝ) = (q : ℝ) ^ d := Real.rpow_natCast (q : ℝ) d
      have h3 : (q : ℝ) ^ (3 : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add hq_r_pos]
        norm_num
      have hmul : C * (q : ℝ) ^ (1 / 2 : ℝ) ≤ K := by
        have h1 : C * ((q : ℝ) ^ d / (q : ℝ) ^ (5 / 2 : ℝ)) ≤ K := by
          rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hq_r_pos (5 / 2))]
          have hpos_rpow : (0 : ℝ) ≤ (q : ℝ) ^ (5 / 2 : ℝ) :=
            (Real.rpow_pos_of_pos hq_r_pos (5 / 2)).le
          have this := mul_le_mul_of_nonneg_right hle hpos_rpow
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hq_r_pos (5 / 2)).ne',
              div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq_r_pos d)] at this
          linarith
        have h2 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ d / (q : ℝ) ^ (5 / 2 : ℝ) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hq_r_pos (5 / 2)), ← h3, ← hpow_eq]
          exact hpow_le
        calc C * (q : ℝ) ^ (1 / 2 : ℝ)
            ≤ C * ((q : ℝ) ^ d / (q : ℝ) ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hC_pos.le
          _ ≤ K := h1
      have hsqrt : (q : ℝ) ^ (1 / 2 : ℝ) ≤ K / C := (le_div_iff₀ hC_pos).mpr (by linarith)
      have hsq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (K / C) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hq_r_pos.le _) hsqrt 2
      have hq_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_r_pos.le]
        norm_num
      rwa [hq_sq] at hsq
    · refine ⟨K / |α.im| + 1, by positivity, fun _ x y hy hdist => ?_⟩
      have him_pos : 0 < |α.im| := abs_pos.mpr him
      have him_le : |α.im| ≤ ‖(x : ℂ) / (y : ℂ) - α‖ := by
        have him_sub : ((x : ℂ) / (y : ℂ) - α).im = -α.im := by
          have : ((x : ℂ) / (y : ℂ)).im = 0 := by
            have heq : (x : ℂ) / (y : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [heq, Complex.ofReal_im]
          simp [this]
        calc |α.im| = |-α.im| := (abs_neg _).symm
          _ = |((x : ℂ) / (y : ℂ) - α).im| := by rw [him_sub]
          _ ≤ ‖(x : ℂ) / (y : ℂ) - α‖ := Complex.abs_im_le_norm _
      have hy_pos : (0 : ℝ) < (y.natAbs : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
      have hle_d : (y.natAbs : ℝ) ^ d ≤ K / |α.im| := by
        have h1 : |α.im| ≤ K / (y.natAbs : ℝ) ^ d := him_le.trans hdist
        exact (le_div_iff₀ him_pos).mpr (by linarith [(le_div_iff₀ (pow_pos hy_pos d)).mp h1])
      have hge1 : (1 : ℝ) ≤ (y.natAbs : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
      have hy_le_d : (y.natAbs : ℝ) ≤ (y.natAbs : ℝ) ^ d :=
        le_self_pow₀ hge1 (by omega)
      linarith
  choose B hB_pos hB using hroot_bound
  let Bmax : ℕ := Nat.ceil (R.sup' hR_ne (fun α => B α))
  have hy_bound : ∀ x y : ℤ,
      ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i) = m →
      y.natAbs ≤ Bmax := by
    intro x y hxy
    by_cases hy : y = 0
    · simp [hy]
    · have heval := Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Thue1909.eval_homogenized_eq (f := f) (x := x) (y := y) hy
      rw [hxy] at heval
      have hsplit := hfC_splits.eq_prod_roots
      have hR_val : R.val = fC.roots := hfC_nodup.dedup
      have hprod_fin : (fC.roots.map (fun α => (x : ℂ) / (y : ℂ) - α)).prod =
          ∏ α ∈ R, ((x : ℂ) / (y : ℂ) - α) := by
        rw [Finset.prod_eq_multiset_prod, hR_val]
      have heval_prod : fC.eval ((x : ℂ) / (y : ℂ)) =
          (f.leadingCoeff : ℂ) * ∏ α ∈ R, ((x : ℂ) / (y : ℂ) - α) := by
        conv_lhs => rw [hsplit]
        rw [Polynomial.eval_mul, Polynomial.eval_C, hfC_lead, Polynomial.eval_multiset_prod,
            Multiset.map_map]
        simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hprod_fin]
      have hnorm_eq : |(m : ℝ)| =
          (y.natAbs : ℝ) ^ d * |(f.leadingCoeff : ℝ)| *
            ∏ α ∈ R, ‖(x : ℂ) / (y : ℂ) - α‖ := by
        have h1 := congrArg (fun z : ℂ => ‖z‖) heval
        rw [heval_prod] at h1
        simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_prod] at h1
        have hy_abs : (|(y : ℝ)|) = (y.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hy_abs] at h1
        linarith [h1]
      obtain ⟨α0, hα0, hα0_min⟩ :=
        Finset.exists_min_image R (fun α => ‖(x : ℂ) / (y : ℂ) - α‖) hR_ne
      have hother_ge : ∀ β ∈ R.erase α0, δ / 2 ≤ ‖(x : ℂ) / (y : ℂ) - β‖ := by
        intro β hβ
        have hβ_ne : β ≠ α0 := (Finset.mem_erase.mp hβ).1
        have hβ_R : β ∈ R := (Finset.mem_erase.mp hβ).2
        have h1 : δ ≤ ‖α0 - β‖ := hδ α0 hα0 β hβ_R hβ_ne.symm
        have h2 : ‖α0 - β‖ ≤ ‖(x : ℂ) / (y : ℂ) - α0‖ + ‖(x : ℂ) / (y : ℂ) - β‖ := by
          have : α0 - β = ((x : ℂ) / (y : ℂ) - β) - ((x : ℂ) / (y : ℂ) - α0) := by ring
          rw [this]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        linarith [hα0_min β hβ_R]
      have hprod_ge : ‖(x : ℂ) / (y : ℂ) - α0‖ * (δ / 2) ^ (d - 1) ≤
          ∏ α ∈ R, ‖(x : ℂ) / (y : ℂ) - α‖ := by
        rw [← Finset.mul_prod_erase R _ hα0]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hcard_erase : (R.erase α0).card = d - 1 := by
          rw [Finset.card_erase_of_mem hα0, hR_card]
        calc (δ / 2) ^ (d - 1)
            = ∏ _β ∈ R.erase α0, (δ / 2) := by rw [Finset.prod_const, hcard_erase]
          _ ≤ ∏ β ∈ R.erase α0, ‖(x : ℂ) / (y : ℂ) - β‖ := by
              have hprod_sub : ∀ S' : Finset ℂ,
                  (∀ β ∈ S', δ / 2 ≤ ‖(x : ℂ) / (y : ℂ) - β‖) →
                  ∏ _β ∈ S', (δ / 2) ≤ ∏ β ∈ S', ‖(x : ℂ) / (y : ℂ) - β‖ := by
                intro S'
                induction S' using Finset.induction with
                | empty => intro _; simp
                | insert a s ha ih =>
                  intro hS'
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  apply mul_le_mul
                  · exact hS' a (Finset.mem_insert_self a s)
                  · exact ih (fun b hb => hS' b (Finset.mem_insert_of_mem hb))
                  · exact Finset.prod_nonneg (fun _ _ => by linarith [hδ_pos])
                  · exact norm_nonneg _
              exact hprod_sub (R.erase α0) hother_ge
      have hy_pos : (0 : ℝ) < (y.natAbs : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
      have hdist : ‖(x : ℂ) / (y : ℂ) - α0‖ ≤ K / (y.natAbs : ℝ) ^ d := by
        have hmul_le : (y.natAbs : ℝ) ^ d * |(f.leadingCoeff : ℝ)| *
            (‖(x : ℂ) / (y : ℂ) - α0‖ * (δ / 2) ^ (d - 1)) ≤ |(m : ℝ)| := by
          rw [hnorm_eq]
          apply mul_le_mul_of_nonneg_left hprod_ge
          positivity
        rw [le_div_iff₀ (pow_pos hy_pos d)]
        dsimp [K]
        rw [le_div_iff₀ (by
          apply mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hf_lead))
          exact pow_pos (by linarith) _)]
        linarith
      have hy_le_B := hB α0 hα0 x y hy hdist
      have hB_le : B α0 ≤ R.sup' hR_ne (fun α => B α) := Finset.le_sup' (fun α => B α) hα0
      exact_mod_cast (hy_le_B.trans hB_le).trans (Nat.le_ceil _)
  let polyY : ℤ → Polynomial ℤ := fun y =>
    (∑ i ∈ Finset.range (d + 1),
      Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i) - Polynomial.C m
  have hpolyY_ne : ∀ y : ℤ, polyY y ≠ 0 := by
    intro y hy0
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff d) hy0
    dsimp [polyY] at hcoeff
    have hd0 : d ≠ 0 := by omega
    simp only [Polynomial.coeff_C, hd0, ↓reduceIte, sub_zero] at hcoeff
    have hcoeff_sum :
        (∑ i ∈ Finset.range (d + 1),
          Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i).coeff d =
        ∑ i ∈ Finset.range (d + 1),
          (Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i).coeff d :=
      map_sum (Polynomial.lcoeff ℤ d)
        (fun i => Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i)
        (Finset.range (d + 1))
    rw [hcoeff_sum] at hcoeff
    rw [Finset.sum_eq_single d] at hcoeff
    · simp at hcoeff
      exact hf_lead hcoeff
    · intro i hi hne
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hne.symm]
    · intro hd_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_mem
  let solSet : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).biUnion fun y =>
      (polyY y).roots.toFinset.map
        ⟨fun x => (x, y), fun x₁ x₂ h => (Prod.mk.inj h).1⟩
  refine Set.Finite.subset solSet.finite_toSet ?_
  intro ⟨x, y⟩ hxy
  dsimp at hxy
  have hy_bd := hy_bound x y hxy
  have hy_mem : y ∈ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : (y.natAbs : ℤ) ≤ (Bmax : ℤ) := by exact_mod_cast hy_bd
    omega
  have hx_root : x ∈ (polyY y).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpolyY_ne y), Polynomial.IsRoot]
    dsimp [polyY]
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    have heval_sum :
        (∑ i ∈ Finset.range (d + 1),
          Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i).eval x =
        ∑ i ∈ Finset.range (d + 1),
          (Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i).eval x :=
      map_sum (Polynomial.evalRingHom x)
        (fun i => Polynomial.C (f.coeff i * y ^ (d - i)) * Polynomial.X ^ i)
        (Finset.range (d + 1))
    rw [heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : ∑ i ∈ Finset.range (d + 1), f.coeff i * y ^ (d - i) * x ^ i =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hxy, sub_self]
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨y, hy_mem, Finset.mem_map.mpr ⟨x, hx_root, rfl⟩⟩
