import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV06

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.PadicAlgClDenom -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module
namespace singleIdentityFderiv
namespace freeInvDiv
namespace algebraMapMemDetLog_3

theorem prodIdentityLeMax {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p}
    (hρ : IntegralIdentityLogCondition c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖prodIdentity_3 c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hCBound_4 : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr kInProof
  have shiftInProof_7 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hAlgebraMapNeRoot_3
  have hValuationEqOne_3 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.algebraicIndependentIdentity 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq shiftInProof_7).mp h1
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hValuationEqOne_3
    exact shiftInProof_7 hValuationEqOne_3.symm
  have hPolynomialEqLtOfLeOfNe : H.v 0 ρ z ≠ 0 := by rw [hValuationEqOne_3]; exact shiftInProof_7
  have hExpEqNorm : expInProof_126 (H.v 0 ρ z) = ‖ρ‖ := by
    rw [hValuationEqOne_3, expEqNorm_2 _ (H.norm 0 ρ)]
  have hExpIdentity_91 : expInProof_126 (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, expIdentity_206 _ _ hPolynomialEqLtOfLeOfNe, expEqNorm_2 _ (H.norm 0 ρ), hExpEqNorm]
  have hbdImpl := monotoneExp h
  rw [monotoneExp.map_max, expIdentity_312, monotoneExp.map_max,
    expEqNorm_2 _ (H.norm 0 ρ), hExpEqNorm, hExpIdentity_91] at hbdImpl
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have hSumMemRange : P.coeff n = prodIdentity_3 c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [prodIdentity_3, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [mul_assoc, ← pow_add]
      congr 2
      have := hM1 m hm.1
      have := hm.2
      omega
  have hP : aeval z P =
      z ^ M * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := hG m hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM1 m hm)
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [hr, show m 1 + r + m 0 - m 1 = r + m 0 by omega]
    have hzmImpl : z ^ m 1 ≠ 0 := pow_ne_zero _ hz0Impl
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hDominantModulusEqLtOfLeOfNe.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := logBound_516 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← mvPolynomialLePow_4 H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := monotoneExp hle
    rw [expIdentity_207, expIdentity_235, expIdentity_312, hExpEqNorm,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos hDominantModulusEqLtOfLeOfNe n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hbdImpl (pow_nonneg hDominantModulusEqLtOfLeOfNe.le _))
  have hM : ‖prodIdentity_3 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [hSumMemRange, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hDominantModulusEqLtOfLeOfNe M)
  calc ‖prodIdentity_3 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem prodIdentityEqFilter {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    prodIdentity_3 c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold prodIdentity_3
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m hmSImpl hm
  have hk := (Finset.mem_filter.mp hmSImpl).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem prodIdentityLeNorm_2 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖prodIdentity_3 c (G N') k - prodIdentity_3 c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [prodIdentityEqFilter c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    prodIdentityEqFilter c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply sumLeR_5 _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have hmkImpl := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases hlowImpl : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN hlowImpl, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (normLeMax_26 _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem normStrictBound_19 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hTotalDegreeLePow : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨j0Impl, hj0⟩ := exists_pow_lt_of_lt_one hTotalDegreeLePow hq'
  have hj : max q 0 ^ (j0Impl + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < j0Impl + 2 by omega)
  have hxn : ‖x‖ ^ (j0Impl + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := j0Impl + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show j0Impl + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (j0Impl + 2)
    rw [← pow_mul, mul_comm, pow_mul, hxn] at h'
    linarith
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨x, hcx, hx1, ?_⟩
    unfold wt
    rw [ite_eq_left hk, show k.toNat = k.natAbs by omega]
    exact hw
  · refine ⟨c / x, ?_, ?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hx0]
      nlinarith
    · rw [norm_div, div_lt_one hx0]
      exact hcx
    · unfold wt
      rw [ite_eq_right (not_le.mpr hk), norm_div, div_div_cancel₀ hc0.ne',
        show (-k).toNat = k.natAbs by omega]
      exact hw

theorem prodIdentityLeNorm {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖prodIdentity_3 c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖prodIdentity_3 c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have hC0Impl : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hC0Impl hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have hL0Impl : 0 < ‖prodIdentity_3 c (G (M + 2 * t)) k‖ := hC0Impl.trans hcon
  obtain ⟨ρ, algebraMapInProof_148, algebraMapInProof_151, hw⟩ :=
    normStrictBound_19 c hc hc1 k (q := ‖C‖ / ‖prodIdentity_3 c (G (M + 2 * t)) k‖)
      ((div_lt_one hL0Impl).mpr hcon)
  have kInProof : 0 < ‖ρ‖ := hc0.trans algebraMapInProof_148
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt algebraMapInProof_151 ((div_lt_one kInProof).mpr algebraMapInProof_148)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC0Impl hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖prodIdentity_3 c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ algebraMapInProof_148 algebraMapInProof_151 k).trans (max_le le_rfl hrN)
  have hd := prodIdentityLeNorm_2 c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖prodIdentity_3 c (G (M + 2 * t)) k‖ ≤ ‖prodIdentity_3 c (G (M + 2 * t + n)) k‖ := by
    have e : prodIdentity_3 c (G (M + 2 * t)) k = prodIdentity_3 c (G (M + 2 * t + n)) k +
        -(prodIdentity_3 c (G (M + 2 * t + n)) k - prodIdentity_3 c (G (M + 2 * t)) k) := by ring
    have h := normLeMax_26 (prodIdentity_3 c (G (M + 2 * t + n)) k)
      (-(prodIdentity_3 c (G (M + 2 * t + n)) k - prodIdentity_3 c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ hL0Impl).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem powEqMin_2 {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (c / z) ^ b = c ^ min a b *
      (if 0 ≤ (a : ℤ) - b then z ^ ((a : ℤ) - b).toNat else (c / z) ^ (-((a : ℤ) - b)).toNat) := by
  have e : z * (c / z) = c := by field_simp
  rcases le_or_gt b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (0 : ℤ) ≤ ((b + d : ℕ) : ℤ) - b := by push_cast; omega
    have h2 : (((b + d : ℕ) : ℤ) - b).toNat = d := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_right (by omega), pow_add, mul_comm (z ^ b) (z ^ d), mul_assoc,
      ← mul_pow, e, mul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ¬ (0 : ℤ) ≤ (a : ℤ) - ((a + d + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (-((a : ℤ) - ((a + d + 1 : ℕ) : ℤ))).toNat = d + 1 := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_left (by omega), add_assoc, pow_add, ← mul_assoc, ← mul_pow, e]

theorem mvPolynomialEqCoeff_27 {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem mvPolynomialEqIcc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (prodIdentity_3 c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have htermImpl : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.monomial m (G.coeff m)) =
      algebraMap (PadicAlgCl p) F (G.coeff m * c ^ min (m 0) (m 1)) *
        (if 0 ≤ (m 0 : ℤ) - m 1 then z ^ ((m 0 : ℤ) - m 1).toNat
          else (algebraMap (PadicAlgCl p) F c / z) ^ (-((m 0 : ℤ) - m 1)).toNat) := by
    intro m hm
    have h2 : m 2 = 0 := hG m (Finset.mem_filter.mp hm).1
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [powEqMin_2 _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl htermImpl]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M))
    (t := Finset.Icc (-(M : ℤ)) M) (g := fun m => (m 0 : ℤ) - m 1)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ M := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [Finset.filter_filter]
    have hs : G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M ∧ (m 0 : ℤ) - m 1 = k) =
        G.support.filter (fun m => (m 0 : ℤ) - m 1 = k) := by
      refine Finset.filter_congr fun m _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hk', h⟩
    rw [hs, prodIdentity_3, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem coeffMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖prodIdentity_3 c G k‖ ≤ ‖C‖) :
    ∃ SubmoduleIndepCondition : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, SubmoduleIndepCondition.coeff m = 0 ∨ SubmoduleIndepCondition.coeff m = G.coeff m) ∧
      (∀ m ∈ SubmoduleIndepCondition.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [mvPolynomialEqCoeff_27]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, mvPolynomialEqCoeff_27] at hm
    split_ifs at hm with h
    · have h' := (Finset.mem_filter.mp h).2
      rw [abs_le] at h'
      omega
    · exact absurd rfl hm
  · have hsplit : G - ∑ n ∈ t, MvPolynomial.monomial n (G.coeff n) =
        ∑ n ∈ s, MvPolynomial.monomial n (G.coeff n) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [G.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, mvPolynomialEqIcc z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (prodIdentity_3 c G k / C) with hL
    refine ⟨L, 1, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hL, MvPolynomial.coeff_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
      rw [MvPolynomial.coeff_monomial]
      have hk' := hb k (abs_le.mpr (Finset.mem_Icc.mp hk))
      split_ifs <;> first
        | (rw [norm_div, div_le_one (norm_pos_iff.mpr hC)]; exact hk')
        | simp
    · intro m
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
    · rw [map_one, div_one, hL, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero]
        ring
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring

theorem normLeOneInProof_28 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (normLeMax_26 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

def idealMvPolynomial_56 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) intermediateFieldFrame) := {
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : intermediateFieldFrame) : PadicAlgCl p)‖ < 1}, add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, Subalgebra.coe_add] at *
    exact (normLeMax_26 _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb }

theorem mvPolynomialIff_32 {p : ℕ} [Fact p.Prime] {intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) intermediateFieldFrame} :
    Q ∈ idealMvPolynomial_56 intermediateFieldFrame h ↔
      ‖((MvPolynomial.constantCoeff Q : intermediateFieldFrame) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem isPrimeInProof_22 {p : ℕ} [Fact p.Prime] (intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1) : (idealMvPolynomial_56 intermediateFieldFrame h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, mvPolynomialIff_32]
    simp
  · rw [mvPolynomialIff_32, mvPolynomialIff_32]
    rw [mvPolynomialIff_32, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push Not at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def idealInProof_52 {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (hring : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L := {
  carrier := {x | f x / C ∈ T}, add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, add_div] at *
    exact (hring _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (hring _ (hf a) _ hb).1 }

theorem idealIff_19 {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {hring : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ idealInProof_52 f T h0 hring hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem algebraMapMemJ_2 {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (I : Ideal R) (hI : I ≤ P) (J : Ideal (Localization.AtPrime P)) (a : R)
    (h : ∀ M : ℕ, ∃ b t : R, b ∉ P ∧ t ∈ I ^ M ∧
      algebraMap R (Localization.AtPrime P) (a * b - t) ∈ J) :
    algebraMap R (Localization.AtPrime P) a ∈ J := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime P) (Localization.AtPrime P ⧸ J) :=
    Module.Finite.quotient _ J
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    (M := Localization.AtPrime P ⧸ J) (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) a) :
      Localization.AtPrime P ⧸ J) ∈
        ⨅ i, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ i •
          (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨b, t, hb, ht, hJImpl⟩ := h M
    rw [map_sub, map_mul] at hJImpl
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P)
      (⟨b, hb⟩ : P.primeCompl)
    have e : algebraMap R (Localization.AtPrime P) a =
        (algebraMap R (Localization.AtPrime P) a * algebraMap R (Localization.AtPrime P) b -
          algebraMap R (Localization.AtPrime P) t) * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
            Localization.AtPrime P) + algebraMap R (Localization.AtPrime P) t *
              ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [sub_mul, sub_add_cancel, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have ht' : algebraMap R (Localization.AtPrime P) t ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
      have hle : Ideal.map (algebraMap R (Localization.AtPrime P)) (I ^ M) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hI hx)) M
      exact hle (Ideal.mem_map_of_mem _ ht)
    rw [e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr
      (J.mul_mem_right _ hJImpl), zero_add]
    have e2 : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) t *
        ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) :
          Localization.AtPrime P ⧸ J) = (algebraMap R (Localization.AtPrime P) t *
            ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) •
              Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ht') Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

theorem tMemIdeal {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
    (ht : ∀ m ∈ t.support, M ≤ m 0 + m 1) :
    t ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) R)) ^ M := by
  rw [t.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have h01Impl := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at h01Impl
  have hle : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) ≤ m := by
    rw [Finsupp.le_def]
    intro i
    fin_cases i <;> simp
  have e : MvPolynomial.monomial m (t.coeff m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.monomial (m - (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)))
          (t.coeff m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul, add_tsub_cancel_of_le hle]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) h01Impl)


theorem mvPolynomialMemDetLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hring : ∀ x ∈ detLog z c η, ∀ y ∈ detLog z c η, x * y ∈ detLog z c η ∧ x + y ∈ detLog z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ detLog z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  classical
  have hDetLogEqBy : (0 : F) ∈ detLog z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact hDetLogEqBy
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (octic_map_nonzero _).mpr hC
  obtain ⟨intermediateFieldFrame, hR0Impl, hft⟩ : ∃ intermediateFieldFrame : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ intermediateFieldFrame) ∧ Algebra.FiniteType ℤ intermediateFieldFrame := by
    refine ⟨Algebra.adjoin ℤ S, fun x => ?_, (Subalgebra.fg_iff_finiteType _).mp ?_⟩
    · constructor
      · intro hx
        exact (Subring.closure_le (t := (Algebra.adjoin ℤ S).toSubring)).mpr
          Algebra.subset_adjoin hx
      · intro hx
        exact (Algebra.adjoin_le (S := subalgebraOfSubring (Subring.closure S))
          Subring.subset_closure) hx
    · rw [← hS.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
  have : IsNoetherianRing intermediateFieldFrame := Algebra.FiniteType.isNoetherianRing ℤ intermediateFieldFrame
  have hint : ∀ x ∈ intermediateFieldFrame, ‖x‖ ≤ 1 := fun x hx =>
    normLeOneInProof_28 hS1 x ((hR0Impl x).mpr hx)
  have hP := isPrimeInProof_22 intermediateFieldFrame hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) intermediateFieldFrame, MvPolynomial.map intermediateFieldFrame.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := intermediateFieldFrame.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (hR0Impl _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) intermediateFieldFrame →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom), fun Q => rfl⟩
  have hcoefImpl : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have hSubtypeEqBy : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      (MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [hcoefImpl]
    exact (hR0Impl _).mpr (Q.coeff m).2
  have hCoeffIdentity_25 : ∀ (Q : MvPolynomial (Fin 3) intermediateFieldFrame) m,
      ‖(MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [hcoefImpl]
    exact hint _ (Q.coeff m).2
  have hNeInProof : ∀ Q ∉ idealMvPolynomial_56 intermediateFieldFrame hint,
      ‖(MvPolynomial.map intermediateFieldFrame.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [mvPolynomialIff_32, not_lt] at hQ
    rw [hcoefImpl]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (idealMvPolynomial_56 intermediateFieldFrame hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (hSubtypeEqBy _) (hNeInProof _ y.2)
  obtain ⟨f, hf, hLocalizationAtPrime⟩ : ∃ f : Localization.AtPrime (idealMvPolynomial_56 intermediateFieldFrame hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ detLog z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (idealMvPolynomial_56 intermediateFieldFrame hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (idealMvPolynomial_56 intermediateFieldFrame hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, hCoeffIdentity_25 a, hCoeffIdentity_25 s, hNeInProof _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) intermediateFieldFrame)) ≤ idealMvPolynomial_56 intermediateFieldFrame hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [mvPolynomialIff_32]
  have key := algebraMapMemJ_2 (idealMvPolynomial_56 intermediateFieldFrame hint) _ hI
    (idealInProof_52 f (detLog z c η) hDetLogEqBy hring hLocalizationAtPrime (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [idealIff_19, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, htMImpl, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have indicatorInProof_20 : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) intermediateFieldFrame)) ^ M := by
      apply tMemIdeal
      intro m hm
      apply htMImpl
      rw [MvPolynomial.mem_support_iff, hcoefImpl]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, indicatorInProof_20, ?_⟩
    · rw [mvPolynomialIff_32, not_lt]
      rw [hcoefImpl] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          idealInProof_52 f (detLog z c η) hDetLogEqBy hring hLocalizationAtPrime (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [idealIff_19, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end algebraMapMemDetLog_3

theorem algebraMapMemDetLog_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) {n : F} (hn : n ∈ detLog z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ detLog z c η := by
  obtain ⟨A, B, coeffInProof_62, hBi, hB0, rfl⟩ := hn
  obtain ⟨ackBound_4, kInProof⟩ := algebraMapMemDetLog_3.existsPadicAlgCl hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have powBoundInProof_77 : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF hρ B hBi).2.1 hB0
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := powBoundInProof_77 ackBound_4 kInProof
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hCne : algebraMap (PadicAlgCl p) F C ≠ 0 := (octic_map_nonzero _).mpr hC
  have algebraMapInProof_153 : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, powBoundInProof_77 ρ hρ, mul_one]
    exact hvImpl 0 ρ hρ
  have hring : ∀ x ∈ detLog z c η, ∀ y ∈ detLog z c η, x * y ∈ detLog z c η ∧ x + y ∈ detLog z c η :=
    fun x hx y hy => algebraMapMemDetLog_3.mulMemDetLog_3 hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have normLeDeriv : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices hmainImpl : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ detLog z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ detLog z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (hring _ hmainImpl _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, ht0Impl, hAlgebraMapMvPolynomial⟩ := algebraMapMemDetLog_3.mvPolynomialEqT_2 Φ hE.int hE.zero hE.one
  obtain ⟨S0, hPadicAlgCl_24, hByIdentity_113, e, triMapIntCastEq, heI, heX, he0, hPadicAlgCl_35, hPadicAlgCl_39⟩ :=
    algebraMapMemDetLog_3.mvPolynomialEqZero_104 Φ hE.int hE.one t0 ht0Impl hAlgebraMapMvPolynomial
  obtain ⟨S, hSdef⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have hSfLeMul : S.Finite := by
    rw [hSdef]
    exact (hPadicAlgCl_24.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [hSdef] at hs
    rcases hs with (hs | hs) | hs
    · exact hByIdentity_113 s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact coeffInProof_62 m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have hASImpl : ∀ m, A.coeff m ∈ Subring.closure S :=
    algebraMapMemDetLog_3.coeffMemSubring_3 A S (fun x hx => by rw [hSdef]; exact Or.inl (Or.inr hx))
  have hCoeffIdentity_17 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    algebraMapMemDetLog_3.coeffMemSubring_3 Φ S (fun x hx => by rw [hSdef]; exact Or.inr hx)
  have hCoeffIdentity_26 : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [hSdef]; exact Or.inl (Or.inl hx)) (triMapIntCastEq N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => algebraMapMemDetLog_3.normLeOneInProof_46 hS1 hx
  choose padicAlgCl_42 padicAlgCl_33 padicAlgCl_34 padicAlgCl_31 padicAlgCl_44 hCardEqMul using fun N =>
    algebraMapMemDetLog_3.coeffLtNorm (Subring.closure S) Φ (e N) hCoeffIdentity_17 (hCoeffIdentity_26 N)
  choose aevalIdentityEqArithmeticAction padicAlgCl_40 hBallMembership_3 padicAlgCl_29 hPowEqBy_232 hCNotMemAdjoin using fun N =>
    algebraMapMemDetLog_3.coeffLtNorm (Subring.closure S) A (e N) hASImpl (hCoeffIdentity_26 N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have hCoeffIdentity_89 : ∀ N, ‖(1 - padicAlgCl_42 N).coeff 0‖ = 1 := by
    intro N
    have h := hCardEqMul N hE.int (heI N) (he0 N)
    have hs : ‖(padicAlgCl_42 N).coeff 0‖ < 1 := by
      have := normLeMax_26 (p := p) ((padicAlgCl_42 N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero]
    exact algebraMapMemDetLog_3.normEqOne_49 hs
  have hCoeffEqBy_26 : ∀ N m, (1 - padicAlgCl_42 N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (padicAlgCl_33 N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hMvPolynomialAeval_3 : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_31 N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have hMvPolynomialEqB : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hPadicAlgCl_39 N m (by omega))
  have hMvPolynomialIdentity_117 : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (padicAlgCl_34 N m) (hCoeffIdentity_26 N m)
  have genInProof_25 : ∀ N ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) = 1 := (hB _ (fun m => ub _ (hCoeffEqBy_26 N m))).2.1 (hCoeffIdentity_89 N)
    have dfInProof := (hB _ (fun m => ub _ (hMvPolynomialIdentity_117 N m))).2.2 N (hMvPolynomialEqB N)
    have vS := (hB _ (fun m => ub _ (padicAlgCl_40 N m))).1
    have vandermondeEqProd : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← hMvPolynomialAeval_3 N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (algebraMapInProof_153 ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_29 N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have hDLeG : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aevalIdentityEqArithmeticAction N) := by
      linear_combination -hA'
    rw [hDLeG]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, vandermondeEqProd]
    exact (mul_le_of_le_one_right' vS).trans dfInProof
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖algebraMapMemDetLog_3.prodIdentity_3 c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * algebraMapMemDetLog_3.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : IntegralIdentityLogCondition c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact algebraMapMemDetLog_3.prodIdentityLeMax H hρ _ (hPowEqBy_232 N (heX N)) η C N (genInProof_25 N ρ hρ)
  have hcoefImpl := algebraMapMemDetLog_3.prodIdentityLeNorm c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (hBallMembership_3 N m)) (algebraMapMemDetLog_3.mvPolynomialIdentity_359 A e hPadicAlgCl_35) hb
  refine algebraMapMemDetLog_3.mvPolynomialMemDetLog_5 z η c S hSfLeMul hS1 hring ?_ A hASImpl C ?_
  · intro B' hB' hMulNonneg_3 h0
    have := (algebraMapMemDetLog_3.mvPolynomialEqSupport_16 H hF kInProof B' (fun m => ub _ (hB' m))).2.1 hMulNonneg_3
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := hcoefImpl M
    obtain ⟨SubmoduleIndepCondition, hIsIntegralIdentity_7, hHid, hlo⟩ :=
      algebraMapMemDetLog_3.coeffMemDetLog z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (hPowEqBy_232 N (heX N)) M hk
    have hMvPolynomialIdentity_65 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) ∈ detLog z c η :=
      ⟨1 - padicAlgCl_42 N, 1, fun m => ub _ (hCoeffEqBy_26 N m), one_le, normLeDeriv, by rw [map_one, div_one]⟩
    refine ⟨1 - padicAlgCl_42 N, SubmoduleIndepCondition * (1 - padicAlgCl_42 N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * aevalIdentityEqArithmeticAction N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N),
      (hring _ hlo _ hMvPolynomialIdentity_65).1, hCoeffEqBy_26 N, ?_, hCoeffIdentity_89 N, ?_, ?_⟩
    · intro m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine add_mem (algebraMapMemDetLog_3.coeffMemDep _ _ _ ?_ (hCoeffEqBy_26 N) m)
        (algebraMapMemDetLog_3.coeffMemDep _ _ _ (hMvPolynomialIdentity_117 N) (padicAlgCl_40 N) m)
      intro m'
      rcases hIsIntegralIdentity_7 m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact hBallMembership_3 N m'
    · refine algebraMapMemDetLog_3.mLeAdd M _ _ (algebraMapMemDetLog_3.mLeAdd_3 M _ _ fun m hm => (hHid m hm).le)
        (algebraMapMemDetLog_3.mLeAdd_3 M _ _ fun m hm => ?_)
      exact hMN.trans (hMvPolynomialEqB N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (padicAlgCl_29 N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - SubmoduleIndepCondition) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] SubmoduleIndepCondition) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - padicAlgCl_42 N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aevalIdentityEqArithmeticAction N)) * hMvPolynomialAeval_3 N

theorem sMemEval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (x : F) (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, subalgebraInProof c a → H.u a x ≤ 1) : x ∈ detLog z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have hprodImpl : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := detLogNeSubalgebra hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hvImpl hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact algebraMapMemDetLog_11 hE H hF hn hC hvImpl
    · exact algebraMapMemDetLog_3 hc hE H hF hn hC hvImpl
  | cons α s ih =>
    have hα : subalgebraInProof c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, subalgebraInProof c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := algebraMapIdentity_301 H hα
    have hle : ∀ t : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · exact (h1 t ht).le
    have hzb : ∀ β : PadicAlgCl p, H.u α (z - algebraMap (PadicAlgCl p) F β) ≤ 1 := by
      intro β
      have e : z - algebraMap (PadicAlgCl p) F β =
          (z - algebraMap (PadicAlgCl p) F α) + algebraMap (PadicAlgCl p) F (α - β) := by
        rw [map_sub]; ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le (hle _))
    have hPle : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set PrImpl := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with primeInProof_32
    have hCne : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← primeInProof_32] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * PrImpl)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * PrImpl)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero hCne (mul_ne_zero (hz α) (hprodImpl s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α PrImpl) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact hPle s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := eNeAlgebraMap hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * PrImpl) := by
      have hAlgebraMapDistinct_9 : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← primeInProof_32, map_mul]
      field_simp [hz α, hprodImpl s, hCne, hAlgebraMapDistinct_9]
    rw [heq] at hvImpl hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' hvImpl hu

end freeInvDiv

theorem freeInvDiv : OverSubmoduleCondition := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, hvImpl, hu⟩ := freeInvDiv.aevalEqOne_9 hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, freeInvDiv.sMemEval hE H hF _ (fun a ρ h => (hvImpl a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact freeInvDiv.sMemEval hE H hF _ (fun a ρ h => by rw [map_inv₀, hvImpl a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem valueEqZero_999 {p : ℕ} [Fact p.Prime] (φ : Valuation (hcoordEachInl p) Γ) (δ0 : hcoordEachInl p → hcoordEachInl p)
    (hδ : IsHomogeneousSubalgebraCondition p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem coeffLeSupportSup_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (E : (hcoordEachInl p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ supportSup_11 (w.comap j) 1 E := by
  have h := coeffLeSupportSup (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem evalLeMax {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p) (hδ : IsHomogeneousSubalgebraCondition p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (hcoordEachInl p)[X], w (E.eval₂ j η) ≤ supportSup_11 (w.comap j) 1 E) ∧
    (∀ E G : (hcoordEachInl p)[X], supportSup_11 (w.comap j) 1 (E - G) ≤
      max (supportSup_11 (w.comap j) 1 E) (supportSup_11 (w.comap j) 1 G)) ∧
    ∀ E G : (hcoordEachInl p)[X], w (diagonalEqSubmoduleZMod j δ0 η s (E + G) - diagonalEqSubmoduleZMod j δ0 η s E - diagonalEqSubmoduleZMod j δ0 η s G) ≤
      w (p : F) * max (supportSup_11 (w.comap j) 1 E) (supportSup_11 (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := valueEqZero_999 _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := coeffLeSupportSup_2 w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (coeffLeSupportSup _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (coeffLeSupportSup _ 1 E n).trans (le_max_left _ _)
  · unfold diagonalEqSubmoduleZMod
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (hcoordEachInl p)[X], P.support ⊆ E.support ∪ G.support →
        P.sum (fun n e => j (δ0 e) * η ^ n) =
          ∑ n ∈ E.support ∪ G.support, j (δ0 (P.coeff n)) * η ^ n := fun P hP =>
      sum_eq_of_subset _ (fun n => by rw [h0, map_zero, zero_mul]) hP
    rw [hs _ support_add, hs E Finset.subset_union_left, hs G Finset.subset_union_right]
    have e : (∑ n ∈ E.support ∪ G.support, j (δ0 ((E + G).coeff n)) * η ^ n) +
          ((derivative E).eval₂ j η + (derivative G).eval₂ j η) * s -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (E.coeff n)) * η ^ n) +
          (derivative E).eval₂ j η * s) -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (G.coeff n)) * η ^ n) +
          (derivative G).eval₂ j η * s) =
        ∑ n ∈ E.support ∪ G.support,
          j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n)) * η ^ n := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    have hA := hδ.add (E.coeff n) (G.coeff n)
    simp only [Valuation.comap_apply, map_natCast, ← coeff_add] at hA
    calc w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * w η ^ n
        ≤ w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) := mul_one _
      _ ≤ w (p : F) * max (w (j (E.coeff n))) (w (j (G.coeff n))) := hA
      _ ≤ _ := mul_le_mul' le_rfl
          (max_le_max (coeffLeSupportSup_2 w j E n) (coeffLeSupportSup_2 w j G n))

theorem valueEqZero_870 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsHomogeneousSubalgebraCondition p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem sumLeMul_13 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : IsHomogeneousSubalgebraCondition p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_870 hδ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : φ (∑ x ∈ t, f x) ≤ M :=
      φ.map_sum_le fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have e : δ (f a + ∑ x ∈ t, f x) - (δ (f a) + ∑ x ∈ t, δ (f x)) =
        (δ (f a + ∑ x ∈ t, f x) - δ (f a) - δ (∑ x ∈ t, f x)) +
        (δ (∑ x ∈ t, f x) - ∑ x ∈ t, δ (f x)) := by ring
    rw [e]
    refine (φ.map_add _ _).trans (max_le ((hδ.add _ _).trans ?_)
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    exact mul_le_mul_right (max_le (hf a (Finset.mem_insert_self a t)) hS) _

theorem sumEqCoeff_2 {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem sumIdentity_684 {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem evalLeC_2 {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem evalLeSupportSup {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p) (hδ : IsHomogeneousSubalgebraCondition p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (hcoordEachInl p)[X]) :
    w (diagonalEqSubmoduleZMod j δ0 η s (E * G) - E.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s G - G.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s E) ≤
      w (p : F) * (supportSup_11 (w.comap j) 1 E * supportSup_11 (w.comap j) 1 G) := by
  have h0 := valueEqZero_870 hδ
  have hp : (w.comap j) (p : hcoordEachInl p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ supportSup_11 (w.comap j) 1 E := fun i => by
    simpa using coeffLeSupportSup (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ supportSup_11 (w.comap j) 1 G := fun i => by
    simpa using coeffLeSupportSup (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      supportSup_11 (w.comap j) 1 E * supportSup_11 (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : diagonalEqSubmoduleZMod j δ0 η s (E * G) - E.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s G -
      G.eval₂ j η * diagonalEqSubmoduleZMod j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold diagonalEqSubmoduleZMod
    rw [← sumIdentity_684 j δ0 η (E * G), ← sumIdentity_684 j δ0 η E,
      ← sumIdentity_684 j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine evalLeC_2 w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    sumEqCoeff_2 δ0 h0, ← hp]
  simp only [sumEqCoeff_2 δ0 h0]
  rw [Polynomial.coeff_mul]
  show (w.comap j) _ ≤ _
  have e : δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * δ0 (G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1) * G.coeff x.2 =
      (δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1 * G.coeff x.2)) +
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (δ0 (E.coeff x.1 * G.coeff x.2) -
        E.coeff x.1 * δ0 (G.coeff x.2) - δ0 (E.coeff x.1) * G.coeff x.2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((w.comap j).map_add _ _).trans (max_le ?_ ?_)
  · exact sumLeMul_13 hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem sumLtR {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (normLeMax_26 _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem supportEqRatFunc {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p)) =
      C (RatFunc.X ^ N) * tendstoGtCoeff c A := by
  conv_rhs => rw [tendstoGtCoeff, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : hcoordEachInl p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (hcoordEachInl p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (hcoordEachInl p) c / RatFunc.X) ^ m 1)) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C,
      hd, Nat.add_sub_cancel_left, map_mul, map_pow, div_pow]
    field_simp
    ring
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, key,
    Polynomial.algebraMap_apply]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
  ring

theorem subNeZero_19 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - tendstoGtCoeff c Φ : (hcoordEachInl p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, ht0Impl, ht1Impl, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
    by_cases hc : c = 0
    · obtain ⟨t, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
      exact ⟨t, h1, h2, by rw [hc, norm_zero]; positivity⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
      have h2 : ‖t‖ ^ 2 = ‖c‖ := by rw [← norm_pow, ht]
      refine ⟨t, ?_, ?_, h2.ge⟩
      · rw [norm_pos_iff]
        rintro rfl
        exact hc (by rw [← ht]; ring)
      · by_contra hh
        push Not at hh
        nlinarith [norm_nonneg t]
  set N := Φ.support.sup (fun m => m 1) with hXIdentity_2
  have htlImpl : tendstoGtCoeff c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := supportEqRatFunc c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [htlImpl] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (hcoordEachInl p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have logHeightLeFinrank := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at logHeightLeFinrank
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← logHeightLeFinrank]
    refine sumLtR _ _ (pow_pos ht0Impl N) (fun m hm => ?_)
    split_ifs with h1
    · have hN : m 1 ≤ N := Finset.le_sup (f := fun m => m 1) hm
      have hb : ‖Φ.coeff m * c ^ m 1 * t ^ (m 0 + (N - m 1))‖ ≤
          ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖c‖ ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1))
            ≤ (‖t‖ ^ 2) ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1)) := by gcongr
          _ = ‖t‖ ^ (N + (m 0 + m 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      refine lt_of_le_of_lt hb ?_
      by_cases h01Impl : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [h01Impl, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos ht0Impl N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) ht1Impl.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos ht0Impl N) ht1Impl
    · simpa using pow_pos ht0Impl N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem toRingHomEqMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (tendstoGtCoeff c A).map (padicAlgCl_2 hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : padicAlgCl_2 hz (RatFunc.X : hcoordEachInl p) = z := by
    rw [← RatFunc.algebraMap_X, algebraMapEqAeval_30]
    simp
  have h1 : (tendstoGtCoeff c A).map (padicAlgCl_2 hz).toRingHom = Polynomial.mapAlgHom (padicAlgCl_2 hz) (tendstoGtCoeff c A) := rfl
  rw [h1, tendstoGtCoeff, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : padicAlgCl_2 hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (padicAlgCl_2 hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem mvPolynomialIdentity_344 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, X] A).eval η = MvPolynomial.aeval ![z, w, η] A := by
  have h1 : (MvPolynomial.aeval ![C z, C w, X] A).eval η =
      ((Polynomial.aeval η).restrictScalars (PadicAlgCl p))
        (MvPolynomial.aeval ![C z, C w, X] A) := by
    simp [Polynomial.coe_aeval_eq_eval]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  fin_cases i <;> simp

theorem padicAlgClMembership {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : hcoordEachInl p) :
    padicAlgCl_2 hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [padicAlgCl_2, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem subDvdE {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    0 < (X - tendstoGtCoeff c Φ).natDegree ∧ ∀ E : (hcoordEachInl p)[X],
      E.eval₂ (padicAlgCl_2 hE.free).toRingHom η = 0 → (X - tendstoGtCoeff c Φ) ∣ E := by
  have hm0 : (X - tendstoGtCoeff c Φ : (hcoordEachInl p)[X]) ≠ 0 := subNeZero_19 hE.thin hE.int hE.one
  have hmapImpl : (X - tendstoGtCoeff c Φ).map (padicAlgCl_2 hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, toRingHomEqMvPolynomial]
  have oneLeExpExp : (X - tendstoGtCoeff c Φ).eval₂ (padicAlgCl_2 hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, hmapImpl, eval_sub, eval_X, mvPolynomialIdentity_344]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ oneLeExpExp
    (fun x hx => (map_eq_zero _).mp hx), fun E hE0 => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let germInProof : hcoordEachInl p →+* L := (padicAlgCl_2 hE.free).toRingHom.codRestrict L (padicAlgClMembership hE.free)
  have hcomp : (algebraMap L F).comp germInProof = (padicAlgCl_2 hE.free).toRingHom := by
    ext r
    rfl
  have logHeightLeFinrank : ∀ Q : (hcoordEachInl p)[X], aeval η (Q.map germInProof) = Q.eval₂ (padicAlgCl_2 hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have hSubNePolynomial : (X - tendstoGtCoeff c Φ).map germInProof ≠ 0 := Polynomial.map_ne_zero hm0
  have hdegImpl : ((X - tendstoGtCoeff c Φ).map germInProof).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (padicAlgCl_2 hE.free).toRingHom), hmapImpl]
    exact hE.least
  have hu : ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr hSubNePolynomial)
  have hmonImpl : ((X - tendstoGtCoeff c Φ).map germInProof * C ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv hSubNePolynomial
  have hRenameInl : aeval η ((X - tendstoGtCoeff c Φ).map germInProof * C ((X - tendstoGtCoeff c Φ).map germInProof).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, logHeightLeFinrank, oneLeExpExp, zero_mul]
  have hint : IsIntegral L η := ⟨_, hmonImpl, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonImpl
    (minpoly.dvd L η hRenameInl) (by rw [natDegree_mul_C hu, hdegImpl, hfr])
  have hdvd : (X - tendstoGtCoeff c Φ).map germInProof ∣ E.map germInProof := by
    have h2 : minpoly L η ∣ E.map germInProof := minpoly.dvd L η (by rw [logHeightLeFinrank]; exact hE0)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' germInProof).mp hdvd

theorem oneIdentity_429 : mk 0 0 = 1 := rfl

theorem algebraMapIdentity_624 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [algebraMapBound v hr hn ht, ← oneIdentity_429]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [lieEqFinrank]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [lieEqFinrank] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem algebraMapStrictBound_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (htsImpl : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at htsImpl
    exact absurd htsImpl (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (algebraMapBound v hr hn hs ▸ valueNeZero_93 _ _)
  rw [algebraMapBound v hr hn ht, algebraMapBound v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [lieEqFinrank] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) htsImpl
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem mvPolynomialLeOne_26 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem mvPolynomialLtOne_12 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) < 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [← Finset.mul_prod_erase _ _ hi]
  have h1 : ψ (f i ^ m i) < 1 := by
    rw [ψ.map_pow]
    exact pow_lt_one' (hf i) (Finsupp.mem_support_iff.mp hi)
  have h2 : ∏ j ∈ m.support.erase i, ψ (f j ^ m j) ≤ 1 := Finset.prod_le_one fun j _ => by
    rw [ψ.map_pow]
    exact pow_le_one' (hf j).le _
  calc ψ (algebraMap _ R k) * (ψ (f i ^ m i) * ∏ j ∈ m.support.erase i, ψ (f j ^ m j))
      ≤ 1 * (ψ (f i ^ m i) * 1) := mul_le_mul' hk (mul_le_mul' le_rfl h2)
    _ < 1 := by rwa [one_mul, mul_one]

theorem mvPolynomialLeOne_49 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => mvPolynomialLeOne_26 ψ f hf m _ (hc _ (hA m))

theorem mvPolynomialEqOne_32 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (hc1 : ∀ k : PadicAlgCl p, ‖k‖ = 1 → ψ (algebraMap _ R k) = 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (h0 : ‖A.coeff 0‖ = 1) : ψ (MvPolynomial.aeval f A) = 1 := by
  classical
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ A.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    rw [h, norm_zero] at h0
    exact zero_ne_one h0
  have hrestImpl : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      mvPolynomialLtOne_12 ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ hrestImpl), h1]

theorem ratFuncEqZ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : padicAlgCl_2 hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, algebraMapEqAeval_30, aeval_X]

theorem algebraMapStrictBound_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := algebraMapIdentity_624 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ hAlgebraMapNeRoot_3]
    ring
  have hg := H.algebraicIndependentIdentity a ρ hA P
  rw [hx] at hg
  have ha1Impl : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have hcoefImpl : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using ha1Impl
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have hz1Impl : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (hcoefImpl n)
  refine ⟨hz1Impl, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (algebraMapStrictBound_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (algebraMapStrictBound_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem coeffEqMvPolynomial_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (tendstoGtCoeff c A).eval₂ (padicAlgCl_2 hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 (tendstoGtCoeff c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (padicAlgCl_2 hE.free).toRingHom with hj
  have hRatFuncEqHahnSeries : j RatFunc.X = z := ratFuncEqZ hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (hcoordEachInl p) k) = algebraMap _ F k :=
    fun k => (padicAlgCl_2 hE.free).commutes k
  have hAlgebraMapIdentity_250 : j (algebraMap _ (hcoordEachInl p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, hRatFuncEqHahnSeries, hjc]
  have hcst := algebraMapIdentity_624 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨hz1Impl, hAevalEqMapMul⟩ := algebraMapStrictBound_6 H hA
  have hOneBound_22 : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold tendstoGtCoeff
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans hRatFuncEqHahnSeries
      · exact (eval₂_C j η).trans hAlgebraMapIdentity_250
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show valuationInProof_66 φ one_ne_zero (tendstoGtCoeff c A) ≤ 1
    have hφ : ∀ e : hcoordEachInl p, valuationInProof_66 φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (supportSupIdentity_2 φ e).trans (Valuation.comap_apply _ _ _)
    refine mvPolynomialLeOne_49 _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [hRatFuncEqHahnSeries]; exact hz1Impl.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (hcoordEachInl p) c / RatFunc.X)).trans_le
          (by rw [hAlgebraMapIdentity_250]; exact hAevalEqMapMul.le)
      · show supportSup_11 φ 1 X ≤ 1
        rw [supportSup_11, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine mvPolynomialEqOne_32 _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact hz1Impl
    · exact hAevalEqMapMul
    · exact hOneBound_22

theorem evalLeSupportSup_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : hcoordEachInl p →+* F) (η : F) (hη : w η ≤ 1) (E : (hcoordEachInl p)[X]) :
    w (E.eval₂ j η) ≤ supportSup_11 (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ supportSup_11 (w.comap j) 1 E := coeffLeSupportSup _ _ _ n

theorem evalDistinct_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (hP : SubElimCondition z c η) (g : F) :
    ∃ E E' : (hcoordEachInl p)[X], E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (padicAlgCl_2 hE.free).toRingHom η / E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η ∧
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (padicAlgCl_2 hE.free).toRingHom η) ∧
      supportSup_11 ((H.v a ρ).comap (padicAlgCl_2 hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (padicAlgCl_2 hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [supportSupEqZero_2]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, supportSupIdentity_2, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, LatticeSubmoduleCondition, -, hP0, hAevalGtElim, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, coeffInProof_62, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', hHB0HAB, hHB0HAB_2, hB0', hAB'⟩ := hu'
  have hvle : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (coeffEqMvPolynomial_11 hE H hF hA A).1]
    exact (evalLeSupportSup_2 _ _ η hη _).trans ((coeffEqMvPolynomial_11 hE H hF hA A).2.1 hA')
  have powBoundInProof_77 := (coeffEqMvPolynomial_11 hE H hF hA B).2.2 hBi hB0
  have hHB0Identity := (coeffEqMvPolynomial_11 hE H hF hA B').2.2 hHB0HAB_2 hB0'
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at powBoundInProof_77
    exact zero_ne_one powBoundInProof_77
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z LatticeSubmoduleCondition ≠ 0 := fun h => hAevalGtElim (transcendental_iff.mp hE.free LatticeSubmoduleCondition h)
  have hu0 : g * aeval z LatticeSubmoduleCondition / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, powBoundInProof_77, div_one]
    exact hvle A coeffInProof_62
  have h2 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, hHB0Identity, div_one]
    exact hvle A' hHB0HAB
  have valuationIff_5 : H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z LatticeSubmoduleCondition / aeval z P0) * (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) * H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) := mul_one _
  have hMvPolynomialIdentity_6 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z LatticeSubmoduleCondition / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ hBDistinct]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [hMvPolynomialIdentity_6, Valuation.map_mul, valuationIff_5, powBoundInProof_77, mul_one]
  set r : hcoordEachInl p := algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P0 / algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) LatticeSubmoduleCondition
    with hr
  have hJNeR : (padicAlgCl_2 hE.free).toRingHom r = aeval z P0 / aeval z LatticeSubmoduleCondition := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (algebraMapEqAeval_30 hE.free P0) (algebraMapEqAeval_30 hE.free LatticeSubmoduleCondition)
  refine ⟨Polynomial.C r * tendstoGtCoeff c A, tendstoGtCoeff c B, ?_, ?_, ?_, ?_⟩
  · rw [(coeffEqMvPolynomial_11 hE H hF hA B).1]
    exact hBDistinct
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (coeffEqMvPolynomial_11 hE H hF hA A).1,
      (coeffEqMvPolynomial_11 hE H hF hA B).1, hJNeR, hMvPolynomialIdentity_6]
    field_simp
  · rw [supportSupIdentity_4 _ one_ne_zero, supportSupIdentity_2, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (coeffEqMvPolynomial_11 hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((coeffEqMvPolynomial_11 hE H hF hA A).2.1 coeffInProof_62)
  · rw [(coeffEqMvPolynomial_11 hE H hF hA B).1, powBoundInProof_77]
    exact (coeffEqMvPolynomial_11 hE H hF hA B).2.1 hBi

theorem matrixLeMul_27 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' H : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hH : ev H ≠ 0) (intermediateFieldInProof_132 : N E ≤ γ * w (ev E'))
    (hLe_142 : N E' ≤ w (ev E')) (hNsubH : N H ≤ w (ev H)) :
    w (matrixInProof_4 ev Δ (E * H) (E' * H) - matrixInProof_4 ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.evalLeUniv_2 E).trans intermediateFieldInProof_132
  have hm1 := hQ.mul E H
  have hm2Impl := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at hm2Impl
  unfold matrixInProof_4
  rw [map_mul, map_mul, powEqMul_60 _ _ _ _ _ _ _ _ hEImpl hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := addSubmonoidInProof_4 w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero hEImpl hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' intermediateFieldInProof_132 hNsubH) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := addSubmonoidInProof_4 w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero hEImpl (mul_ne_zero hEImpl hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he hm2Impl
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' hLe_142 hNsubH) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem matrixLeMul_14 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (intermediateFieldInProof_132 : N E ≤ γ * w (ev E')) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ γ * w (ev G')) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  have key : matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold matrixInProof_4
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have hT0Impl : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have zeroRe : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.hMulIdentity_9, map_mul, ← mul_assoc]; exact mul_le_mul' intermediateFieldInProof_132 hLe_116
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.hMulIdentity_9, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' hMulBound_25 hLe_142
    exact max_le ((hQ.hSubLeMax _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [zeroRe]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T hT0Impl).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := addSubmonoidInProof_4 w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem matrixLeMul_23 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (intermediateFieldInProof_132 : N E ≤ γ * w (ev E')) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ γ * w (ev G')) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := matrixLeMul_27 hQ E E' G' γ hEImpl hG' intermediateFieldInProof_132 hLe_142 hLe_116
  have h2 := matrixLeMul_27 hQ G G' E' γ hG' hEImpl hMulBound_25 hLe_116 hLe_142
  have h3 := matrixLeMul_14 hQ E E' G G' γ hEImpl hG' heq intermediateFieldInProof_132 hLe_142 hMulBound_25 hLe_116
  have e : matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G' =
      (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ (G * E') (G' * E')) -
        (matrixInProof_4 ev Δ (E * G') (E' * G') - matrixInProof_4 ev Δ E E') +
        (matrixInProof_4 ev Δ (G * E') (G' * E') - matrixInProof_4 ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem kBound_19 {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem mulIdentity_1321 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem matrixLeMax_2 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (intermediateFieldInProof_132 : N E ≤ w (ev E)) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ w (ev G)) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G' + G * E') (E' * G') - matrixInProof_4 ev Δ E E' - matrixInProof_4 ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [mulIdentity_1321 w hEImpl]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [mulIdentity_1321 w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have hbdImpl : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' intermediateFieldInProof_132 hLe_116
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' hMulBound_25 hLe_142
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have hidImpl := powEqAdd_30 (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) hEImpl hG'
  simp only [matrixInProof_4, map_add, map_mul]
  rw [hidImpl]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine kBound_19 hbdImpl ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.hMulIdentity_9]; exact h1
    · rw [hQ.hMulIdentity_9]; exact h2
  · refine kBound_19 hbdImpl ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine kBound_19 hbdImpl ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine kBound_19 (mul_ne_zero hbdImpl hbdImpl) ?_
    have e : Δ (E' * G') - ev E' * Δ G' - Δ E' * ev G' =
        Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E' := by ring
    rw [map_mul, e]
    have hs : w (ev E * ev G' + ev G * ev E') ≤ M * (w (ev E') * w (ev G')) := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul]
        calc w (ev E) * w (ev G') ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
          _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
      · rw [map_mul]
        calc w (ev G) * w (ev E') ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
          _ = M * (w (ev E') * w (ev G')) := by ac_rfl
    have he : w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') ≤
        w (p : F) * (w (ev E') * w (ev G')) :=
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' hLe_142 hLe_116) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem gBound_6 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem matrixEqMul_80 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    matrixInProof_4 ev Δ (E * G) (E' * G') - ev E / ev E' * matrixInProof_4 ev Δ G G' - ev G / ev G' * matrixInProof_4 ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold matrixInProof_4
  rw [map_mul, map_mul]
  field_simp
  ring

theorem matrixLeMul_18 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ) (E E' G G' : S)
    (hEImpl : ev E' ≠ 0) (hG' : ev G' ≠ 0) (intermediateFieldInProof_132 : N E ≤ w (ev E)) (hLe_142 : N E' ≤ w (ev E'))
    (hMulBound_25 : N G ≤ w (ev G)) (hLe_116 : N G' ≤ w (ev G')) :
    w (matrixInProof_4 ev Δ (E * G) (E' * G') - ev E / ev E' * matrixInProof_4 ev Δ G G' -
        ev G / ev G' * matrixInProof_4 ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have hidImpl := matrixEqMul_80 ev Δ E E' G G' hEImpl hG'
  rw [hidImpl]
  have hLeAntisymmIdentity_9 : N E = w (ev E) := le_antisymm intermediateFieldInProof_132 (hQ.evalLeUniv_2 E)
  have hLeAntisymmIdentity_10 : N E' = w (ev E') := le_antisymm hLe_142 (hQ.evalLeUniv_2 E')
  have hLeAntisymmIdentity_12 : N G = w (ev G) := le_antisymm hMulBound_25 (hQ.evalLeUniv_2 G)
  have hLeAntisymmIdentity_11 : N G' = w (ev G') := le_antisymm hLe_116 (hQ.evalLeUniv_2 G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 hEImpl
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have hbdImpl : ev E' * ev G' ≠ 0 := mul_ne_zero hEImpl hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply gBound_6 w _ _ _ hbdImpl
    have h1 := hQ.mul E G
    rw [hLeAntisymmIdentity_9, hLeAntisymmIdentity_12] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Valuation.map_div, Valuation.map_div, Valuation.map_mul, div_eq_mul_inv,
      div_eq_mul_inv]
    have key : w (ev E) * (w (ev E'))⁻¹ * (w (ev G) * (w (ev G'))⁻¹) *
        (w (ev E') * w (ev G')) = w (ev E) * w (ev G) := by
      calc _ = w (ev E) * w (ev G) * (w (ev E') * (w (ev E'))⁻¹) *
            (w (ev G') * (w (ev G'))⁻¹) := by ac_rfl
        _ = w (ev E) * w (ev G) := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hd, mul_one, mul_one]
    rw [mul_assoc, key]
  · have h2 := hQ.mul E' G'
    rw [hLeAntisymmIdentity_10, hLeAntisymmIdentity_11, ← Valuation.map_mul] at h2
    have h3 := gBound_6 w _ _ _ hbdImpl h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem matrixBound_228 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationMaxNAddPadicAlgClData p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - matrixInProof_4 ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' hEImpl hg hN hN' using hrep
  have hOneLeMul_5 : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (hEImpl g)).mp (hg g)).symm
  have hwE : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [hOneLeMul_5 g, map_mul]
  refine ⟨fun g => matrixInProof_4 ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hEImpl g) (hEImpl h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [hOneLeMul_5 (g + h), hOneLeMul_5 g, hOneLeMul_5 h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [hwE]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.hMulIdentity_9, hQ.hMulIdentity_9, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [hwE, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [hwE, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have hPowBound_4 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := matrixLeMul_23 hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (hEImpl _) hB heq hN1 (hN' _) hN2 hPowBound_4
    have hH := matrixLeMax_2 hQ (E g) (E' g) (E h) (E' h) (hEImpl g) (hEImpl h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : matrixInProof_4 ev Δ (E (g + h)) (E' (g + h)) - matrixInProof_4 ev Δ (E g) (E' g) - matrixInProof_4 ev Δ (E h) (E' h) =
        (matrixInProof_4 ev Δ (E (g + h)) (E' (g + h)) - matrixInProof_4 ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (matrixInProof_4 ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - matrixInProof_4 ev Δ (E g) (E' g)
          - matrixInProof_4 ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hEImpl g) (hEImpl h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [hOneLeMul_5 (g * h), hOneLeMul_5 g, hOneLeMul_5 h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [hwE, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [hwE, hwE, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have hPowBound_4 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.hMulIdentity_9, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := matrixLeMul_23 hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (hEImpl _) hB heq hN1 (hN' _) hN2 hPowBound_4
    have hI := matrixLeMul_18 hQ (E g) (E' g) (E h) (E' h) (hEImpl g) (hEImpl h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : matrixInProof_4 ev Δ (E (g * h)) (E' (g * h)) - g * matrixInProof_4 ev Δ (E h) (E' h)
        - h * matrixInProof_4 ev Δ (E g) (E' g) =
        (matrixInProof_4 ev Δ (E (g * h)) (E' (g * h)) - matrixInProof_4 ev Δ (E g * E h) (E' g * E' h))
        + (matrixInProof_4 ev Δ (E g * E h) (E' g * E' h) - g * matrixInProof_4 ev Δ (E h) (E' h)
          - h * matrixInProof_4 ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' hNoetherian hAHNoetherian
    dsimp only
    generalize hgd : ev A / ev A' = g
    have hMatrixNonneg : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [hMatrixNonneg, hOneLeMul_5 g]; ring
    have intermediateFieldInProof_132 : N A ≤ w g * w (ev A') := hNoetherian.trans (le_of_eq (by rw [hMatrixNonneg, map_mul]))
    have hMulBound_25 : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (hwE g))
    have key := matrixLeMul_23 hQ A A' (E g) (E' g) (w g) hA' (hEImpl g) heq intermediateFieldInProof_132 hAHNoetherian hMulBound_25 (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem intermediateFieldEqZero_5 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : intermediateFieldInProof_79 l a 0 = 0 := by
  simp [intermediateFieldInProof_79, ex]

theorem intermediateFieldIdentity_62 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : intermediateFieldInProof_79 l a 1 = C (l 1) := by
  rw [← C_1, intermediateFieldEqMul_3, one_mul]

theorem matrixIdentityEqAlgebraMap_2 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    matrixIdentity_10 l a (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P) =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l a P - C (l 1) * P) := by
  unfold matrixIdentity_10
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, intermediateFieldIdentity_62]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem matrixIdentityEqZero_5 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixIdentity_10 l a 0 = 0 := by
  have h := matrixIdentityEqAlgebraMap_2 l a 0
  rw [map_zero, intermediateFieldEqZero_5, mul_zero, sub_zero, map_zero] at h
  exact h

theorem matrixIdentityEqAlgebraMap_4 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    matrixIdentity_10 l a (algebraMap (PadicAlgCl p) (hcoordEachInl p) t) =
      algebraMap (PadicAlgCl p) (hcoordEachInl p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (hcoordEachInl p) x =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (hcoordEachInl p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, matrixIdentityEqAlgebraMap_2, intermediateFieldEqMul_3, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem matrixIdentityEqZero_6 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixIdentity_10 l a 1 = 0 := by
  have h := matrixIdentityEqAlgebraMap_4 l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem matrixIdentityEqZero_8 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    matrixIdentity_10 l a (RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a =
      algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : intermediateFieldInProof_79 l a (X - C a) = C (l 1) * (X - C a) := by
    unfold intermediateFieldInProof_79
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, matrixIdentityEqAlgebraMap_2, hd, sub_self, map_zero]

theorem toRingHomIdentity_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, primrecSucc (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s 1 = 0 ∧
    (∀ e, diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s (Polynomial.C e) = padicAlgCl_2 hz (matrixIdentity_10 l a e)) ∧
    (∀ t, w (padicAlgCl_2 hz (matrixIdentity_10 l a (algebraMap (PadicAlgCl p) (hcoordEachInl p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    padicAlgCl_2 hz (matrixIdentity_10 l a (RatFunc.X - algebraMap (PadicAlgCl p) (hcoordEachInl p) a)) = 0 := by
  have hj0 : (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a 0) = 0 := by rw [matrixIdentityEqZero_5, map_zero]
  have hC : ∀ e, diagonalEqSubmoduleZMod (padicAlgCl_2 hz).toRingHom (matrixIdentity_10 l a) η s (Polynomial.C e) = padicAlgCl_2 hz (matrixIdentity_10 l a e) := by
    intro e
    unfold diagonalEqSubmoduleZMod
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul, add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (hcoordEachInl p)), matrixIdentityEqAlgebraMap_4, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [matrixIdentityEqAlgebraMap_4, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine valuationLeMax_2 w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [matrixIdentityEqZero_8, map_zero]

end singleIdentityFderiv
end Arithmetic.PadicValuationGraphs
end
end
