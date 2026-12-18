import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.Frame -/
section
noncomputable section

namespace Arithmetic.FourTermSeventhPowers

open Classical

namespace padicAlgCl_7

def subringPadicAlgCl (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) : Subring (PadicAlgCl p) :=
  Subring.closure (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1}))

def ValuationCondition (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a ∈ F, ∀ b ∈ F,
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
  ∀ b : ℚ_[p], ‖b‖ = 1 → ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖

def Frame (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (e m : ℕ)
    (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)) : Prop :=
  0 < e ∧ 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧ ζ ∈ F ∧ π ∈ F ∧
  (∀ k, u.coeff k ∈ subringPadicAlgCl p ζ) ∧ u.natDegree < e ∧
  π ^ e = (p : PadicAlgCl p) * u.eval π ∧ ‖u.eval π‖ = 1 ∧
  (∀ x ∈ F, ‖x‖ ≤ 1 →
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ subringPadicAlgCl p ζ) ∧ x = U.eval π) ∧
  (∀ G : Polynomial (PadicAlgCl p), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) → G.eval π = 0 →
    ∃ S : Polynomial (PadicAlgCl p), (∀ k, S.coeff k ∈ subringPadicAlgCl p ζ) ∧
      G = (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) * S) ∧
  ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n

theorem isAlgebraicMemIntermediateField (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ∃ y : PadicAlgCl p, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[p] {y} := by
  have : IsKrasner ℚ_[p] (PadicAlgCl p) := IsKrasner.of_completeSpace ℚ_[p] (PadicAlgCl p)
  have hxi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hMinpolyIdentity_21 : (minpoly ℚ_[p] x).Monic := minpoly.monic hxi
  have hMinpolyIdentity_33 : (minpoly ℚ_[p] x).aeval x = 0 := minpoly.aeval ℚ_[p] x
  have hMinpolyDistinct_4 : (minpoly ℚ_[p] x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  let S : Finset (PadicAlgCl p) :=
    {z ∈ ((minpoly ℚ_[p] x).rootSet (PadicAlgCl p)).toFinset | z ≠ x}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun z => ‖x - z‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ x' : PadicAlgCl p, IsConjRoot ℚ_[p] x x' → x ≠ x' → δ ≤ ‖x - x'‖ := by
    intro x' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun z => ‖x - z‖) (‖x - x'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet hxi]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet hxi] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖x‖ 1)) ^ (minpoly ℚ_[p] x).natDegree
      / ((minpoly ℚ_[p] x).natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, sSupEvalIdentity, hGmon⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
      (Padic.denseRange_ratCast p) hMinpolyIdentity_21 hε
  obtain ⟨b, hb, hab⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      (L := PadicAlgCl p) hε hMinpolyIdentity_33 hMinpolyIdentity_21 (gmon.map _)
      (by rw [Polynomial.natDegree_map]; exact sSupEvalIdentity.symm) hGmon (IsAlgClosed.splits _)
  have hab : ‖x - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖x‖ 1) > 0).ne'] using hab
    · simp [hMinpolyDistinct_4]
    · positivity
  refine ⟨b, ⟨g, gmon.ne_zero, ?_⟩, ?_⟩
  · have h := (Polynomial.mem_aroots'.mp hb).2
    rwa [Polynomial.aeval_map_algebraMap] at h
  · exact IsKrasner.krasner (minpoly.irreducible hxi).separable (IsAlgClosed.splits _)
      (Algebra.IsIntegral.isIntegral b) fun x' h1 h2 => lt_of_lt_of_le hab (norm_sub_le x' h1 h2)

theorem intermediateFieldMembership_12 (p : ℕ) [Fact p.Prime] :
    ∃ Fs : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p), Monotone Fs ∧
      (∀ n, FiniteDimensional ℚ_[p] (Fs n)) ∧ ∀ x, ∃ n, x ∈ Fs n := by
  obtain ⟨e, he⟩ := (Algebraic.countable ℚ (PadicAlgCl p)).exists_eq_range
    ⟨0, isAlgebraic_zero⟩
  refine ⟨fun n => IntermediateField.adjoin ℚ_[p] (e '' Set.Iic n), ?_, ?_, ?_⟩
  · intro m n hmn
    exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  · intro n
    have : Finite (e '' Set.Iic n) := ((Set.finite_Iic n).image e).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  · intro x
    obtain ⟨y, hy, hxy⟩ := isAlgebraicMemIntermediateField p x
    have hy' : y ∈ Set.range e := he ▸ hy
    obtain ⟨n, rfl⟩ := hy'
    refine ⟨n, IntermediateField.adjoin.mono _ _ _ ?_ hxy⟩
    exact Set.singleton_subset_iff.mpr ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩

theorem finrankEqPow (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] F = (p : ℝ) ^ (-k) := by
  set y : F := ⟨x, hx⟩
  have hyi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hdvd := minpoly.degree_dvd hyi
  rw [IntermediateField.minpoly_eq] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hxi : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hxi
  have h1 : ‖x‖ = ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have h2 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) * ((minpoly ℚ_[p] x).natDegree : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have hc0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxi hx0
  refine ⟨((minpoly ℚ_[p] x).coeff 0).valuation * c, ?_⟩
  rw [hc, pow_mul, h2, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem powNeNorm (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (D : ℕ) (x y : PadicAlgCl p) (hx : x ∈ F) (hy : y ∈ F) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (a b q : ℤ) (ha : ‖x‖ ^ D = (p : ℝ) ^ (-a)) (hb : ‖y‖ ^ D = (p : ℝ) ^ (-b)) :
    x * y ^ q ∈ F ∧ x * y ^ q ≠ 0 ∧ ‖x * y ^ q‖ ^ D = (p : ℝ) ^ (-(a + b * q)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨F.mul_mem hx (zpow_mem hy q), mul_ne_zero hx0 (zpow_ne_zero q hy0), ?_⟩
  rw [norm_mul, norm_zpow, mul_pow, ha, ← zpow_natCast, ← zpow_mul, mul_comm _ (D : ℤ),
    zpow_mul, zpow_natCast, hb, ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  ring

theorem normIdentity_101 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ π ∈ F, ∃ e : ℕ, 0 < e ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  set D := Module.finrank ℚ_[p] F with denInProof_12
  have hD : 0 < D := Module.finrank_pos
  have hpF : (p : PadicAlgCl p) ∈ F := IntermediateField.natCast_mem F p
  have hpne : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  have hpD : ‖(p : PadicAlgCl p)‖ ^ D = (p : ℝ) ^ (-(D : ℤ)) := by
    rw [hpn, inv_pow, zpow_neg, zpow_natCast]
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ F, x ≠ 0 ∧ ‖x‖ ^ D = (p : ℝ) ^ (-(n : ℤ)) :=
    ⟨D, hD, _, hpF, hpne, hpD⟩
  set g := Nat.find hex with hgdef
  obtain ⟨hg0, π, hIdealIdentity_10, hValueNeZero, hKaehlerDifferentialIdentity_3⟩ := Nat.find_spec hex
  have hdivImpl : ∀ x ∈ F, x ≠ 0 → ∀ k : ℤ, ‖x‖ ^ D = (p : ℝ) ^ (-k) → ∃ n : ℤ, k = g * n := by
    intro x hx hx0 k hk
    obtain ⟨hm, hm0, hMLeD⟩ := powNeNorm p F D x π hx hIdealIdentity_10 hx0 hValueNeZero k g (-(k / g)) hk hKaehlerDifferentialIdentity_3
    have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hr : k + g * -(k / g) = k % g := by rw [Int.emod_def]; ring
    rw [hr] at hMLeD
    have hr0 : 0 ≤ k % g := Int.emod_nonneg k hg
    have hrgImpl : k % g < g := Int.emod_lt_of_pos k (by exact_mod_cast hg0)
    by_cases hz : k % g = 0
    · have hKLeG := Int.mul_ediv_add_emod k g
      exact ⟨k / g, by linarith⟩
    · exfalso
      have hpos : 0 < (k % g).toNat := by omega
      have hlt : (k % g).toNat < g := by omega
      refine Nat.find_min hex hlt ⟨hpos, _, hm, hm0, ?_⟩
      rw [Int.toNat_of_nonneg hr0]
      exact hMLeD
  obtain ⟨e, he⟩ := hdivImpl _ hpF hpne D hpD
  have he0 : 0 < e := by
    have : (0 : ℤ) < g * e := by rw [← he]; exact_mod_cast hD
    exact pos_of_mul_pos_right this (by exact_mod_cast hg0.le)
  have hRingHomIdentity_6 : 0 < ‖π‖ := norm_pos_iff.mpr hValueNeZero
  refine ⟨π, hIdealIdentity_10, e.toNat, by omega, ?_, ?_⟩
  · refine (pow_left_inj₀ (by positivity) (norm_nonneg _) hD.ne').mp ?_
    rw [hpD, ← pow_mul, mul_comm, pow_mul, hKaehlerDifferentialIdentity_3, ← zpow_natCast, ← zpow_mul,
      Int.toNat_of_nonneg he0.le, he]
    congr 1
    ring
  · intro x hx hx0
    obtain ⟨k, hk⟩ := finrankEqPow p F x hx hx0
    obtain ⟨n, hn⟩ := hdivImpl x hx hx0 k hk
    refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) n) hD.ne').mp ?_⟩
    rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast, hKaehlerDifferentialIdentity_3, ← zpow_mul, hn]
    congr 1
    ring

theorem algebraMapEqNorm_3 {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ = ‖x‖ :=
  PadicAlgCl.norm_extends p x

theorem padicAlgClIdentity_6 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), algebraMapEqNorm_3, Padic.norm_p]

theorem padicAlgClLtOne_4 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [padicAlgClIdentity_6]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem padicAlgClPos_2 (p : ℕ) [Fact p.Prime] : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [padicAlgClIdentity_6]
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem padicAlgClEqOne_9 {p : ℕ} [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), algebraMapEqNorm_3]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h)

theorem padicAlgClBound_2 {p : ℕ} [Fact p.Prime] (n : ℕ) (h : p ∣ n) :
    ‖(n : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem normEqOne_44 {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hη : η ^ m = 1) : ‖η‖ = 1 := by
  have h : ‖η‖ ^ m = 1 := by rw [← norm_pow, hη, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h

theorem normBoundInProof_204 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem normEqOne_34 {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (hpmImpl : ¬ p ∣ m)
    (hη : η ^ m = 1) (hNeInProof : η ≠ 1) : ‖η - 1‖ = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hpmImpl (dvd_zero p))
  have h1 : ‖η‖ = 1 := normEqOne_44 η m hm hη
  have hle : ‖η - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h1, norm_neg, norm_one, max_self]
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hs : (∑ i ∈ Finset.range m, η ^ i) = 0 := by
    have h := geom_sum_mul η m
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hNeInProof)
  have hmeq : (m : PadicAlgCl p) = ∑ i ∈ Finset.range m, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]
    simp
  have hlt' : ‖(m : PadicAlgCl p)‖ < 1 := by
    rw [hmeq]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (η - 1))
      fun i _ => ?_).trans_lt hlt
    rw [norm_sub_rev]
    exact normBoundInProof_204 η h1.le i
  rw [padicAlgClEqOne_9 m hpmImpl] at hlt'
  exact lt_irrefl _ hlt'

theorem normLeMax_20 {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) (t : ℝ)
    (ht : ‖a - b‖ ≤ t) (ht1Impl : t ≤ 1) :
    ‖a ^ p - b ^ p‖ ≤ max (‖(p : PadicAlgCl p)‖ * t) (t ^ p) := by
  have hp := (Fact.out : p.Prime)
  have ht0Impl : 0 ≤ t := (norm_nonneg _).trans ht
  have key : a ^ p - b ^ p = ∑ i ∈ Finset.range p,
      (a - b) ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : PadicAlgCl p) := by
    have h := add_pow (a - b) b p
    rw [sub_add_cancel] at h
    rw [h, Finset.sum_range_succ']
    simp
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_right (pow_nonneg ht0Impl p)) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hbpImpl : ‖b‖ ^ (p - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  rcases Nat.lt_or_ge (i + 1) p with hlt | hgeImpl
  · refine le_max_of_le_left ?_
    have h1 : ‖a - b‖ ^ (i + 1) ≤ t :=
      (pow_le_of_le_one (norm_nonneg _) (ht.trans ht1Impl) (Nat.succ_ne_zero i)).trans ht
    have h2 : ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ :=
      padicAlgClBound_2 _ (hp.dvd_choose_self (Nat.succ_ne_zero i) hlt)
    calc ‖a - b‖ ^ (i + 1) * ‖b‖ ^ (p - (i + 1)) * ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖
        ≤ t * 1 * ‖(p : PadicAlgCl p)‖ := by
          gcongr
      _ = ‖(p : PadicAlgCl p)‖ * t := by ring
  · have hip : i + 1 = p := by omega
    refine le_max_of_le_right ?_
    rw [hip, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ht p

theorem normLeMax_17 {p : ℕ} [Fact p.Prime] (τ : ℝ) (hτ : τ ≤ 1) (a b : PadicAlgCl p)
    (hb : ‖b‖ ≤ 1) (t : ℝ) (ht0Impl : 0 ≤ t) (hTBound_7 : t ≤ τ) (hab : ‖a - b‖ ≤ t)
    (n : ℕ) :
    ‖a ^ (p ^ n) - b ^ (p ^ n)‖ ≤ (max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))) ^ n * t := by
  have hp := (Fact.out : p.Prime)
  have inlInProof_57 : 0 ≤ τ := ht0Impl.trans hTBound_7
  have hAlgebraMapNeZero : 0 ≤ max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := le_max_of_le_left (norm_nonneg _)
  have hl1Impl : max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) ≤ 1 :=
    max_le (padicAlgClLtOne_4 p).le (pow_le_one₀ inlInProof_57 hτ)
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    set l := max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))
    have hs0 : 0 ≤ l ^ n * t := mul_nonneg (pow_nonneg hAlgebraMapNeZero n) ht0Impl
    have hDivMulCancelIdentity : l ^ n * t ≤ τ := (mul_le_of_le_one_left ht0Impl (pow_le_one₀ hAlgebraMapNeZero hl1Impl)).trans hTBound_7
    have h := normLeMax_20 (a ^ (p ^ n)) (b ^ (p ^ n))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (l ^ n * t) ih (hDivMulCancelIdentity.trans hτ)
    rw [pow_succ, pow_mul, pow_mul]
    refine h.trans (max_le ?_ ?_)
    · rw [pow_succ]
      have : ‖(p : PadicAlgCl p)‖ ≤ l := le_max_left _ _
      nlinarith
    · set s := l ^ n * t
      have hps : s ^ p = s ^ (p - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have h1 : s ^ (p - 1) ≤ τ ^ (p - 1) := pow_le_pow_left₀ hs0 hDivMulCancelIdentity _
      have h2 : τ ^ (p - 1) ≤ l := le_max_right _ _
      rw [hps, pow_succ]
      calc s ^ (p - 1) * s ≤ l * s := by gcongr; exact h1.trans h2
        _ = l ^ n * l * t := by ring

theorem powEqNorm (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (N : ℕ) (hN : 0 < N) (x : PadicAlgCl p) (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hq : ‖x ^ (p ^ N) - x‖ < 1) :
    ∃ ω ∈ F, ω ^ (p ^ N) = ω ∧ ‖ω - x‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖x ^ (p ^ N) - x‖ := ⟨_, rfl⟩
  rw [← hτ] at hq
  have inlInProof_57 : 0 ≤ τ := hτ ▸ norm_nonneg _
  obtain ⟨l, hl⟩ : ∃ l, l = max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := ⟨_, rfl⟩
  have hAlgebraMapNeZero : 0 ≤ l := hl ▸ le_max_of_le_left (norm_nonneg _)
  have hl1Impl : l < 1 := hl ▸ max_lt (padicAlgClLtOne_4 p)
    (pow_lt_one₀ inlInProof_57 hq (by have := hp.two_le; omega))
  let s : ℕ → PadicAlgCl p := fun n => x ^ ((p ^ N) ^ n)
  have hs1 : ∀ n, ‖s n‖ ≤ 1 := fun n => by
    simp only [s, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
  have hsucc : ∀ n, s (n + 1) = s n ^ (p ^ N) := fun n => by
    simp only [s, pow_succ, pow_mul]
  have hstepImpl : ∀ n, ‖s (n + 1) - s n‖ ≤ τ * l ^ n := by
    intro n
    induction n with
    | zero => simp [s, hτ]
    | succ n ih =>
      have e : s (n + 1 + 1) - s (n + 1) = s (n + 1) ^ (p ^ N) - s n ^ (p ^ N) := by
        rw [hsucc (n + 1), ← hsucc n]
      rw [e]
      have ht : τ * l ^ n ≤ τ := mul_le_of_le_one_right inlInProof_57 (pow_le_one₀ hAlgebraMapNeZero hl1Impl.le)
      have h := normLeMax_17 τ hq.le (s (n + 1)) (s n) (hs1 _) (τ * l ^ n)
        (mul_nonneg inlInProof_57 (pow_nonneg hAlgebraMapNeZero n)) ht ih N
      rw [← hl] at h
      refine h.trans ?_
      have : l ^ N ≤ l := pow_le_of_le_one hAlgebraMapNeZero hl1Impl.le hN.ne'
      calc l ^ N * (τ * l ^ n) ≤ l * (τ * l ^ n) := by gcongr
        _ = τ * l ^ (n + 1) := by ring
  have auxInProof : CauchySeq s := by
    refine cauchySeq_of_le_geometric l τ hl1Impl fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact hstepImpl n
  have hcomp : IsComplete ((F.toSubalgebra.toSubmodule : Set (PadicAlgCl p))) := by
    have : CompleteSpace F.toSubalgebra.toSubmodule := FiniteDimensional.completeSpace ℚ_[p] _
    exact completeSpace_coe_iff_isComplete.mp this
  obtain ⟨ω, hKInProof_5, hlim⟩ := cauchySeq_tendsto_of_isComplete hcomp
    (fun n => by show x ^ ((p ^ N) ^ n) ∈ F; exact pow_mem hx _) auxInProof
  refine ⟨ω, hKInProof_5, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds ω) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (ω ^ (p ^ N))) := by
      simp_rw [hsucc]
      exact hlim.pow _
    exact tendsto_nhds_unique h2 h1
  · have hbdImpl : ∀ n, ‖s n - x‖ ≤ τ := by
      intro n
      induction n with
      | zero => simp [s, inlInProof_57]
      | succ n ih =>
        rw [← sub_add_sub_cancel (s (n + 1)) (s n) x]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        exact (hstepImpl n).trans (mul_le_of_le_one_right inlInProof_57 (pow_le_one₀ hAlgebraMapNeZero hl1Impl.le))
    have ht : Filter.Tendsto (fun n => ‖s n - x‖) Filter.atTop (nhds ‖ω - x‖) :=
      (hlim.sub_const x).norm
    exact (le_of_tendsto' ht hbdImpl).trans_lt hq

def subringPadicAlgCl_3 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) := {
  carrier := {x | x ∈ F ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨F.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hb.2⟩
  one_mem' := ⟨F.one_mem, norm_one.le⟩, add_mem' {a b} ha hb := ⟨F.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨F.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨F.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩ }

def idealInProof_47 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Ideal (subringPadicAlgCl_3 p F) := {
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}, add_mem' {a b} ha hb := by
    show ‖((a : PadicAlgCl p) + b)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : PadicAlgCl p))‖ < 1
    simp
  smul_mem' c {x} hx := by
    show ‖((c : PadicAlgCl p) * x)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans_lt hx }

theorem idealIffPadicAlgCl_2 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (x : subringPadicAlgCl_3 p F) : x ∈ idealInProof_47 p F ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem idealIsMaximal (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (idealInProof_47 p F).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [idealIffPadicAlgCl_2] at h
    simp at h
  · rw [idealIffPadicAlgCl_2, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm x.2.2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : subringPadicAlgCl_3 p F := ⟨(x : PadicAlgCl p)⁻¹, F.inv_mem x.2.1, by
      rw [norm_inv, hx1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

theorem idealInProof_46 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : Finite (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F) := by
  have : ProperSpace F.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have hK : IsCompact ((Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image continuous_subtype_val
  obtain ⟨t, htsImpl, htf, hcov⟩ := hK.finite_cover_balls zero_lt_one
  have := htf.to_subtype
  have hmem : ∀ z ∈ t, z ∈ subringPadicAlgCl_3 p F := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := htsImpl hz
    refine ⟨w.2, ?_⟩
    simpa using hw
  refine Finite.of_surjective
    (fun z : t => Ideal.Quotient.mk (idealInProof_47 p F) ⟨z.1, hmem z.1 z.2⟩) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxK : (x : PadicAlgCl p) ∈ (Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1 :=
    ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2, rfl⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hxK)
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [idealIffPadicAlgCl_2]
  show ‖z - (x : PadicAlgCl p)‖ < 1
  rw [← dist_eq_norm, dist_comm]
  exact Metric.mem_ball.mp hxz

theorem normStrictBound_17 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x‖ < 1 ∨ ∃ j : ℕ, ‖x - ζ ^ j‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have := idealIsMaximal p F
  let _ : Field (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F) := Ideal.Quotient.field _
  have := idealInProof_46 p F
  let _ := Fintype.ofFinite (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F)
  have hpk : ((p : subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (idealInProof_47 p F))]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [idealIffPadicAlgCl_2]
    push_cast
    exact padicAlgClLtOne_4 p
  have : CharP (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  obtain ⟨n, -, hcard⟩ := FiniteField.card (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F) p
  have hn : 0 < (n : ℕ) := n.pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F)ˣ)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (g : subringPadicAlgCl_3 p F ⧸ idealInProof_47 p F)
  have hq : ‖(x0 : PadicAlgCl p) ^ (p ^ (n : ℕ)) - x0‖ < 1 := by
    have h : Ideal.Quotient.mk (idealInProof_47 p F) (x0 ^ (p ^ (n : ℕ))) =
        Ideal.Quotient.mk (idealInProof_47 p F) x0 := by
      rw [map_pow, hx0, ← hcard, FiniteField.pow_card]
    have h2 := Ideal.Quotient.eq.mp h
    rw [idealIffPadicAlgCl_2] at h2
    push_cast at h2
    exact h2
  obtain ⟨ζ, hFMembership, hPowEqDivPow_3, pointSubmodule_4⟩ := powEqNorm p F n hn x0 x0.2.1 x0.2.2 hq
  have hPadicAlgClIdentity : ‖(x0 : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm x0.2.2 (not_lt.mp fun h => ?_)
    have : Ideal.Quotient.mk (idealInProof_47 p F) x0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((idealIffPadicAlgCl_2 x0).mpr h)
    rw [hx0] at this
    exact g.ne_zero this
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [← sub_add_cancel ζ x0]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le pointSubmodule_4.le x0.2.2)
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, hPadicAlgClIdentity] at pointSubmodule_4
    exact lt_irrefl _ pointSubmodule_4
  have hq1Impl : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
  have hq2Impl : 1 < p ^ (n : ℕ) := Nat.one_lt_pow hn.ne' hp.one_lt
  refine ⟨ζ, hFMembership, p ^ (n : ℕ) - 1, by omega, ?_, ?_, ?_⟩
  · intro h
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p hn.ne'
    have h3 := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self hq1Impl] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · have h : ζ ^ (p ^ (n : ℕ) - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel hq1Impl, hPowEqDivPow_3, one_mul]
    exact mul_right_cancel₀ hValueNonneg_2 h
  · intro x hx hx1
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact Or.inl h
    right
    let sigInProof : subringPadicAlgCl_3 p F := ⟨x, hx, hx1⟩
    let elimInProof_26 : subringPadicAlgCl_3 p F := ⟨ζ, hFMembership, hζ1⟩
    have hxo : Ideal.Quotient.mk (idealInProof_47 p F) sigInProof ≠ 0 := by
      intro h0
      have := (idealIffPadicAlgCl_2 sigInProof).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact absurd h (not_le.mpr this)
    have hIdealIdentity_8 : Ideal.Quotient.mk (idealInProof_47 p F) elimInProof_26 = g := by
      rw [← hx0]
      refine Ideal.Quotient.eq.mpr ((idealIffPadicAlgCl_2 _).mpr ?_)
      exact pointSubmodule_4
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hxo))
    have hj' : g ^ j = Units.mk0 _ hxo := hj
    refine ⟨j, ?_⟩
    have hjk : Ideal.Quotient.mk (idealInProof_47 p F) sigInProof =
        Ideal.Quotient.mk (idealInProof_47 p F) (elimInProof_26 ^ j) := by
      rw [map_pow, hIdealIdentity_8, ← Units.val_pow_eq_pow_val, hj', Units.val_mk0]
    have h2 := (idealIffPadicAlgCl_2 _).mp (Ideal.Quotient.eq.mp hjk)
    push_cast at h2
    exact h2

def padicAlgCl_11 (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem normIdentity_98 {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) : ‖padicAlgCl_11 p b‖ = ‖b‖ := by
  rw [PadicInt.norm_def]
  exact algebraMapEqNorm_3 _

theorem polynomialEqEval_24 {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) :
    ∀ r ∈ subringPadicAlgCl p ζ, ∃ B : Polynomial ℤ_[p], r = B.eval₂ (padicAlgCl_11 p) ζ := by
  intro r hr
  have : subringPadicAlgCl p ζ ≤ (Polynomial.eval₂RingHom (padicAlgCl_11 p) ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro y (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · let b' : ℤ_[p] := ⟨b, hb⟩
      exact ⟨Polynomial.C b', by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl⟩
  obtain ⟨B, hB⟩ := this hr
  exact ⟨B, hB.symm⟩

theorem minpolyLeOne {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hζ : ζ ^ m = 1) (n : ℕ) : ‖(minpoly ℚ_[p] ζ).coeff n‖ ≤ 1 := by
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have h : spectralValue (minpoly ℚ_[p] ζ) ≤ 1 := by
    have : spectralNorm ℚ_[p] (PadicAlgCl p) ζ = 1 := by
      rw [PadicAlgCl.spectralNorm_eq]; exact normEqOne_44 ζ m hm hζ
    exact this.le
  exact (spectralValue_le_one_iff (minpoly.monic hint)).mp h n

theorem detLeOne_4 {p : ℕ} [Fact p.Prime] {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl p))
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hprodImpl : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprodImpl
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hprodImpl

theorem normBoundInProof_256 {p : ℕ} [Fact p.Prime] {d : ℕ} (z : Fin d → PadicAlgCl p)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hzzImpl : ∀ i j, i ≠ j → ‖z i - z j‖ = 1) (c : Fin d → PadicAlgCl p)
    (ε : ℝ) (hε : 0 ≤ ε) (hvImpl : ∀ i, ‖∑ j, c j * z i ^ (j : ℕ)‖ ≤ ε) (j : Fin d) :
    ‖c j‖ ≤ ε := by
  have hdetImpl : ‖(Matrix.vandermonde z).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun k hk => hzzImpl k i ?_
    rintro rfl
    simp at hk
  have hdet0 : (Matrix.vandermonde z).det ≠ 0 := by
    intro h; rw [h, norm_zero] at hdetImpl; exact zero_ne_one hdetImpl
  have hv' : (Matrix.vandermonde z).mulVec c = fun i => ∑ j, c j * z i ^ (j : ℕ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hadj : (Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c) =
      (Matrix.vandermonde z).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have key : c j = ((Matrix.vandermonde z).det)⁻¹ *
      ((Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c)) j := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdet0, one_mul]
  rw [key, norm_mul, norm_inv, hdetImpl, inv_one, one_mul, hv']
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hvImpl i)
  rw [Matrix.adjugate_apply]
  refine detLeOne_4 _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz _)

theorem polynomialIdentity_157 {p : ℕ} [Fact p.Prime] (ζ z : PadicAlgCl p)
    (hz : minpoly ℚ_[p] z = minpoly ℚ_[p] ζ) (P : Polynomial ℚ_[p]) :
    ‖Polynomial.aeval z P‖ = ‖Polynomial.aeval ζ P‖ := by
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
    ((Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).mp hz)
  rw [← hσ, AlgEquiv.smul_def, Polynomial.aeval_algHom_apply, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

theorem evalEqPadicAlgCl {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hpmImpl : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) (B : Polynomial ℤ_[p]) (hB : ‖B.eval₂ (padicAlgCl_11 p) ζ‖ < 1) :
    ∃ C : Polynomial ℤ_[p],
      B.eval₂ (padicAlgCl_11 p) ζ = (p : PadicAlgCl p) * C.eval₂ (padicAlgCl_11 p) ζ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hpmImpl (dvd_zero p))
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hgm : (minpoly ℚ_[p] ζ).Monic := minpoly.monic hint
  have hlift : minpoly ℚ_[p] ζ ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly ℚ_[p] ζ).coeff n, minpolyLeOne ζ m hm hζ n⟩, rfl⟩
  obtain ⟨dualNumberModel_2, hValueEqZero_21, hdegImpl, hmonImpl⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
  have hDPos : 0 < (minpoly ℚ_[p] ζ).natDegree := minpoly.natDegree_pos hint
  have hg1 : dualNumberModel_2 ≠ 1 := by
    intro h
    rw [← hdegImpl, h, Polynomial.natDegree_one] at hDPos
    exact lt_irrefl _ hDPos
  have logHeightLeFinrank : ∀ (Q : Polynomial ℤ_[p]) (y : PadicAlgCl p),
      Q.eval₂ (padicAlgCl_11 p) y = Polynomial.aeval y (Q.map PadicInt.Coe.ringHom) := by
    intro Q y
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have hAevalEqAlgebraMap_8 : dualNumberModel_2.eval₂ (padicAlgCl_11 p) ζ = 0 := by
    rw [logHeightLeFinrank, hValueEqZero_21]; exact minpoly.aeval _ _
  have integerInProof_17 : B.eval₂ (padicAlgCl_11 p) ζ = (B %ₘ dualNumberModel_2).eval₂ (padicAlgCl_11 p) ζ := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div B dualNumberModel_2]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hAevalEqAlgebraMap_8, zero_mul, add_zero]
  set R := B %ₘ dualNumberModel_2
  set d := (minpoly ℚ_[p] ζ).natDegree
  have hDegreeLeMul : R.natDegree < d := hdegImpl ▸ Polynomial.natDegree_modByMonic_lt B hmonImpl hg1
  set dotProductInProof := (minpoly ℚ_[p] ζ).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hsep : dotProductInProof.Separable := ((minpoly.irreducible hint).separable).map
  have hnd : dotProductInProof.roots.Nodup := Polynomial.nodup_roots hsep
  have hDotProductIdentity : dotProductInProof.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits dotProductInProof)]
    exact Polynomial.natDegree_map _
  classical
  have hcs : dotProductInProof.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnd, hDotProductIdentity]
  let e := Finset.equivFinOfCardEq hcs
  let z : Fin d → PadicAlgCl p := fun i => (e.symm i).1
  have hPolynomialIdentity_28 : ∀ i, Polynomial.aeval (z i) (minpoly ℚ_[p] ζ) = 0 := by
    intro i
    have h := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hgm),
      Polynomial.IsRoot, Polynomial.eval_map] at h
    rw [Polynomial.aeval_def]
    exact h
  have hMinpolyIdentity_15 : ∀ i, minpoly ℚ_[p] (z i) = minpoly ℚ_[p] ζ := fun i =>
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (hPolynomialIdentity_28 i) hgm).symm
  have hzmImpl : ∀ i, z i ^ m = 1 := by
    intro i
    have hdvd : minpoly ℚ_[p] ζ ∣ Polynomial.X ^ m - 1 :=
      minpoly.dvd ℚ_[p] ζ (by simp [hζ])
    obtain ⟨h, hh⟩ := hdvd
    have := congrArg (Polynomial.aeval (z i)) hh
    rw [map_mul, hPolynomialIdentity_28 i, zero_mul] at this
    simpa [sub_eq_zero] using this
  have hz1Impl : ∀ i, ‖z i‖ ≤ 1 := fun i => (normEqOne_44 (z i) m hm (hzmImpl i)).le
  have hzzImpl : ∀ i j, i ≠ j → ‖z i - z j‖ = 1 := by
    intro i j hij
    have hzjImpl : z j ≠ 0 := by
      intro h0; have := hzmImpl j; rw [h0, zero_pow hm.ne'] at this; exact zero_ne_one this
    have hNeInProof : z i / z j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hzjImpl] at h
      exact hij (e.symm.injective (Subtype.ext h))
    have hpowImpl : (z i / z j) ^ m = 1 := by rw [div_pow, hzmImpl i, hzmImpl j, div_one]
    have h1 := normEqOne_34 (z i / z j) m hpmImpl hpowImpl hNeInProof
    have h2 : z i - z j = z j * (z i / z j - 1) := by field_simp
    rw [h2, norm_mul, h1, normEqOne_44 (z j) m hm (hzmImpl j), mul_one]
  have toExtInProof_20 : ∀ i, ‖R.eval₂ (padicAlgCl_11 p) (z i)‖ = ‖B.eval₂ (padicAlgCl_11 p) ζ‖ := by
    intro i
    rw [integerInProof_17, logHeightLeFinrank, logHeightLeFinrank]
    exact polynomialIdentity_157 ζ (z i) (hMinpolyIdentity_15 i) _
  have hcoefImpl : ∀ j : Fin d, ‖padicAlgCl_11 p (R.coeff j)‖ ≤ ‖B.eval₂ (padicAlgCl_11 p) ζ‖ := by
    refine normBoundInProof_256 z hz1Impl hzzImpl (fun j => padicAlgCl_11 p (R.coeff j)) _ (norm_nonneg _) ?_
    intro i
    rw [← toExtInProof_20 i, Polynomial.eval₂_eq_sum_range' _ hDegreeLeMul,
      ← Fin.sum_univ_eq_sum_range (fun k => padicAlgCl_11 p (R.coeff k) * z i ^ k) d]
  have hdvd : Polynomial.C (p : ℤ_[p]) ∣ R := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    rcases lt_or_ge k d with hk | hk
    · have h := (hcoefImpl ⟨k, hk⟩).trans_lt hB
      rw [normIdentity_98] at h
      exact (PadicInt.norm_lt_one_iff_dvd _).mp h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hDegreeLeMul.trans_le hk)]
      exact dvd_zero _
  obtain ⟨C, hC⟩ := hdvd
  refine ⟨C, ?_⟩
  rw [integerInProof_17, hC, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast]

theorem normEqPadicAlgCl {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hpmImpl : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) :
    ∀ r ∈ subringPadicAlgCl p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hpmImpl (dvd_zero p))
  have hle : ∀ B : Polynomial ℤ_[p], ‖B.eval₂ (padicAlgCl_11 p) ζ‖ ≤ 1 := by
    intro B
    rw [Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, normEqOne_44 ζ m hm hζ, one_pow, mul_one, normIdentity_98]
    exact PadicInt.norm_le_one _
  have hp0 := padicAlgClPos_2 p
  have key : ∀ N : ℕ, ∀ B : Polynomial ℤ_[p],
      ‖(p : PadicAlgCl p)‖ ^ N < ‖B.eval₂ (padicAlgCl_11 p) ζ‖ →
        ∃ k : ℕ, ‖B.eval₂ (padicAlgCl_11 p) ζ‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
    intro N
    induction N with
    | zero =>
      intro B h
      rw [pow_zero] at h
      exact absurd (hle B) (not_le.mpr h)
    | succ N ih =>
      intro B h
      rcases (hle B).lt_or_eq with hlt | heq
      · obtain ⟨C, hC⟩ := evalEqPadicAlgCl ζ m hpmImpl hζ B hlt
        have hC' : ‖(p : PadicAlgCl p)‖ ^ N < ‖C.eval₂ (padicAlgCl_11 p) ζ‖ := by
          rw [hC, norm_mul, pow_succ, mul_comm] at h
          exact lt_of_mul_lt_mul_left h hp0.le
        obtain ⟨k, hk⟩ := ih C hC'
        exact ⟨k + 1, by rw [hC, norm_mul, hk, pow_succ, mul_comm]⟩
      · exact ⟨0, by rw [heq, pow_zero]⟩
  intro r hr hr0
  obtain ⟨B, rfl⟩ := polynomialEqEval_24 ζ r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr0) (padicAlgClLtOne_4 p)
  exact key N B hN

theorem normEqPadicAlgCl_2 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      (∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ subringPadicAlgCl p ζ, ‖x - r‖ < 1) ∧
      ∀ r ∈ subringPadicAlgCl p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  obtain ⟨ζ, hFMembership, m, hm, hpmImpl, hPowEqOne, hres⟩ := normStrictBound_17 p F
  refine ⟨ζ, hFMembership, m, hm, hpmImpl, hPowEqOne, fun x hx hx1 => ?_, normEqPadicAlgCl ζ m hpmImpl hPowEqOne⟩
  rcases hres x hx hx1 with h | ⟨j, hj⟩
  · exact ⟨0, (subringPadicAlgCl p ζ).zero_mem, by rwa [sub_zero]⟩
  · exact ⟨ζ ^ j, (subringPadicAlgCl p ζ).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) j, hj⟩

theorem padicAlgClLtOne_6 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem rMemF (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) : ∀ r ∈ subringPadicAlgCl p ζ, r ∈ F := by
  intro r hr
  have h : subringPadicAlgCl p ζ ≤ F.toSubalgebra.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, -, rfl⟩)
    · exact hζ
    · exact F.algebraMap_mem b
  exact h hr

theorem algebraMapIdentity_498 (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hPowEqOne : ζ ^ m = 1) : ∀ r ∈ subringPadicAlgCl p ζ, ∃ c : Fin m → ℤ_[p],
      r = ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) := by
  let f : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  have hle : subringPadicAlgCl p ζ ≤ (Polynomial.eval₂RingHom f ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · refine ⟨Polynomial.C ⟨b, hb⟩, ?_⟩
      exact (Polynomial.eval₂_C _ _).trans rfl
  intro r hr
  obtain ⟨P, rfl⟩ := hle hr
  have hmo : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).Monic :=
    Polynomial.monic_X_pow_sub_one hm.ne'
  have hnd : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdegImpl : (P %ₘ (Polynomial.X ^ m - 1)).natDegree < m := by
    have h1 := Polynomial.natDegree_modByMonic_lt P hmo (by
      intro h
      rw [h, Polynomial.natDegree_one] at hnd
      omega)
    rwa [hnd] at h1
  refine ⟨fun i => (P %ₘ (Polynomial.X ^ m - 1)).coeff i, ?_⟩
  have hP := Polynomial.modByMonic_add_div P (Polynomial.X ^ m - 1)
  have hz : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).eval₂ f ζ = 0 := by simp [hPowEqOne]
  have logHeightLeFinrank : Polynomial.eval₂ f ζ P = Polynomial.eval₂ f ζ (P %ₘ (Polynomial.X ^ m - 1)) := by
    conv_lhs => rw [← hP]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hz, zero_mul, add_zero]
  rw [Polynomial.coe_eval₂RingHom, logHeightLeFinrank, Polynomial.eval₂_eq_sum_range' f hdegImpl, Finset.sum_range]
  rfl

theorem algebraMapMembership_28 (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ)
    (c : Fin m → ℤ_[p]) :
    ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) ∈ subringPadicAlgCl p ζ := by
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, (c i).2, rfl⟩)
  · exact Subring.subset_closure (Set.mem_insert _ _)

theorem sumLtC_2 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → PadicAlgCl p) (c : ℝ)
    (hc : 0 < c) : (∀ k ∈ s, ‖f k‖ < c) → ‖∑ k ∈ s, f k‖ < c := by
  refine Finset.induction_on s (fun _ => by simpa using hc) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
    (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem rEqZero_15 (p : ℕ) [Fact p.Prime] (π ζ : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (hNormEqPadicAlgCl : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖)
    (hValueEqZero_16 : ∀ r ∈ subringPadicAlgCl p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k)
    (R : Polynomial (PadicAlgCl p)) (hR : ∀ k, R.coeff k ∈ subringPadicAlgCl p ζ) (hdegImpl : R.natDegree < e)
    (h0 : R.eval π = 0) : R = 0 := by
  by_contra hNeInProof
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := padicAlgClLtOne_6 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hNormEqPadicAlgCl
    exact hpp.ne hNormEqPadicAlgCl
  have hValuationEqZeroLtIff_5 : 0 < ‖π‖ := norm_pos_iff.mpr hValueNeZero
  have primrecSuccPolynomial : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (hNormEqPadicAlgCl ▸ hpn)
  have hexpImpl : ∀ k, R.coeff k ≠ 0 → ∃ a : ℕ, ‖R.coeff k * π ^ k‖ = ‖π‖ ^ (e * a + k) := by
    intro k hk
    obtain ⟨a, ha⟩ := hValueEqZero_16 _ (hR k) hk
    exact ⟨a, by rw [norm_mul, norm_pow, ha, ← hNormEqPadicAlgCl, ← pow_mul, ← pow_add]⟩
  have hsum := Polynomial.eval_eq_sum_range' hdegImpl π
  have hS : ((Finset.range e).filter (fun k => R.coeff k ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra h
      exact hNeInProof (AddMonoidAlgebra.ext (DFunLike.ext _ _ fun n =>
        by_contra fun hn => h ⟨n, by rwa [Polynomial.coeff_zero] at hn⟩))
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero hk).trans_lt hdegImpl), hk⟩⟩
  obtain ⟨mvPolynomialInProof, hMvPolynomialExistsMaxImage, hmax⟩ := Finset.exists_max_image _ (fun k => ‖R.coeff k * π ^ k‖) hS
  obtain ⟨hMemFilter_4, hk0Impl⟩ := Finset.mem_filter.mp hMvPolynomialExistsMaxImage
  have hpos : 0 < ‖R.coeff mvPolynomialInProof * π ^ mvPolynomialInProof‖ :=
    norm_pos_iff.mpr (mul_ne_zero hk0Impl (pow_ne_zero _ hValueNeZero))
  have hlt : ∀ k ∈ (Finset.range e).erase mvPolynomialInProof, ‖R.coeff k * π ^ k‖ < ‖R.coeff mvPolynomialInProof * π ^ mvPolynomialInProof‖ := by
    intro k hk
    obtain ⟨hImPosIdentity, castHomIdentity⟩ := Finset.mem_erase.mp hk
    by_cases hc : R.coeff k = 0
    · rw [hc, zero_mul, norm_zero]
      exact hpos
    · have hle := hmax k (Finset.mem_filter.mpr ⟨castHomIdentity, hc⟩)
      refine lt_of_le_of_ne hle fun heq => hImPosIdentity ?_
      obtain ⟨a, ha⟩ := hexpImpl k hc
      obtain ⟨b, hb⟩ := hexpImpl mvPolynomialInProof hk0Impl
      rw [ha, hb] at heq
      have h2 : e * a + k = e * b + mvPolynomialInProof := pow_right_injective₀ hValuationEqZeroLtIff_5 primrecSuccPolynomial.ne heq
      have h3 : (e * a + k) % e = (e * b + mvPolynomialInProof) % e := by rw [h2]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp castHomIdentity),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hMemFilter_4)] at h3
      exact h3
  have hrestImpl := sumLtC_2 p _ (fun k => R.coeff k * π ^ k) _ hpos hlt
  rw [hsum, ← Finset.add_sum_erase _ _ hMemFilter_4] at h0
  have h4 := eq_neg_of_add_eq_zero_left h0
  rw [h4, norm_neg] at hrestImpl
  exact lt_irrefl _ hrestImpl

theorem coeffEqSum_4 (p : ℕ) [Fact p.Prime] (ζ π : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (s : Fin e → PadicAlgCl p) (hs : ∀ k, s k ∈ subringPadicAlgCl p ζ) :
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ subringPadicAlgCl p ζ) ∧ U.natDegree < e ∧
      U.eval π = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  refine ⟨∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ), fun n => ?_, ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Subring.sum_mem _ fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    exacts [hs k, zero_mem _]
  · by_cases h0 : (∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ)) = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact he
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.degree_sum_fin_lt s)
  · simp [Polynomial.eval_finsetSum]

theorem padicAlgClEqSum (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (hNormEqPadicAlgCl : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (hvalImpl : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (hPowEqOne : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ subringPadicAlgCl p ζ, ‖x - r‖ < 1) :
    ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ s : Fin e → PadicAlgCl p, (∀ k, s k ∈ subringPadicAlgCl p ζ) ∧
      x = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := padicAlgClLtOne_6 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hNormEqPadicAlgCl
    exact hpp.ne hNormEqPadicAlgCl
  have hValuationEqZeroLtIff_5 : 0 < ‖π‖ := norm_pos_iff.mpr hValueNeZero
  have primrecSuccPolynomial : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (hNormEqPadicAlgCl ▸ hpn)
  have hPadicAlgCl_6 := rMemF p F ζ hζ
  have hlift : ∀ z ∈ F, ‖z‖ ≤ 1 → ∃ r ∈ subringPadicAlgCl p ζ, ∃ w ∈ F, ‖w‖ ≤ 1 ∧ z = r + π * w := by
    intro z hz hz1Impl
    obtain ⟨r, hr, hzr⟩ := hres z hz hz1Impl
    have hHcoordEachIdentity : z - r ∈ F := sub_mem hz (hPadicAlgCl_6 r hr)
    by_cases hd : z - r = 0
    · exact ⟨r, hr, 0, zero_mem F, by simp, by linear_combination hd⟩
    obtain ⟨n, hn⟩ := hvalImpl _ hHcoordEachIdentity hd
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases k with _ | j
      · rw [hn] at hzr
        simp at hzr
      · refine ⟨r, hr, (z - r) / π, div_mem hHcoordEachIdentity hπ, ?_, ?_⟩
        · rw [norm_div, hn, zpow_natCast, pow_succ, mul_div_assoc, div_self hValuationEqZeroLtIff_5.ne', mul_one]
          exact pow_le_one₀ (norm_nonneg _) primrecSuccPolynomial.le
        · rw [mul_div_cancel₀ _ hValueNeZero]
          ring
    · exfalso
      rw [hn, zpow_neg, zpow_natCast] at hzr
      exact absurd hzr (not_lt.mpr ((one_le_inv₀ (pow_pos hValuationEqZeroLtIff_5 k)).mpr
        (pow_le_one₀ (norm_nonneg _) primrecSuccPolynomial.le)))
  have hexpImpl : ∀ j : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ subringPadicAlgCl p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range j, r k * π ^ k + π ^ j * z := by
    intro j
    induction j with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ j ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, hz1Impl, hxz⟩ := ih x hx hx1
      obtain ⟨tendstoGtAtTop, hr0, w, hw, hw1, hzw⟩ := hlift z hz hz1Impl
      refine ⟨fun k => if k = j then tendstoGtAtTop else r k, fun k => ?_, w, hw, hw1, ?_⟩
      · dsimp only
        split_ifs
        exacts [hr0, hr k]
      · have hs : ∑ k ∈ Finset.range j, (if k = j then tendstoGtAtTop else r k) * π ^ k =
            ∑ k ∈ Finset.range j, r k * π ^ k :=
          Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_range.mp hk).ne]
        beta_reduce
        rw [Finset.sum_range_succ, ite_eq_left rfl, hs, hxz, hzw]
        ring
  have hPadicAlgClEqDivMem : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have hPadicAlgClIdentity_2 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, hNormEqPadicAlgCl, div_self hpp.ne']
  have hbase : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ subringPadicAlgCl p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range e, r k * π ^ k + p * z := by
    intro x hx hx1
    obtain ⟨r, hr, z, hz, hz1Impl, hxz⟩ := hexpImpl e x hx hx1
    refine ⟨r, hr, π ^ e / p * z, mul_mem hPadicAlgClEqDivMem hz, ?_, ?_⟩
    · rw [norm_mul, hPadicAlgClIdentity_2, one_mul]
      exact hz1Impl
    · rw [hxz]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ hp0]
  have hN : ∀ N : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ subringPadicAlgCl p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧
        x = ∑ k ∈ Finset.range e, r k * π ^ k + (p : PadicAlgCl p) ^ N * z := by
    intro N
    induction N with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ N ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, hz1Impl, hxz⟩ := ih x hx hx1
      obtain ⟨r', hr', z', hz', hz1', hzzImpl⟩ := hbase z hz hz1Impl
      refine ⟨fun k => r k + (p : PadicAlgCl p) ^ N * r' k,
        fun k => add_mem (hr k) (mul_mem (pow_mem (natCast_mem _ p) N) (hr' k)),
        z', hz', hz1', ?_⟩
      have hs : ∑ k ∈ Finset.range e, (r k + (p : PadicAlgCl p) ^ N * r' k) * π ^ k =
          ∑ k ∈ Finset.range e, r k * π ^ k +
            (p : PadicAlgCl p) ^ N * ∑ k ∈ Finset.range e, r' k * π ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      beta_reduce
      rw [hs, hxz, hzzImpl]
      ring
  let g : (Fin e → Fin m → ℤ_[p]) → PadicAlgCl p := fun c => ∑ k : Fin e,
    (∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ)) * π ^ (k : ℕ)
  have hcont : Continuous g := by
    have hf : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      (hf.comp ((continuous_apply i).comp (continuous_apply k))).mul continuous_const).mul
        continuous_const
  have hclosed : IsClosed (Set.range g) := (isCompact_range hcont).isClosed
  intro x hx hx1
  have hmem : x ∈ closure (Set.range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hMulNonnegIdentity_2⟩ := exists_pow_lt_of_lt_one hε hpn
    obtain ⟨r, hr, z, hz, hz1Impl, hxz⟩ := hN N x hx hx1
    choose c hc using fun k : Fin e => algebraMapIdentity_498 p ζ m hm hPowEqOne (r k) (hr k)
    refine ⟨g c, ⟨c, rfl⟩, ?_⟩
    have hgcImpl : g c = ∑ k ∈ Finset.range e, r k * π ^ k := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc k]
    rw [dist_eq_norm, hgcImpl, hxz, add_sub_cancel_left, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) hz1Impl) hMulNonnegIdentity_2
  rw [hclosed.closure_eq] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨fun k => ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ),
    fun k => algebraMapMembership_28 p ζ m (c k), rfl⟩

theorem existsPolynomialPadicAlgCl (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (hNormEqPadicAlgCl : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (hvalImpl : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (hpmImpl : ¬ p ∣ m) (hPowEqOne : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ subringPadicAlgCl p ζ, ‖x - r‖ < 1)
    (hValueEqZero_16 : ∀ r ∈ subringPadicAlgCl p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k) :
    ∃ u : Polynomial (PadicAlgCl p), Frame p F e m ζ π u := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hrep := padicAlgClEqSum p F π hπ e he hNormEqPadicAlgCl hvalImpl ζ hζ m hm hPowEqOne hres
  have hPadicAlgClEqDivMem : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have hPadicAlgClIdentity_2 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, hNormEqPadicAlgCl, div_self hpp.ne']
  obtain ⟨s, hs, hysImpl⟩ := hrep _ hPadicAlgClEqDivMem hPadicAlgClIdentity_2.le
  obtain ⟨u, hu, hud, maxInProof_112⟩ := coeffEqSum_4 p ζ π e he s hs
  have hVMembership_2 : π ^ e = (p : PadicAlgCl p) * u.eval π := by
    rw [maxInProof_112, ← hysImpl]
    exact (mul_div_cancel₀ _ hp0).symm
  refine ⟨u, he, hm, hpmImpl, hPowEqOne, hζ, hπ, hu, hud, hVMembership_2, by rw [maxInProof_112, ← hysImpl, hPadicAlgClIdentity_2], ?_, ?_, hvalImpl⟩
  · intro x hx hx1
    obtain ⟨s', hs', hx'⟩ := hrep x hx hx1
    obtain ⟨U, hU, -, hUe⟩ := coeffEqSum_4 p ζ π e he s' hs'
    exact ⟨U, hU, hx'.trans hUe.symm⟩
  · intro G hG hG0Impl
    obtain ⟨f, hfdefImpl⟩ : ∃ f : Polynomial (PadicAlgCl p),
        f = Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u := ⟨_, rfl⟩
    rw [← hfdefImpl]
    have hfe : f.eval π = 0 := by
      rw [hfdefImpl]
      simp [hVMembership_2]
    have hcs : ∀ P : Polynomial (PadicAlgCl p), (∀ k, P.coeff k ∈ subringPadicAlgCl p ζ) →
        (↑P.coeffs : Set (PadicAlgCl p)) ⊆ subringPadicAlgCl p ζ := by
      intro P hP c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hP n
    have hAlgebraMapEqAeval_2 : ∀ k, f.coeff k ∈ subringPadicAlgCl p ζ := by
      intro k
      rw [hfdefImpl, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
      refine sub_mem ?_ (mul_mem (natCast_mem _ p) (hu k))
      split_ifs
      exacts [one_mem _, zero_mem _]
    have hNatDegreeIdentity_41 : f.natDegree = e := by
      rw [hfdefImpl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hud
    have hfm : f.Monic := by
      show f.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, hNatDegreeIdentity_41, hfdefImpl, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hud, mul_zero, sub_zero]
    have continuousOnIoo := hcs f hAlgebraMapEqAeval_2
    have hPadicAlgCl_11 := hcs G hG
    have hToSubringEqPolynomial : (f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo).Monic := (Polynomial.monic_toSubring _ _ _).mpr hfm
    have hdec := Polynomial.modByMonic_add_div (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11)
      (f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo)
    have hmapImpl := congrArg (Polynomial.map (subringPadicAlgCl p ζ).subtype) hdec
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_toSubring,
      Polynomial.map_toSubring] at hmapImpl
    have houseCoeff : ∀ k, (Polynomial.map (subringPadicAlgCl p ζ).subtype
        (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11 %ₘ f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo)).coeff k ∈ subringPadicAlgCl p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    have hInsertNotMem : (Polynomial.map (subringPadicAlgCl p ζ).subtype
        (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11 %ₘ f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo)).natDegree < e := by
      rw [Polynomial.natDegree_map_eq_of_injective (subringPadicAlgCl p ζ).subtype_injective]
      have h1 := Polynomial.natDegree_modByMonic_lt (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11) hToSubringEqPolynomial (by
        intro h
        have h2 := congrArg Polynomial.natDegree h
        rw [Polynomial.natDegree_toSubring, hNatDegreeIdentity_41, Polynomial.natDegree_one] at h2
        omega)
      rwa [Polynomial.natDegree_toSubring, hNatDegreeIdentity_41] at h1
    have hSc : ∀ k, (Polynomial.map (subringPadicAlgCl p ζ).subtype
        (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11 /ₘ f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo)).coeff k ∈ subringPadicAlgCl p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    generalize Polynomial.map (subringPadicAlgCl p ζ).subtype
      (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11 %ₘ f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo) = R at hmapImpl houseCoeff hInsertNotMem
    generalize Polynomial.map (subringPadicAlgCl p ζ).subtype
      (G.toSubring (subringPadicAlgCl p ζ) hPadicAlgCl_11 /ₘ f.toSubring (subringPadicAlgCl p ζ) continuousOnIoo) = S at hmapImpl hSc
    have hR0Impl : R.eval π = 0 := by
      have h5 := congrArg (Polynomial.eval π) hmapImpl
      rw [Polynomial.eval_add, Polynomial.eval_mul, hfe, zero_mul, add_zero, hG0Impl] at h5
      exact h5
    have hR := rEqZero_15 p π ζ e he hNormEqPadicAlgCl hValueEqZero_16 R houseCoeff hInsertNotMem hR0Impl
    refine ⟨S, hSc, ?_⟩
    rw [← hmapImpl, hR, zero_add]

theorem normLeOneInProof_23 {p : ℕ} [Fact p.Prime] {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m)
    (hPowEqOne : ζ ^ m = 1) : ∀ r ∈ subringPadicAlgCl p ζ, ‖r‖ ≤ 1 := by
  have hζ : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hPowEqOne, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  intro r hr
  unfold subringPadicAlgCl at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨b, hb, rfl⟩
    · exact hζ.le
    · rw [norm_algebraMap']
      exact hb
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy =>
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem evalLeNorm_3 {p : ℕ} [Fact p.Prime] (P : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hP : ∀ k, ‖P.coeff k‖ ≤ 1) (hSumMemRange : ∀ k < n, P.coeff k = 0) (x : PadicAlgCl p)
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ ‖x‖ ^ n := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (norm_nonneg _) _) ?_
  intro k _
  by_cases hk : k < n
  · rw [hSumMemRange k hk, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ k := one_mul _
      _ ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx (not_lt.1 hk)

theorem polynomialLePadicAlgCl_2 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (G H : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hG : ∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) (hH : ∀ k, H.coeff k ∈ subringPadicAlgCl p ζ)
    (hPolynomialDvdG : Polynomial.X ^ n ∣ G) (hHn : Polynomial.X ^ n ∣ H) (hGH : G.eval π = H.eval π) :
    ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
      ‖(p : PadicAlgCl p)‖ *
        ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n := by
  obtain ⟨he, hm, -, hPowEqOne, -, -, hu, -, hNormEqPadicAlgCl, hu1, -, hdivImpl, -⟩ := hF
  have hR := normLeOneInProof_23 hm hPowEqOne
  have hDrestrict : ∀ k, (G - H).coeff k ∈ subringPadicAlgCl p ζ := fun k => by
    rw [Polynomial.coeff_sub]
    exact Subring.sub_mem _ (hG k) (hH k)
  have hD0 : (G - H).eval π = 0 := by rw [Polynomial.eval_sub, hGH, sub_self]
  obtain ⟨S, hS, hDS⟩ := hdivImpl (G - H) hDrestrict hD0
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have primrecSuccPolynomial : ‖π‖ < 1 := by
    have h : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hNormEqPadicAlgCl, norm_mul, hu1, mul_one]
    by_contra hc
    have := one_le_pow₀ (n := e) (not_lt.1 hc)
    rw [h] at this
    exact absurd hp1 (not_lt.2 this)
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hXE : ¬ Polynomial.X ∣ (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul]
    simp only [he.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    intro h
    have hc0 : u.coeff 0 = 0 := (mul_eq_zero.1 h).resolve_left hp0
    have hle := evalLeNorm_3 u 1 (fun k => hR _ (hu k))
      (fun k hk => by rw [Nat.lt_one_iff.1 hk]; exact hc0) π primrecSuccPolynomial.le
    rw [hu1, pow_one] at hle
    exact absurd primrecSuccPolynomial (not_lt.2 hle)
  have hXD : Polynomial.X ^ n ∣ G - H := dvd_sub hPolynomialDvdG hHn
  rw [hDS] at hXD
  have hBallMembership_5 : Polynomial.X ^ n ∣ S :=
    Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X n hXE hXD
  have hSLeMul : ‖S.eval π‖ ≤ ‖π‖ ^ n :=
    evalLeNorm_3 S n (fun k => hR _ (hS k)) (Polynomial.X_pow_dvd_iff.1 hBallMembership_5) π primrecSuccPolynomial.le
  have hE0 : (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u).eval π = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hNormEqPadicAlgCl, sub_self]
  have hPowEqPowSucc_13 : π * π ^ (e - 1) = π ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have h3 : π * (Polynomial.derivative u).eval π / u.eval π * u.eval π =
      π * (Polynomial.derivative u).eval π := div_mul_cancel₀ _ hu0
  have key : π * (Polynomial.derivative
      (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u)).eval π =
      (p : PadicAlgCl p) * u.eval π *
        ((e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (e : PadicAlgCl p) * hPowEqPowSucc_13 + (e : PadicAlgCl p) * hNormEqPadicAlgCl +
      (p : PadicAlgCl p) * h3
  have hlhs : π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π =
      π * (Polynomial.derivative (G - H)).eval π := by
    rw [Polynomial.derivative_sub, Polynomial.eval_sub, mul_sub]
  rw [hlhs, hDS, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, hE0, zero_mul, add_zero, ← mul_assoc, key, norm_mul, norm_mul,
    norm_mul, hu1, mul_one]
  exact mul_le_mul_of_nonneg_left hSLeMul (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem coeffMemS_5 {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f * g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun i _ => S.mul_mem (hf _) (hg _)

theorem coeffMemS_4 {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f + g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem polynomialMemS_3 {R : Type*} [CommRing R] (S : Subring R) (j : ℕ) :
    ∀ k, (Polynomial.X ^ j : Polynomial R).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem polynomialMemS_2 {R : Type*} [CommRing R] (S : Subring R) (a : R) (ha : a ∈ S) :
    ∀ k, (Polynomial.C a).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact S.zero_mem

theorem padicAlgClPos_3 (p : ℕ) [Fact p.Prime] :
    0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [h]
  refine ⟨norm_pos_iff.mpr ?_, Padic.norm_p_lt_one⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem padicAlgClDistinct (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, -, -, -, -, -, -, -, hNormEqPadicAlgCl, hu1, -⟩ := hF
  obtain ⟨hp0, hp1⟩ := padicAlgClPos_3 p
  have hn : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, hNormEqPadicAlgCl, norm_mul, hu1, mul_one]
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hn
    exact hp0.ne hn
  refine ⟨hValueNeZero, norm_pos_iff.mpr hValueNeZero, ?_, hn⟩
  by_contra hc
  have := one_le_pow₀ (n := e) (not_lt.mp hc)
  linarith

theorem iLeJ_3 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {i j : ℕ} (h : r ^ j ≤ r ^ i) :
    i ≤ j :=
  (pow_le_pow_iff_right_of_lt_one₀ h0 h1).mp h

theorem powLeOne_29 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (c : ℝ) : ∃ N : ℕ, c * r ^ N ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0:ℝ) < |c| + 1)) h1
  refine ⟨N, ?_⟩
  have hc : c ≤ |c| := le_abs_self c
  have hrN : 0 ≤ r ^ N := by positivity
  calc c * r ^ N ≤ |c| * r ^ N := mul_le_mul_of_nonneg_right hc hrN
    _ ≤ (|c| + 1) * (|c| + 1)⁻¹ := by
        apply mul_le_mul (by linarith) hN.le hrN (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem padicAlgClNeZero_2 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π ≠ 0 := by
  obtain ⟨hValueNeZero, -, -, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  obtain ⟨he, -, -, -, -, -, hu, hdegImpl, hNormEqPadicAlgCl, hu1, -, hmul, -⟩ := hF
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  intro hγ
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set E : Polynomial (PadicAlgCl p) :=
    Polynomial.X ^ (k + 1) - Polynomial.C (p : PadicAlgCl p) * u with hE
  have hFinrankEqBy_6 : E.natDegree = k + 1 := by
    rw [hE, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hdegImpl
  have hEcImpl : ∀ j, E.coeff j ∈ subringPadicAlgCl p ζ := by
    intro j
    rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (subringPadicAlgCl p ζ).sub_mem (polynomialMemS_3 (subringPadicAlgCl p ζ) (k + 1) j)
      ((subringPadicAlgCl p ζ).mul_mem (natCast_mem _ p) (hu j))
  have hDrestrict : ∀ j, (Polynomial.derivative E).coeff j ∈ subringPadicAlgCl p ζ := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (subringPadicAlgCl p ζ).mul_mem (hEcImpl _) ((subringPadicAlgCl p ζ).add_mem (natCast_mem _ j) (subringPadicAlgCl p ζ).one_mem)
  have hPolynomialIdentity_15 : π * (Polynomial.derivative E).eval π = 0 := by
    have h1 : π * (Polynomial.derivative E).eval π =
        (k + 1 : PadicAlgCl p) * π ^ (k + 1) - p * π * (Polynomial.derivative u).eval π := by
      rw [hE, Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ,
        Polynomial.derivative_C_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [h1]
    have h2 : (p : PadicAlgCl p) = π ^ (k + 1) / u.eval π := by
      rw [hNormEqPadicAlgCl]; field_simp
    rw [h2]
    have h3 : ((↑(k + 1) : ℕ) : PadicAlgCl p) = π * (Polynomial.derivative u).eval π / u.eval π :=
      sub_eq_zero.mp hγ
    push_cast at h3
    rw [h3]
    field_simp
    ring
  have hDe : (Polynomial.derivative E).eval π = 0 := by
    rcases mul_eq_zero.mp hPolynomialIdentity_15 with h | h
    · exact absurd h hValueNeZero
    · exact h
  obtain ⟨S, -, hS⟩ := hmul _ hDrestrict hDe
  have hD0 : Polynomial.derivative E ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => AddMonoidAlgebra.coeff q k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have naturalInProof_42 : E.coeff (k + 1) = 1 := by
      rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdegImpl, mul_zero, sub_zero]
    rw [naturalInProof_42, one_mul] at hc
    exact (Nat.cast_add_one_ne_zero k) hc
  have hE0 : E ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hFinrankEqBy_6
    omega
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hD0 hS
  have hlt := Polynomial.natDegree_derivative_lt (p := E) (by omega)
  rw [hS, Polynomial.natDegree_mul hE0 hS0] at hlt
  omega

theorem coeffEqEval_12 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 := by
  obtain ⟨hValueNeZero, hValuationEqZeroLtIff_5, -, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  obtain ⟨-, -, -, -, -, hIdealIdentity_10, -, -, -, -, hexpImpl, -, hvalImpl⟩ := hF
  obtain ⟨n, hn⟩ := hvalImpl x hx hx0
  have iooCarrier_4 : π ^ n ∈ F := by
    rcases n with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem hIdealIdentity_10 k
    · rw [zpow_negSucc]
      exact inv_mem (pow_mem hIdealIdentity_10 _)
  have hz0Impl : π ^ n ≠ 0 := zpow_ne_zero n hValueNeZero
  have hy : ‖x / π ^ n‖ = 1 := by
    rw [norm_div, norm_zpow, hn, div_self (zpow_ne_zero n hValuationEqZeroLtIff_5.ne')]
  obtain ⟨U, hU, hUe⟩ := hexpImpl (x / π ^ n) (div_mem hx iooCarrier_4) hy.le
  refine ⟨(n, U), hU, ?_, ?_⟩
  · show x = π ^ n * U.eval π
    rw [← hUe, mul_div_cancel₀ _ hz0Impl]
  · show ‖U.eval π‖ = 1
    rw [← hUe, hy]

theorem coeffEqPolynomial_5 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (_hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) (N : ℕ) (hN : ‖x‖ * ‖π‖ ^ N ≤ 1) :
    ∃ P : Polynomial (PadicAlgCl p), ∃ j : ℕ, (∀ k, P.coeff k ∈ subringPadicAlgCl p ζ) ∧
      Polynomial.X ^ j ∣ P ∧ P.eval π = π ^ N * x ∧ ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N ∧
      π * (Polynomial.derivative P).eval π = π ^ N * x * ((N : PadicAlgCl p) + γ * l x) := by
  obtain ⟨hValueNeZero, hValuationEqZeroLtIff_5, primrecSuccPolynomial, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  obtain ⟨⟨n, U⟩, hU, hxU, extInProof, hLogLeLx⟩ := hl x hx hx0
  simp only at hU hxU extInProof hLogLeLx
  have hU0Impl : U.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at extInProof
    exact zero_ne_one extInProof
  have hxn : ‖x‖ = ‖π‖ ^ n := by rw [hxU, norm_mul, norm_zpow, extInProof, mul_one]
  have hnN : 0 ≤ n + N := by
    have h1 : ‖π‖ ^ (n + N) ≤ ‖π‖ ^ (0 : ℤ) := by
      rw [zpow_add₀ hValuationEqZeroLtIff_5.ne', zpow_natCast, ← hxn, zpow_zero]
      exact hN
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hValuationEqZeroLtIff_5 primrecSuccPolynomial).mp h1
  set j := (n + N).toNat with hj
  have iooCarrier_5 : (j : ℤ) = n + N := Int.toNat_of_nonneg hnN
  have hpj : π ^ j = π ^ N * π ^ n := by
    rw [← zpow_natCast, iooCarrier_5, zpow_add₀ hValueNeZero, zpow_natCast, mul_comm]
  have hNormIdentity_58 : ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N := by
    rw [← norm_pow, hpj, norm_mul, norm_pow, norm_zpow, hxn, mul_comm]
  have hJLeK : (j : PadicAlgCl p) = (N : PadicAlgCl p) + (n : PadicAlgCl p) := by
    have : ((j : ℤ) : PadicAlgCl p) = ((n + N : ℤ) : PadicAlgCl p) := by rw [iooCarrier_5]
    push_cast at this
    rw [this, add_comm]
  refine ⟨Polynomial.X ^ j * U, j, coeffMemS_5 _ _ _ (polynomialMemS_3 _ j) hU,
    dvd_mul_right _ _, ?_, hNormIdentity_58, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpj, hxU]
    ring
  · have hD : π * (Polynomial.derivative (Polynomial.X ^ j * U)).eval π =
        (j : PadicAlgCl p) * π ^ j * U.eval π + π ^ j * (π * (Polynomial.derivative U).eval π) := by
      rw [Polynomial.derivative_mul]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]
        simp
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hi, Polynomial.derivative_X_pow_succ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        ring
    rw [hD, hLogLeLx, hJLeK, hxU, hpj]
    field_simp
    ring

theorem polynomialLePadicAlgCl (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (x : PadicAlgCl p) (hx : x ∈ F) (G : Polynomial (PadicAlgCl p)) (N K : ℕ)
    (hG : ∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) (hGK : Polynomial.X ^ K ∣ G) (logSc : G.eval π = π ^ N * x)
    (hxK : ‖x‖ * ‖π‖ ^ N ≤ ‖π‖ ^ K) :
    ‖π * (Polynomial.derivative G).eval π - π ^ N * x * ((N : PadicAlgCl p) + γ * l x)‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ K := by
  obtain ⟨-, hValuationEqZeroLtIff_5, primrecSuccPolynomial, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  by_cases hx0 : x = 0
  · subst hx0
    have h := polynomialPadicAlgCl_2 G 0 K hG (fun k => by simp [(subringPadicAlgCl p ζ).zero_mem]) hGK (dvd_zero _)
      (by rw [logSc]; simp)
    simpa using h
  · obtain ⟨P, j, hP, hPj, hPe, hjn, hdInProof⟩ := coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl x hx hx0 N
      (hxK.trans (pow_le_one₀ hValuationEqZeroLtIff_5.le primrecSuccPolynomial.le))
    have hKj : K ≤ j := iLeJ_3 hValuationEqZeroLtIff_5 primrecSuccPolynomial (by rw [hjn]; exact hxK)
    have h := polynomialPadicAlgCl_2 G P K hG hP hGK ((pow_dvd_pow _ hKj).trans hPj) (by rw [logSc, hPe])
    rw [hdInProof] at h
    exact h

theorem normLePadicAlgCl_8 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) (ha0 : a ≠ 0)
    (hb0Impl : b ≠ 0) : ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨hValueNeZero, hValuationEqZeroLtIff_5, primrecSuccPolynomial, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  obtain ⟨N, hN⟩ := powLeOne_29 hValuationEqZeroLtIff_5 primrecSuccPolynomial (max ‖a‖ ‖b‖)
  have hNa : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have hMulIdentityEqSqrt : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨Pa, i, hPa, hPadicAlgCl_41, hPadicAlgCl_42, hi, hPadicAlgCl_47⟩ :=
    coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl a ha ha0 N hNa
  obtain ⟨PbImpl, j, hPb, hPadicAlgCl_38, hPadicAlgCl_32, hj, hPadicAlgCl_44⟩ :=
    coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl b hb hb0Impl N hMulIdentityEqSqrt
  have h := polynomialLePadicAlgCl p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 (a * b) (F.mul_mem ha hb) (Pa * PbImpl)
    (N + N) (i + j) (coeffMemS_5 _ _ _ hPa hPb)
    (by rw [pow_add]; exact mul_dvd_mul hPadicAlgCl_41 hPadicAlgCl_38)
    (by rw [Polynomial.eval_mul, hPadicAlgCl_42, hPadicAlgCl_32]; ring)
    (le_of_eq (by rw [pow_add, pow_add, hi, hj, norm_mul]; ring))
  have hD : π * (Polynomial.derivative (Pa * PbImpl)).eval π =
      (π * (Polynomial.derivative Pa).eval π) * PbImpl.eval π +
        Pa.eval π * (π * (Polynomial.derivative PbImpl).eval π) := by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    ring
  have hE : π * (Polynomial.derivative (Pa * PbImpl)).eval π -
      π ^ (N + N) * (a * b) * (((N + N : ℕ) : PadicAlgCl p) + γ * l (a * b)) =
      -(π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)) := by
    rw [hD, hPadicAlgCl_47, hPadicAlgCl_44, hPadicAlgCl_42, hPadicAlgCl_32]
    push_cast
    ring
  rw [hE, norm_neg] at h
  have hM : 0 < ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr ha0
    have := norm_pos_iff.mpr hb0Impl
    have := norm_pos_iff.mpr hValueNonneg_24
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖l (a * b) - l a - l b‖
      = ‖π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ (i + j) := h
    _ = ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := by
        rw [pow_add, pow_add, hi, hj]
        ring

theorem normLePadicAlgCl_15 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) :
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
  obtain ⟨hValueNeZero, hValuationEqZeroLtIff_5, primrecSuccPolynomial, -⟩ := padicAlgClDistinct p F e m ζ π u hF
  have hp0 := (padicAlgClPos_3 p).1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add, zero_mul, sub_zero, sub_self, norm_zero]
    positivity
  by_cases hb0Impl : b = 0
  · subst hb0Impl
    simp only [add_zero, zero_mul, sub_self, norm_zero]
    positivity
  obtain ⟨N, hN⟩ := powLeOne_29 hValuationEqZeroLtIff_5 primrecSuccPolynomial (max ‖a‖ ‖b‖)
  have hNa : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have hMulIdentityEqSqrt : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨Pa, i, hPa, hPadicAlgCl_41, hPadicAlgCl_42, hi, hPadicAlgCl_47⟩ :=
    coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl a ha ha0 N hNa
  obtain ⟨PbImpl, j, hPb, hPadicAlgCl_38, hPadicAlgCl_32, hj, hPadicAlgCl_44⟩ :=
    coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl b hb hb0Impl N hMulIdentityEqSqrt
  have hminImpl : ‖π‖ ^ min i j = max ‖a‖ ‖b‖ * ‖π‖ ^ N := by
    rw [max_mul_of_nonneg _ _ (by positivity), ← hi, ← hj]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_left (pow_le_pow_of_le_one hValuationEqZeroLtIff_5.le primrecSuccPolynomial.le h)]
    · rw [min_eq_right h, max_eq_right (pow_le_pow_of_le_one hValuationEqZeroLtIff_5.le primrecSuccPolynomial.le h)]
  have h := polynomialLePadicAlgCl p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 (a + b) (F.add_mem ha hb) (Pa + PbImpl)
    N (min i j) (coeffMemS_4 _ _ _ hPa hPb)
    (dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans hPadicAlgCl_41)
      ((pow_dvd_pow _ (min_le_right i j)).trans hPadicAlgCl_38))
    (by rw [Polynomial.eval_add, hPadicAlgCl_42, hPadicAlgCl_32]; ring)
    (by
      rw [hminImpl]
      exact mul_le_mul_of_nonneg_right (PadicAlgCl.isNonarchimedean p a b) (by positivity))
  have hE : π * (Polynomial.derivative (Pa + PbImpl)).eval π -
      π ^ N * (a + b) * ((N : PadicAlgCl p) + γ * l (a + b)) =
      -(π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)) := by
    rw [Polynomial.derivative_add, Polynomial.eval_add, mul_add, hPadicAlgCl_47, hPadicAlgCl_44]
    ring
  rw [hE, norm_neg, hminImpl] at h
  have hM : 0 < ‖π‖ ^ N * ‖γ‖ := by
    have := norm_pos_iff.mpr hValueNonneg_24
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ N * ‖γ‖ * ‖(a + b) * l (a + b) - a * l a - b * l b‖
      = ‖π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * (max ‖a‖ ‖b‖ * ‖π‖ ^ N) := h
    _ = ‖π‖ ^ N * ‖γ‖ * (‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) := by ring

theorem normLePadicAlgCl_14 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (hγ : γ = (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) :
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨hValueNeZero, hValuationEqZeroLtIff_5, primrecSuccPolynomial, hNormEqPadicAlgCl⟩ := padicAlgClDistinct p F e m ζ π u hF
  obtain ⟨hp0, hp1⟩ := padicAlgClPos_3 p
  have hF' := hF
  obtain ⟨he, -, -, -, -, -, hu, -, hHFInProof_13, hu1, -⟩ := hF'
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hpne : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.mp hp0
  obtain ⟨P, j, hP, hPj, hPe, hjn, hdInProof⟩ := coeffEqPolynomial_5 p F e m ζ π u hF γ hValueNonneg_24 l hl p
    (IntermediateField.natCast_mem F p) hpne 0 (by rw [pow_zero, mul_one]; exact hp1.le)
  rw [pow_zero, mul_one] at hjn
  rw [pow_zero, one_mul] at hPe hdInProof
  have hej : e ≤ j := iLeJ_3 hValuationEqZeroLtIff_5 primrecSuccPolynomial (by rw [hjn, hNormEqPadicAlgCl])
  have h := polynomialPadicAlgCl_2 (P * u) (Polynomial.X ^ e) e (coeffMemS_5 _ _ _ hP hu)
    (polynomialMemS_3 _ e) (dvd_mul_of_dvd_left ((pow_dvd_pow _ hej).trans hPj) _) dvd_rfl
    (by rw [Polynomial.eval_mul, hPe, Polynomial.eval_pow, Polynomial.eval_X, hHFInProof_13])
  have hXe : π * (Polynomial.derivative (Polynomial.X ^ e)).eval π = e * π ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    ring
  have hE : π * (Polynomial.derivative (P * u)).eval π -
      π * (Polynomial.derivative (Polynomial.X ^ e)).eval π =
      (p : PadicAlgCl p) * u.eval π * γ * (l p - 1) := by
    rw [hXe, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hPe, hHFInProof_13]
    have hD2Impl : π * ((Polynomial.derivative P).eval π * u.eval π) =
        (π * (Polynomial.derivative P).eval π) * u.eval π := by ring
    rw [mul_add, hD2Impl, hdInProof]
    simp only [Nat.cast_zero, zero_add]
    rw [hγ]
    field_simp
    ring
  rw [hE, hNormEqPadicAlgCl] at h
  have hM : 0 < ‖(p : PadicAlgCl p)‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr hValueNonneg_24
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖l p - 1‖
      = ‖(p : PadicAlgCl p) * u.eval π * γ * (l p - 1)‖ := by
        simp only [norm_mul, hu1, mul_one]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := h

theorem algebraMapLePadicAlgCl (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (hValueNonneg_24 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) (b : ℚ_[p]) (hb : ‖b‖ = 1) :
    ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  set x := algebraMap ℚ_[p] (PadicAlgCl p) b with hxdef
  have hx1 : ‖x‖ = 1 := by rw [hxdef, ← hb]; exact PadicAlgCl.norm_extends p b
  have hxR : x ∈ subringPadicAlgCl p ζ :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, le_of_eq hb, rfl⟩)
  have h := polynomialLePadicAlgCl p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 x (F.algebraMap_mem b)
    (Polynomial.C x) 0 0 (polynomialMemS_2 _ x hxR) (by rw [pow_zero]; exact one_dvd _)
    (by rw [Polynomial.eval_C, pow_zero, one_mul]) (by rw [hx1, pow_zero, mul_one])
  have hE : π * (Polynomial.derivative (Polynomial.C x)).eval π -
      π ^ 0 * x * (((0 : ℕ) : PadicAlgCl p) + γ * l x) = -(x * γ * l x) := by
    rw [Polynomial.derivative_C]
    simp only [Polynomial.eval_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add,
      zero_sub]
    ring
  rw [hE, norm_neg, pow_zero, mul_one] at h
  have hM : 0 < ‖γ‖ := norm_pos_iff.mpr hValueNonneg_24
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖γ‖ * ‖l x‖ = ‖x * γ * l x‖ := by simp only [norm_mul, hx1, one_mul]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ := h
    _ = ‖γ‖ * ‖(p : PadicAlgCl p)‖ := mul_comm _ _

theorem existsPadicAlgClValuationCondition (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u)
    (polynomialPadicAlgCl_2 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ subringPadicAlgCl p ζ) →
      (∀ k, H.coeff k ∈ subringPadicAlgCl p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ *
          ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n) :
    ∃ l : PadicAlgCl p → PadicAlgCl p, ValuationCondition p F l := by
  have hrep := coeffEqEval_12 p F e m ζ π u hF
  have hValueNonneg_24 := padicAlgClNeZero_2 p F e m ζ π u hF
  set γ := (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π with hγ
  obtain ⟨l, starInProof_9⟩ : ∃ l : PadicAlgCl p → PadicAlgCl p, l = fun x =>
      if h : x ∈ F ∧ x ≠ 0 then
        (((Classical.choose (hrep x h.1 h.2)).1 : PadicAlgCl p) +
          π * (Polynomial.derivative (Classical.choose (hrep x h.1 h.2)).2).eval π /
            (Classical.choose (hrep x h.1 h.2)).2.eval π) / γ
      else 0 := ⟨_, rfl⟩
  have hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ subringPadicAlgCl p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π := by
    intro x hx hx0
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hrep x hx hx0)
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [starInProof_9]
    dsimp only
    rw [dite_eq_left ⟨hx, hx0⟩, mul_div_cancel₀ _ hValueNonneg_24]
  refine ⟨l, fun a ha b hb ha0 hb0Impl => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · exact normLePadicAlgCl_8 p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 a ha b hb ha0 hb0Impl
  · exact normLePadicAlgCl_15 p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 a ha b hb
  · exact normLePadicAlgCl_14 p F e m ζ π u hF γ hValueNonneg_24 l hl hγ polynomialPadicAlgCl_2
  · exact algebraMapLePadicAlgCl p F e m ζ π u hF γ hValueNonneg_24 l hl polynomialPadicAlgCl_2 b hb

theorem normLeMax_14 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem normLeC_17 {p : ℕ} [Fact p.Prime] (x y z : PadicAlgCl p) {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y + z‖ ≤ c :=
  (normLeMax_14 _ _).trans (max_le ((normLeMax_14 _ _).trans (max_le hx hy)) hz)

theorem normLePadicAlgCl_4 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) : ‖l 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have h := hl.1 1 F.one_mem 1 F.one_mem one_ne_zero one_ne_zero
  rwa [mul_one, sub_self, zero_sub, norm_neg] at h

theorem normLePadicAlgCl_3 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) {a b : PadicAlgCl p} (ha : a ∈ F)
    (hb : b ∈ F) (ha1Impl : ‖a‖ ≤ 1) (hb1 : ‖b‖ ≤ 1) (halImpl : ‖a * l a‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hbl : ‖b * l b‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖a * b * l (a * b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_mul, norm_zero]
    exact norm_nonneg _
  by_cases hb0Impl : b = 0
  · rw [hb0Impl, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  have hE := hl.1 a ha b hb ha0 hb0Impl
  have e : a * b * l (a * b) =
      b * (a * l a) + a * (b * l b) + a * b * (l (a * b) - l a - l b) := by ring
  rw [e]
  refine normLeC_17 _ _ _ ?_ ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans halImpl
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1Impl).trans hbl
  · rw [norm_mul, norm_mul]
    have hab : ‖a‖ * ‖b‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) ha1Impl).trans hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hab).trans hE

theorem normLePadicAlgCl_7 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) {x : PadicAlgCl p} (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hxl : ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    x ^ k ∈ F ∧ ‖x ^ k‖ ≤ 1 ∧ ‖x ^ k * l (x ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, norm_one]
    exact ⟨F.one_mem, le_rfl, normLePadicAlgCl_4 hl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨F.mul_mem h1 hx, ?_, normLePadicAlgCl_3 hl h1 hx h2 hx1 h3 hxl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hx1

theorem normLePadicAlgCl_6 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) {ζ : PadicAlgCl p} (hFMembership : ζ ∈ F)
    (hValueNonneg_2 : ζ ≠ 0) (k : ℕ) : ‖l (ζ ^ k) - k * l ζ‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact normLePadicAlgCl_4 hl
  | succ k ih =>
    have hE := hl.1 (ζ ^ k) (pow_mem hFMembership k) ζ hFMembership (pow_ne_zero k hValueNonneg_2) hValueNonneg_2
    have e : l (ζ ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l ζ =
        (l (ζ ^ k * ζ) - l (ζ ^ k) - l ζ) + (l (ζ ^ k) - k * l ζ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (normLeMax_14 _ _).trans (max_le hE ih)

theorem padicAlgClEqOne_6 {p : ℕ} [Fact p.Prime] {m : ℕ} (hpmImpl : ¬ p ∣ m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpmImpl

theorem algebraMapLePadicAlgCl_2 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) (b : ℚ_[p]) (hb : ‖b‖ ≤ 1) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) b * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
  by_cases hb0Impl : b = 0
  · rw [hb0Impl, map_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  set x : ℤ_[p] := ⟨b, hb⟩ with hxdef
  have hx : x ≠ 0 := fun h => hb0Impl (congrArg Subtype.val h)
  have hs := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (PadicInt.unitCoeff_spec hx)
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hs
  set u : ℚ_[p] := ((PadicInt.unitCoeff hx : ℤ_[p]) : ℚ_[p]) with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, ← PadicInt.norm_def]
    exact PadicInt.norm_units _
  have hbx : b = u * (p : ℚ_[p]) ^ x.valuation := hs
  have hpF : (p : PadicAlgCl p) ∈ F := F.natCast_mem p
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p
  have hlpImpl : ‖l p‖ ≤ 1 := by
    have h := normLeMax_14 (l p - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hl.2.2.1.trans hp1) le_rfl)
  have hplImpl : ‖(p : PadicAlgCl p) * l p‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hlpImpl
  obtain ⟨overInProof_24, hP1, hPl⟩ := normLePadicAlgCl_7 hl hpF hp1 hplImpl x.valuation
  have extInProof : ‖algebraMap ℚ_[p] (PadicAlgCl p) u‖ = 1 := by rw [PadicAlgCl.norm_extends, hu]
  have hAlgebraMapBound_8 : ‖algebraMap ℚ_[p] (PadicAlgCl p) u * l (algebraMap ℚ_[p] (PadicAlgCl p) u)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul, extInProof, one_mul]
    exact hl.2.2.2 u hu
  have e : algebraMap ℚ_[p] (PadicAlgCl p) b =
      algebraMap ℚ_[p] (PadicAlgCl p) u * (p : PadicAlgCl p) ^ x.valuation := by
    rw [hbx, map_mul, map_pow, map_natCast]
  rw [e]
  exact normLePadicAlgCl_3 hl (F.algebraMap_mem u) overInProof_24 extInProof.le hP1 hAlgebraMapBound_8 hPl

theorem normLePadicAlgCl_12 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (hpmImpl : ¬ p ∣ m) (hPowEqOne : ζ ^ m = 1) (hFMembership : ζ ∈ F)
    (l : PadicAlgCl p → PadicAlgCl p) (hl : ValuationCondition p F l) :
    ∀ r ∈ subringPadicAlgCl p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  intro r hr
  have hr' : r ∈ Subring.closure
      (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1})) := hr
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hPowEqOne
    exact zero_ne_one hPowEqOne
  have hζ1 : ‖ζ‖ = 1 := by
    have h := congrArg norm hPowEqOne
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  refine (Subring.closure_induction
    (p := fun x _ => x ∈ F ∧ ‖x‖ ≤ 1 ∧ ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖)
    ?_ ?_ ?_ ?_ ?_ ?_ hr').2.2
  · intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · subst x
      refine ⟨hFMembership, hζ1.le, ?_⟩
      have hk := normLePadicAlgCl_6 hl hFMembership hValueNonneg_2 m
      rw [hPowEqOne] at hk
      have h := normLeMax_14 (l 1) (-(l 1 - m * l ζ))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, norm_mul, padicAlgClEqOne_6 hpmImpl,
        one_mul] at h
      rw [norm_mul, hζ1, one_mul]
      exact h.trans (max_le (normLePadicAlgCl_4 hl) hk)
    · have hb' : ‖b‖ ≤ 1 := hb
      refine ⟨F.algebraMap_mem b, ?_, algebraMapLePadicAlgCl_2 hl b hb'⟩
      rw [PadicAlgCl.norm_extends]
      exact hb'
  · refine ⟨F.zero_mem, by rw [norm_zero]; exact zero_le_one, ?_⟩
    rw [zero_mul, norm_zero]
    exact norm_nonneg _
  · refine ⟨F.one_mem, norm_one.le, ?_⟩
    rw [one_mul]
    exact normLePadicAlgCl_4 hl
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨nonnegativeGt, hy1, uniformPoints_2⟩
    refine ⟨F.add_mem hxF nonnegativeGt, (normLeMax_14 _ _).trans (max_le hx1 hy1), ?_⟩
    have hE := hl.2.1 x hxF y nonnegativeGt
    have e : (x + y) * l (x + y) =
        x * l x + y * l y + ((x + y) * l (x + y) - x * l x - y * l y) := by ring
    rw [e]
    exact normLeC_17 _ _ _ hxl uniformPoints_2
      (hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hy1)))
  · rintro x - ⟨hxF, hx1, hxl⟩
    refine ⟨F.neg_mem hxF, by rw [norm_neg]; exact hx1, ?_⟩
    have hE := hl.2.1 x hxF (-x) (F.neg_mem hxF)
    rw [norm_neg] at hE
    have e : -x * l (-x) =
        -(x * l x) + -((x + -x) * l (x + -x) - x * l x - -x * l (-x)) := by ring
    rw [e]
    refine (normLeMax_14 _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      exact hxl
    · rw [norm_neg]
      exact hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hx1))
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨nonnegativeGt, hy1, uniformPoints_2⟩
    refine ⟨F.mul_mem hxF nonnegativeGt, ?_, normLePadicAlgCl_3 hl hxF nonnegativeGt hx1 hy1 hxl uniformPoints_2⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy1

theorem normLeMax_12 (p : ℕ) [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem padicAlgClLeOne_4 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem padicAlgClLtOne_5 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]))‖ = ‖(p : ℚ_[p])‖ :=
    PadicAlgCl.norm_extends (p := p) _
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem normEqOne_41 (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p)
    (hz : ‖z - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖z‖ = 1 := by
  have h3 : ‖z - 1‖ < 1 := hz.trans_lt (padicAlgClLtOne_5 p)
  have h1 := normLeMax_12 p (z - 1) 1
  rw [sub_add_cancel, norm_one] at h1
  have h2 := normLeMax_12 p z (-(z - 1))
  rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at h2
  apply le_antisymm (h1.trans (max_le h3.le le_rfl))
  by_contra h4
  rw [not_le] at h4
  have := max_lt h4 h3
  linarith

theorem normLeB_13 (p : ℕ) [Fact p.Prime] (a b d : PadicAlgCl p) (B : ℝ) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) : ‖a + b + d‖ ≤ B :=
  (normLeMax_12 p _ _).trans (max_le ((normLeMax_12 p _ _).trans (max_le ha hb)) hd)

theorem normLePadicAlgCl_9 (p : ℕ) [Fact p.Prime] (c X Y : PadicAlgCl p) (hc : ‖c‖ ≤ 1)
    (hX : ‖X‖ ≤ ‖(p : PadicAlgCl p)‖) (hY : ‖Y‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖c * X - Y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [sub_eq_add_neg]
  refine (normLeMax_12 p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  · rw [norm_neg]; exact hY

theorem normLeOneInProof_41 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (hPowEqOne : ζ ^ m = 1) (hζ : ζ ∈ F)
    {r : PadicAlgCl p} (hr : r ∈ subringPadicAlgCl p ζ) : r ∈ F ∧ ‖r‖ ≤ 1 := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · rw [hx]
      refine ⟨hζ, ?_⟩
      have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hPowEqOne, norm_one]
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1)
    · exact ⟨F.algebraMap_mem b, (PadicAlgCl.norm_extends (p := p) b).le.trans hb⟩
  | zero => exact ⟨zero_mem F, by simp⟩
  | one => exact ⟨one_mem F, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (normLeMax_12 p x y).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hy.2

theorem normLePadicAlgCl_10 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : ValuationCondition p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (hValueNeZero : π ≠ 0) (k : ℕ) : ‖l (π ^ k) - k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    have h := hl.1 1 (one_mem F) 1 (one_mem F) one_ne_zero one_ne_zero
    have e1 : l (1 * 1) - l 1 - l 1 = -(l (π ^ 0) - ((0 : ℕ) : PadicAlgCl p) * l π) := by
      simp
    rw [e1, norm_neg] at h
    exact h
  | succ k ih =>
    have h := hl.1 (π ^ k) (pow_mem hπ k) π hπ (pow_ne_zero k hValueNeZero) hValueNeZero
    have e1 : l (π ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l π =
        (l (π ^ k * π) - l (π ^ k) - l π) + (l (π ^ k) - k * l π) := by
      rw [pow_succ]; push_cast; ring
    rw [e1]
    exact (normLeMax_12 p _ _).trans (max_le h ih)

theorem normLePadicAlgCl_13 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : ValuationCondition p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : ‖π‖ ≤ 1) (r : PadicAlgCl p) (hGt_12 : r ∈ F) (hr1 : ‖r‖ ≤ 1)
    (hrlImpl : ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    ‖r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases hr0 : r = 0
  · subst hr0
    have e0 : (0 : PadicAlgCl p) * π ^ k * l (0 * π ^ k) - k * 0 * π ^ k * l π = 0 := by ring
    rw [e0, norm_zero]
    exact norm_nonneg _
  · have h1 := hl.1 r hGt_12 (π ^ k) (pow_mem hπ k) hr0 (pow_ne_zero k hValueNeZero)
    have h2 := normLePadicAlgCl_10 p F l hl π hπ hValueNeZero k
    have hpk : ‖π ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) primrecSuccPolynomial
    have hNormEqBy_35 : ‖r * π ^ k‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hpk
    have e1 : r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π = π ^ k * (r * l r) +
        r * π ^ k * ((l (r * π ^ k) - l r - l (π ^ k)) + (l (π ^ k) - k * l π)) := by ring
    rw [e1]
    refine (normLeMax_12 p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hpk).trans hrlImpl
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hNormEqBy_35).trans
        ((normLeMax_12 p _ _).trans (max_le h1 h2))

theorem sumLePadicAlgCl (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : ValuationCondition p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : ‖π‖ ≤ 1) (a : ℕ → PadicAlgCl p)
    (ha : ∀ k, a k ∈ F ∧ ‖a k‖ ≤ 1 ∧ ‖a k * l (a k)‖ ≤ ‖(p : PadicAlgCl p)‖) (s : Finset ℕ) :
    (∑ k ∈ s, a k * π ^ k) ∈ F ∧ ‖∑ k ∈ s, a k * π ^ k‖ ≤ 1 ∧
      ‖(∑ k ∈ s, a k * π ^ k) * l (∑ k ∈ s, a k * π ^ k) -
        (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, sub_self, norm_zero]
    exact ⟨zero_mem F, zero_le_one, norm_nonneg _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    obtain ⟨modMonomialInProof, hS1, hS⟩ := ih
    generalize (∑ k ∈ s, a k * π ^ k) = S at modMonomialInProof hS1 hS ⊢
    generalize (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) = T at hS ⊢
    have htF : a j * π ^ j ∈ F := mul_mem (ha j).1 (pow_mem hπ j)
    have hpj : ‖π ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) primrecSuccPolynomial
    have ht1Impl : ‖a j * π ^ j‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j).2.1).trans hpj
    refine ⟨add_mem htF modMonomialInProof, (normLeMax_12 p _ _).trans (max_le ht1Impl hS1), ?_⟩
    have h2 := hl.2.1 (a j * π ^ j) htF S modMonomialInProof
    have h3 := normLePadicAlgCl_13 p F l hl π hπ hValueNeZero primrecSuccPolynomial (a j) (ha j).1 (ha j).2.1 (ha j).2.2 j
    have e1 : (a j * π ^ j + S) * l (a j * π ^ j + S) -
        ((j : PadicAlgCl p) * a j * π ^ j + T) * l π =
        ((a j * π ^ j + S) * l (a j * π ^ j + S) - a j * π ^ j * l (a j * π ^ j) - S * l S) +
        (a j * π ^ j * l (a j * π ^ j) - j * a j * π ^ j * l π) + (S * l S - T * l π) := by
      ring
    rw [e1]
    refine normLeB_13 p _ _ _ _ ?_ h3 hS
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le ht1Impl hS1))

theorem padicAlgClBound_4 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (L : PadicAlgCl p → PadicAlgCl p) (hL : ValuationCondition p F L) (π : PadicAlgCl p) (hπ : π ∈ F)
    (hValueNeZero : π ≠ 0) (e : ℕ) (v : PadicAlgCl p) (hFInProof_2 : v ∈ F) (hv1 : ‖v‖ = 1)
    (hNormEqPadicAlgCl : π ^ e = (p : PadicAlgCl p) * v) (T : PadicAlgCl p)
    (hP : ‖v * L v - T * L π‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖((e : PadicAlgCl p) - T / v) * L π - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have hv0Impl : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA := normLePadicAlgCl_10 p F L hL π hπ hValueNeZero e
  rw [hNormEqPadicAlgCl] at hA
  have hB := hL.1 (p : PadicAlgCl p) (natCast_mem F p) v hFInProof_2 hpne hv0Impl
  have hC := hL.2.2.1
  have hvv : v⁻¹ * (v * L v) = L v := by rw [← mul_assoc, inv_mul_cancel₀ hv0Impl, one_mul]
  have e1 : ((e : PadicAlgCl p) - T / v) * L π - 1 =
      (-(L ((p : PadicAlgCl p) * v) - e * L π) + (L ((p : PadicAlgCl p) * v) - L p - L v) +
        (L p - 1)) + v⁻¹ * (v * L v - T * L π) := by
    rw [div_eq_mul_inv]; linear_combination (-1 : PadicAlgCl p) * hvv
  rw [e1]
  have hviImpl : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv1, inv_one]
  refine (normLeMax_12 p _ _).trans (max_le ?_ ?_)
  · refine normLeB_13 p _ _ _ _ ?_ hB hC
    rw [norm_neg]; exact hA
  · rw [norm_mul, hviImpl, one_mul]; exact hP
end padicAlgCl_7
end Arithmetic.FourTermSeventhPowers
end
end
