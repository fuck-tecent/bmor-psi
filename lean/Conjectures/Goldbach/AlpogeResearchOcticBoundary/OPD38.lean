import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD37

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.RingOfIntegersFunctionField -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers
open Classical
namespace ringOfIntegersInProof
open Polynomial IntermediateField Module

theorem withZeroRecZeroCoeLe {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := WithZero.coe_le_coe.1 h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem mulEqPrimrecSucc_12 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b ∧ primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd rfl hb
    | coe n =>
      rw [← WithZero.coe_mul]
      simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul,
        ofLex_add, Prod.fst_add, Prod.snd_add]
      constructor <;> first | trivial | ring

theorem primrecSuccIdentity_88 (a : Γ) : logLeNatAbs a⁻¹ = -logLeNatAbs a ∧ primrecSucc a⁻¹ = -primrecSucc a := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs, primrecSucc]
  | coe m =>
    rw [← WithZero.coe_inv]
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_inv,
      ofLex_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> trivial

theorem prodDistinct_7 (s : Multiset Γ) (hs : ∀ γ ∈ s, γ ≠ 0) :
    s.prod ≠ 0 ∧ logLeNatAbs s.prod = (s.map logLeNatAbs).sum ∧ primrecSucc s.prod = (s.map primrecSucc).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using primrecSuccIdentity_177
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, h1, h2⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    obtain ⟨e1, e2⟩ := mulEqPrimrecSucc_12 ha h0
    exact ⟨mul_ne_zero ha h0, by rw [e1, h1], by rw [e2, h2]⟩

theorem aevalEqAlgebraMap_61 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z : F) (P : (PadicAlgCl p)[X]) :
    v (aeval z P) = v (algebraMap (PadicAlgCl p) F P.leadingCoeff) *
      (P.roots.map fun r => v (z - algebraMap (PadicAlgCl p) F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem sumEqCount_2 {K : Type} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun r => if r = a then (1 : ℤ) else 0).sum = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem algebraMapEqOne_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    {c : PadicAlgCl p} (hc : c ≠ 0) : u (algebraMap (PadicAlgCl p) F c) = 1 :=
  oneIdentity_242 ((Valuation.ne_zero_iff u).2 ((octic_map_nonzero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem algebraMapNePrimrecSucc_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : primrecSucc (u (z - algebraMap (PadicAlgCl p) F a)) = 1) (r : PadicAlgCl p) :
    u (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      primrecSucc (u (z - algebraMap (PadicAlgCl p) F r)) = if r = a then 1 else 0 := by
  by_cases hr : r = a
  · subst hr
    refine ⟨fun h => ?_, by simp [ha]⟩
    rw [h] at ha
    simp [primrecSucc] at ha
  · have hc := algebraMapEqOne_33 hu (sub_ne_zero.2 (Ne.symm hr))
    have hlt : u (z - algebraMap (PadicAlgCl p) F a) < u (algebraMap (PadicAlgCl p) F (a - r)) := by
      rw [hc]
      exact oneStrictBound_126 (hu.1 _) (by rw [ha]; norm_num)
    have he : z - algebraMap (PadicAlgCl p) F r =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - r) := by
      rw [map_sub]; ring
    rw [he, Valuation.map_add_eq_of_lt_right _ hlt, hc]
    simp [hr, primrecSuccIdentity_177.2]

theorem aevalNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : primrecSucc (u (z - algebraMap (PadicAlgCl p) F a)) = 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    u (aeval z P) ≠ 0 ∧ primrecSucc (u (aeval z P)) = (P.roots.count a : ℤ) := by
  rw [aevalEqAlgebraMap_61]
  have hc : u (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff u).2 ((octic_map_nonzero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := prodDistinct_7 (P.roots.map fun r => u (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (algebraMapNePrimrecSucc_3 hu z a ha r).1)
  obtain ⟨_, e2⟩ := mulEqPrimrecSucc_12 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e2, hm.2.2, hu.2, zero_add, Multiset.map_map, ← sumEqCount_2]
  congr 1
  exact Multiset.map_congr rfl fun r _ => (algebraMapNePrimrecSucc_3 hu z a ha r).2

theorem algebraMapDistinct_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (algebraMapInProof_148 : ‖ρ‖ < 1)
    (r : PadicAlgCl p) :
    H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      logLeNatAbs (H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r)) = Real.log (max ‖ρ‖ ‖r‖) := by
  have hA : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := ⟨Or.inr rfl, hρ, algebraMapInProof_148, by simpa [norm_pos_iff] using hρ⟩
  have hg := H.algebraicIndependentIdentity 0 ρ hA (C ρ * X - C r)
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).2 hρ
  have hl : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X - C r) = z - algebraMap (PadicAlgCl p) F r := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    rw [mul_div_cancel₀ _ hι]
  rw [hl] at hg
  have hdegImpl : (C ρ * X - C r).natDegree < 2 := by
    have : (C ρ * X - C r).natDegree ≤ 1 := by compute_degree
    omega
  have hsup : (C ρ * X - C r).support.sup
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ⊔ H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n hn
      have hn2 := Finset.mem_range.1 (supp_subset_range hdegImpl hn)
      interval_cases n <;> simp
    · apply sup_le
      · by_cases hr : r = 0
        · simp [hr]
        · have h0 : (0 : ℕ) ∈ (C ρ * X - C r).support := by
            rw [Polynomial.mem_support_iff]; simp [hr]
          have := Finset.le_sup
            (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h0
          simpa using this
      · have h1 : (1 : ℕ) ∈ (C ρ * X - C r).support := by
          rw [Polynomial.mem_support_iff]; simp [hρ]
        have := Finset.le_sup
          (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h1
        simpa using this
  rw [hsup] at hg
  rw [hg]
  have shiftInProof_7 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hι
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  refine ⟨ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 shiftInProof_7) le_sup_right), ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp [H.norm]
  · have hCompletionIdentityEqUnfold : 0 < ‖r‖ := norm_pos_iff.2 hr
    have hVrEqExp : H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 (neg_ne_zero.2 hr))
    rcases le_total (H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)))
      (H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) with h | h
    · rw [sup_eq_right.2 h, H.norm]
      have h' := withZeroRecZeroCoeLe hVrEqExp h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_left ((Real.log_le_log_iff hCompletionIdentityEqUnfold hDominantModulusEqLtOfLeOfNe).1 h')]
    · rw [sup_eq_left.2 h, H.norm, norm_neg]
      have h' := withZeroRecZeroCoeLe shiftInProof_7 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_right ((Real.log_le_log_iff hDominantModulusEqLtOfLeOfNe hCompletionIdentityEqUnfold).1 h')]

theorem aevalDistinct_37 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (algebraMapInProof_148 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    H.v 0 ρ (aeval z P) ≠ 0 ∧ logLeNatAbs (H.v 0 ρ (aeval z P)) =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r => Real.log (max ‖ρ‖ ‖r‖)).sum := by
  rw [aevalEqAlgebraMap_61]
  have hc : H.v 0 ρ (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := prodDistinct_7
    (P.roots.map fun r => H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (algebraMapDistinct_22 H ρ hρ algebraMapInProof_148 r).1)
  obtain ⟨e1, _⟩ := mulEqPrimrecSucc_12 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e1, hm.2.1, H.norm, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => (algebraMapDistinct_22 H ρ hρ algebraMapInProof_148 r).2

theorem logEqFilter_4 {K : Type} [NormedField K] (s : Multiset K) (R : ℝ) (hR1 : R < 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ < R) :
    (s.map fun r => Real.log (max R ‖r‖)).sum =
      ((s.filter fun r => ‖r‖ < 1).card : ℝ) * Real.log R +
        ((s.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (fun r => ‖r‖ < 1) s]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => Real.log R) (fun r hr => by
        have h := Multiset.mem_filter.1 hr
        rw [max_eq_left (hs r h.1 h.2).le])]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have h := Multiset.mem_filter.1 hr
    rw [max_eq_right (by linarith [not_lt.1 h.2])]

theorem normLeT_3 {K : Type} [NormedField K] (s : Multiset K) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons b s ih =>
    obtain ⟨t, ht, htsImpl⟩ := ih
    by_cases hb : ‖b‖ < 1
    · refine ⟨max t ‖b‖, max_lt ht hb, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact le_max_right _ _
      · exact (htsImpl r hr hr1).trans (le_max_left _ _)
    · refine ⟨t, ht, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact absurd hr1 hb
      · exact htsImpl r hr hr1

theorem normDistinct_3 (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : t < 1) :
    ∃ ρ₁ ρ₂ : PadicAlgCl p, ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ t < ‖ρ₁‖ ∧ ‖ρ₁‖ < ‖ρ₂‖ ∧ ‖ρ₂‖ < 1 := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (max_lt ht (by norm_num : (0 : ℝ) < 1))
  have hn0Impl : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hn0Impl
  have hLeTransIdentity_4 : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hρ]
  have kInProof : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow hn0Impl.ne'] at hρ; exact hp0 hρ.symm
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.2 kInProof
  have algebraMapInProof_148 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ n := one_le_pow₀ (not_lt.1 h)
    linarith
  have hMaximalIdealEqIdeal : max t 0 < ‖ρ‖ := by
    by_contra h
    have : ‖ρ‖ ^ n ≤ (max t 0) ^ n := pow_le_pow_left₀ hDominantModulusEqLtOfLeOfNe.le (not_lt.1 h) n
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (by norm_num : 0 < 2)
  have hOrderOfIdentity : ‖σ‖ ^ 2 = ‖ρ‖ := by rw [← norm_pow, hσ]
  have algebraMapInProof_146 : σ ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hσ; exact kInProof hσ.symm
  have hSpaceMvPolynomial : 0 < ‖σ‖ := norm_pos_iff.2 algebraMapInProof_146
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, kInProof, algebraMapInProof_146, lt_of_le_of_lt (le_max_left _ _) hMaximalIdealEqIdeal, by nlinarith, hσ1⟩

theorem countEqCard {K : Type} (s : Multiset K) : ∑ᶠ a, (s.count a : ℤ) = s.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) (by
    intro a ha
    rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
    exact Multiset.mem_toFinset.2 ha)]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem padicAlgClIdentity_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : EtaleCoordinates l D z (0 : PadicAlgCl p)) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : g ≠ 0) :
    {a : PadicAlgCl p | subalgebraInProof (0 : PadicAlgCl p) a ∧ primrecSucc (H.u a g) ≠ 0}.Finite ∧
      primrecSucc (w g) = ∑ᶠ (a : PadicAlgCl p) (_ : subalgebraInProof (0 : PadicAlgCl p) a), primrecSucc (H.u a g) := by
  obtain ⟨P, Q, hvImpl, hu⟩ := H.split g hg
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hA0Impl : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 (p : PadicAlgCl p) :=
    ⟨Or.inr rfl, hp0, hp1, by simpa [norm_pos_iff] using hp0⟩
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have h := hvImpl 0 _ hA0Impl
    rw [h0] at h
    simp at h
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have h := hvImpl 0 _ hA0Impl
    rw [h0] at h
    simp at h
  have hP : P ≠ 0 := fun h => hPz (by simp [h])
  have hQ : Q ≠ 0 := fun h => hQz (by simp [h])
  have hgk : g = g * aeval z Q / aeval z P * aeval z P * (aeval z Q)⁻¹ := by
    field_simp
  have hordImpl : ∀ a, subalgebraInProof (0 : PadicAlgCl p) a →
      primrecSucc (H.u a g) = (P.roots.count a : ℤ) - Q.roots.count a := by
    intro a ha
    obtain ⟨hplImpl, hz⟩ := H.place a ha
    obtain ⟨t, ht, hut⟩ := hu a ha
    have h1t : (1 + t) ≠ 0 := by
      intro h
      have : t = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc := algebraMapEqOne_33 hplImpl h1t
    have hk1Impl : H.u a (g * aeval z Q / aeval z P) = 1 := by
      have he : g * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (g * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hut), hc]
    obtain ⟨hSumMemRange, hXDistinct⟩ := aevalNePrimrecSucc hplImpl z a hz P hP
    obtain ⟨hNatDegreeEqLeAntisymm, hIsOpenEqErase⟩ := aevalNePrimrecSucc hplImpl z a hz Q hQ
    rw [hgk, map_mul, map_mul, map_inv₀, hk1Impl, one_mul,
      (mulEqPrimrecSucc_12 hSumMemRange (inv_ne_zero hNatDegreeEqLeAntisymm)).2, (primrecSuccIdentity_88 _).2, hXDistinct, hIsOpenEqErase]
    ring
  have hIn : ∀ a : PadicAlgCl p, subalgebraInProof (0 : PadicAlgCl p) a ↔ ‖a‖ < 1 := by
    intro a; simp [subalgebraInProof]
  refine ⟨?_, ?_⟩
  · refine (Multiset.toFinset (P.roots + Q.roots)).finite_toSet.subset ?_
    rintro a ⟨ha, hNeInProof⟩
    rw [hordImpl a ha] at hNeInProof
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hno
    push Not at hno
    apply hNeInProof
    rw [Multiset.count_eq_zero.2 hno.1, Multiset.count_eq_zero.2 hno.2]
    simp
  ·
    set P' := P.roots.filter fun r => ‖r‖ < 1 with hP'
    set Q' := Q.roots.filter fun r => ‖r‖ < 1 with hQ'
    have hsum : ∑ᶠ (a : PadicAlgCl p) (_ : subalgebraInProof (0 : PadicAlgCl p) a), primrecSucc (H.u a g) =
        (P'.card : ℤ) - Q'.card := by
      have h1 : ∑ᶠ (a : PadicAlgCl p) (_ : subalgebraInProof (0 : PadicAlgCl p) a), primrecSucc (H.u a g) =
          ∑ᶠ a : PadicAlgCl p, ((P'.count a : ℤ) - Q'.count a) := by
        refine finsum_congr fun a => ?_
        rw [finsum_eq_if, hP', hQ', Multiset.count_filter, Multiset.count_filter]
        by_cases ha : subalgebraInProof (0 : PadicAlgCl p) a
        · rw [ite_eq_left ha, hordImpl a ha, ite_eq_left ((hIn a).1 ha), ite_eq_left ((hIn a).1 ha)]
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha ((hIn a).2 h)), ite_eq_right (fun h => ha ((hIn a).2 h))]
          simp
      have hfin : ∀ s : Multiset (PadicAlgCl p),
          (Function.support fun a => (s.count a : ℤ)).Finite := by
        intro s
        refine s.toFinset.finite_toSet.subset ?_
        intro a ha
        rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
        exact Multiset.mem_toFinset.2 ha
      rw [h1, finsum_sub_distrib (hfin P') (hfin Q'), countEqCard,
        countEqCard]
    rw [hsum]
    obtain ⟨tendstoGtAtTop, hr0, hgerm⟩ := hw.2 g hg
    obtain ⟨evalIff_6, htP, hEqInProof_38⟩ := normLeT_3 P.roots
    obtain ⟨spanInsert_2, hQMembership, hLogLePow_16⟩ := normLeT_3 Q.roots
    obtain ⟨ρ₁, ρ₂, h1, h2, ht1Impl, h12, h21⟩ :=
      normDistinct_3 p (max tendstoGtAtTop (max evalIff_6 spanInsert_2)) (max_lt hr0 (max_lt htP hQMembership))
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → max tendstoGtAtTop (max evalIff_6 spanInsert_2) < ‖ρ‖ → ‖ρ‖ < 1 →
        logLeNatAbs (w g) + primrecSucc (w g) * Real.log ‖ρ‖ =
          (Real.log ‖P.leadingCoeff‖ +
              ((P.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) -
            (Real.log ‖Q.leadingCoeff‖ +
              ((Q.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) +
            ((P'.card : ℝ) - Q'.card) * Real.log ‖ρ‖ := by
      intro ρ hρ hMaximalIdealEqIdeal algebraMapInProof_148
      have hA : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ :=
        ⟨Or.inr rfl, hρ, algebraMapInProof_148, by simpa [norm_pos_iff] using hρ⟩
      have hG := hgerm ρ hA (by simp; exact lt_of_le_of_lt (le_max_left _ _) hMaximalIdealEqIdeal)
      simp only [ite_true] at hG
      rw [← hG]
      have hk1Impl : H.v 0 ρ (g * aeval z Q / aeval z P) = 1 := by
        have := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1) (y := g * aeval z Q / aeval z P)
          (by rw [map_one]; exact hvImpl 0 ρ hA)
        rw [this, map_one]
      obtain ⟨hSumMemRange, hPl⟩ := aevalDistinct_37 H.tosubmoduleInProof_22 ρ hρ algebraMapInProof_148 P hP
      obtain ⟨hNatDegreeEqLeAntisymm, hQl⟩ := aevalDistinct_37 H.tosubmoduleInProof_22 ρ hρ algebraMapInProof_148 Q hQ
      rw [hgk, map_mul, map_mul, map_inv₀, hk1Impl, one_mul,
        (mulEqPrimrecSucc_12 hSumMemRange (inv_ne_zero hNatDegreeEqLeAntisymm)).1, (primrecSuccIdentity_88 _).1, hPl, hQl,
        logEqFilter_4 P.roots ‖ρ‖ algebraMapInProof_148
          (fun r hr hr1 => lt_of_le_of_lt (hEqInProof_38 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMaximalIdealEqIdeal)),
        logEqFilter_4 Q.roots ‖ρ‖ algebraMapInProof_148
          (fun r hr hr1 => lt_of_le_of_lt (hLogLePow_16 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMaximalIdealEqIdeal))]
      ring
    have k1Impl := key ρ₁ h1 ht1Impl (h12.trans h21)
    have k2Impl := key ρ₂ h2 (ht1Impl.trans h12) h21
    have hL : Real.log ‖ρ₁‖ < Real.log ‖ρ₂‖ := Real.log_lt_log (norm_pos_iff.2 h1) h12
    have subgroupZMod_3 : (primrecSucc (w g) : ℝ) = (P'.card : ℝ) - Q'.card := by
      have e : ((primrecSucc (w g) : ℝ) - ((P'.card : ℝ) - Q'.card)) *
          (Real.log ‖ρ₂‖ - Real.log ‖ρ₁‖) = 0 := by
        linear_combination k2Impl - k1Impl
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    exact_mod_cast subgroupZMod_3

theorem primrecSuccEqZero_83 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p))
    (w : Pt α → Valuation F Γ) (hw : ∀ i : Pt α, (H i).Germ true (w i))
    (hSMemPadicAlgCl : ∀ g : F, g ≠ 0 →
      {q : Pt α × PadicAlgCl p | subalgebraInProof (0 : PadicAlgCl p) q.2 ∧ primrecSucc ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : Pt α × PadicAlgCl p) (_ : subalgebraInProof (0 : PadicAlgCl p) q.2), primrecSucc ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | primrecSucc (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, primrecSucc (w i g) = 0 :=
  primrecSuccEqZero_111 p F D l α x y H w (fun i g hg => padicAlgClIdentity_5 (H i) (w i) (hw i) g hg)
    hSMemPadicAlgCl

theorem gNePadicAlgCl (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p))
    (hinj : ∀ (i j : Pt α) (a b : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a →
      subalgebraInProof (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b)
    (hallImpl : ∀ u : Valuation F Γ, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (hdegImpl : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, PlaceImpl (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, primrecSucc (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, PlaceImpl (PadicAlgCl p) v → (∃ f, primrecSucc (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | primrecSucc (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, primrecSucc (u t g) = 0) :
    ∀ g : F, g ≠ 0 →
      {q : Pt α × PadicAlgCl p | subalgebraInProof (0 : PadicAlgCl p) q.2 ∧ primrecSucc ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : Pt α × PadicAlgCl p) (_ : subalgebraInProof (0 : PadicAlgCl p) q.2), primrecSucc ((H q.1).u q.2 g) = 0 := by
  intro g hg
  have hd := hdegImpl {q : Pt α × PadicAlgCl p // subalgebraInProof (0 : PadicAlgCl p) q.2}
    (fun t => (H t.1.1).u t.1.2) (fun t => ((H t.1.1).place t.1.2 t.2).1)
    (fun t => ⟨_, ((H t.1.1).place t.1.2 t.2).2⟩)
    (by
      rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
      obtain ⟨rfl, rfl⟩ := hinj i j a b ha hb h
      rfl)
    (by
      intro v hvImpl hNeInProof
      obtain ⟨i, a, ha, h⟩ := hallImpl v hvImpl hNeInProof
      exact ⟨⟨(i, a), ha⟩, h⟩)
    g hg
  refine ⟨?_, ?_⟩
  · refine (hd.1.image Subtype.val).subset ?_
    rintro q ⟨hq, hNeInProof⟩
    exact ⟨⟨q, hq⟩, hNeInProof, rfl⟩
  · rw [← finsum_subtype_eq_finsum_cond (f := fun q : Pt α × PadicAlgCl p => primrecSucc ((H q.1).u q.2 g))
      (fun q : Pt α × PadicAlgCl p => subalgebraInProof (0 : PadicAlgCl p) q.2)]
    exact hd.2

theorem primrecSuccIff_30 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem primrecSuccIdentity_97 {F : Type} [Field F] (u u' : Valuation F Γ)
    (hu : ∀ g, logLeNatAbs (u g) = 0) (hu' : ∀ g, logLeNatAbs (u' g) = 0) (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1)
    (π π' : F) (hπ : primrecSucc (u π) = 1) (hπ' : primrecSucc (u' π') = 1) : ∀ f, primrecSucc (u f) = primrecSucc (u' f) := by
  have hnz : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → v f ≠ 0 :=
    fun v f hf => (Valuation.ne_zero_iff v).2 hf
  have hmul : ∀ (v : Valuation F Γ) (f g : F), f ≠ 0 → g ≠ 0 →
      primrecSucc (v (f * g)) = primrecSucc (v f) + primrecSucc (v g) := fun v f g hf hg => by
    rw [map_mul]; exact (mulEqPrimrecSucc_12 (hnz v f hf) (hnz v g hg)).2
  have hinv : ∀ (v : Valuation F Γ) (f : F), primrecSucc (v f⁻¹) = -primrecSucc (v f) := fun v f => by
    rw [map_inv₀]; exact (primrecSuccIdentity_88 _).2
  have hpowImpl : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℕ, primrecSucc (v (f ^ n)) = n * primrecSucc (v f) := by
    intro v f hf n
    induction n with
    | zero => simp [primrecSuccIdentity_177.2]
    | succ n ih => rw [pow_succ, hmul v _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  have hMultiplicativeIdentity : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℤ, primrecSucc (v (f ^ n)) = n * primrecSucc (v f) := by
    intro v f hf n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hpowImpl v f hf k]
    · rw [zpow_neg, zpow_natCast, hinv, hpowImpl v f hf k]; ring
  have hnn : ∀ f, f ≠ 0 → (0 ≤ primrecSucc (u f) ↔ 0 ≤ primrecSucc (u' f)) := fun f hf => by
    rw [← primrecSuccIff_30 (hnz u f hf) (hu f),
      ← primrecSuccIff_30 (hnz u' f hf) (hu' f)]
    exact h f
  have hValueNeZero : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; simp [primrecSucc] at hπ
  have hSubtypeDistinct_5 : π' ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ'; simp [primrecSucc] at hπ'
  have hpos : ∀ f, f ≠ 0 → (0 < primrecSucc (u f) ↔ 0 < primrecSucc (u' f)) := fun f hf => by
    have h1 := hnn f⁻¹ (inv_ne_zero hf)
    rw [hinv, hinv] at h1
    constructor
    · intro hf1
      by_contra hn
      have : 0 ≤ -primrecSucc (u' f) := by omega
      have := h1.2 this
      omega
    · intro hf1
      by_contra hn
      have : 0 ≤ -primrecSucc (u f) := by omega
      have := h1.1 this
      omega
  have hn1 : 0 < primrecSucc (u' π) := (hpos π hValueNeZero).1 (by rw [hπ]; norm_num)
  have hLeTransIdentity_3 : 0 < primrecSucc (u π') := (hpos π' hSubtypeDistinct_5).2 (by rw [hπ']; norm_num)
  have honeImpl : primrecSucc (u' π) = 1 := by
    set n := primrecSucc (u' π) with hn
    have hq : π' ^ n / π ≠ 0 := div_ne_zero (zpow_ne_zero _ hSubtypeDistinct_5) hValueNeZero
    have h0Impl : primrecSucc (u' (π' ^ n / π)) = 0 := by
      rw [div_eq_mul_inv, hmul u' _ _ (zpow_ne_zero _ hSubtypeDistinct_5) (inv_ne_zero hValueNeZero), hinv,
        hMultiplicativeIdentity u' π' hSubtypeDistinct_5, hπ']
      ring
    have hgeImpl := (hnn _ hq).2 (by rw [h0Impl])
    have hle : 0 ≤ primrecSucc (u (π' ^ n / π)⁻¹) :=
      (hnn _ (inv_ne_zero hq)).2 (by rw [hinv, h0Impl]; norm_num)
    rw [hinv] at hle
    have h0 : primrecSucc (u (π' ^ n / π)) = 0 := by omega
    rw [div_eq_mul_inv, hmul u _ _ (zpow_ne_zero _ hSubtypeDistinct_5) (inv_ne_zero hValueNeZero), hinv,
      hMultiplicativeIdentity u π' hSubtypeDistinct_5, hπ] at h0
    have : n * primrecSucc (u π') = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
    · exact h
    · omega
  intro f
  by_cases hf : f = 0
  · subst hf; simp [primrecSucc]
  set k := primrecSucc (u f) with hk
  have hq : f / π ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ hValueNeZero)
  have h0 : primrecSucc (u (f / π ^ k)) = 0 := by
    rw [div_eq_mul_inv, hmul u _ _ hf (inv_ne_zero (zpow_ne_zero _ hValueNeZero)), hinv,
      hMultiplicativeIdentity u π hValueNeZero, hπ]
    ring
  have hgeImpl := (hnn _ hq).1 (by rw [h0])
  have hle := (hnn _ (inv_ne_zero hq)).1 (by rw [hinv, h0]; norm_num)
  rw [hinv] at hle
  have h0Impl : primrecSucc (u' (f / π ^ k)) = 0 := by omega
  rw [div_eq_mul_inv, hmul u' _ _ hf (inv_ne_zero (zpow_ne_zero _ hValueNeZero)), hinv,
    hMultiplicativeIdentity u' π hValueNeZero, honeImpl] at h0Impl
  omega

theorem primrecSuccIff_18 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ < 1 ↔ 0 < primrecSucc γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem oneStrictBound_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u u' : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    (hu' : PlaceImpl (PadicAlgCl p) u') (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1) {f : F} (hf : u f < 1) :
    u' f < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hn : ∀ v : Valuation F Γ, v f ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 h0
  have hni : ∀ v : Valuation F Γ, v f⁻¹ ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 (inv_ne_zero h0)
  rw [primrecSuccIff_18 (hn u) (hu.1 f)] at hf
  rw [primrecSuccIff_18 (hn u') (hu'.1 f)]
  have h1 : ¬ u f⁻¹ ≤ 1 := by
    rw [primrecSuccIff_30 (hni u) (hu.1 _), map_inv₀, (primrecSuccIdentity_88 _).2]
    omega
  rw [h, primrecSuccIff_30 (hni u') (hu'.1 _), map_inv₀, (primrecSuccIdentity_88 _).2] at h1
  omega

theorem subNeZeroAlgebraMapEq {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {f : F}
    {c₁ c₂ : PadicAlgCl p} (h₁ : u (f - algebraMap (PadicAlgCl p) F c₁) < 1)
    (h₂ : u (f - algebraMap (PadicAlgCl p) F c₂) < 1) : c₁ = c₂ := by
  by_contra hNeInProof
  have hc := algebraMapEqOne_33 hu (sub_ne_zero.2 (Ne.symm hNeInProof))
  have he : algebraMap (PadicAlgCl p) F (c₂ - c₁) =
      (f - algebraMap (PadicAlgCl p) F c₁) + -(f - algebraMap (PadicAlgCl p) F c₂) := by
    rw [map_sub]; ring
  have hlt : u (algebraMap (PadicAlgCl p) F (c₂ - c₁)) < 1 := by
    rw [he]
    exact Valuation.map_add_lt _ h₁ (by rw [Valuation.map_neg]; exact h₂)
  rw [hc] at hlt
  exact lt_irrefl _ hlt

theorem mapZeroSubZero_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {y : F}
    (hy : y ≠ 0) {c t : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ < 1)
    (h₁ : u (y - algebraMap (PadicAlgCl p) F c) < 1)
    (h₂ : u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1) : False := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at h₁
    have hyi : u y⁻¹ ≤ 1 := by
      have he : y⁻¹ = (y⁻¹ - algebraMap (PadicAlgCl p) F t) + algebraMap (PadicAlgCl p) F t := by
        ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans (max_le h₂.le ?_)
      by_cases ht0Impl : t = 0
      · rw [ht0Impl, map_zero, map_zero]; exact zero_le
      · rw [algebraMapEqOne_33 hu ht0Impl]
    have hn : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
    rw [primrecSuccIff_18 hn (hu.1 y)] at h₁
    rw [primrecSuccIff_30 ((Valuation.ne_zero_iff u).2 (inv_ne_zero hy)) (hu.1 _),
      map_inv₀, (primrecSuccIdentity_88 _).2] at hyi
    omega
  · have hcu := algebraMapEqOne_33 hu hc0
    have hι : algebraMap (PadicAlgCl p) F c ≠ 0 := (octic_map_nonzero _).2 hc0
    have hyuImpl : u y = 1 := by
      have he : y = algebraMap (PadicAlgCl p) F c + (y - algebraMap (PadicAlgCl p) F c) := by ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact h₁), hcu]
    have h₃ : u (y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹) < 1 := by
      have he : y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹ =
          -(y - algebraMap (PadicAlgCl p) F c) * (y⁻¹ * (algebraMap (PadicAlgCl p) F c)⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [he, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hyuImpl, hcu]
      simpa using h₁
    have htc := subNeZeroAlgebraMapEq hu h₂ h₃
    have : ‖t‖ * ‖c‖ = 1 := by rw [htc, ← norm_mul, inv_mul_cancel₀ hc0, norm_one]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [norm_nonneg c]

theorem algebraMapLtOne_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z : F} (H : EtaleCoordinates l D z (0 : PadicAlgCl p))
    (a : PadicAlgCl p) (ha : subalgebraInProof (0 : PadicAlgCl p) a) :
    H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨hplImpl, hz⟩ := H.place a ha
  exact oneStrictBound_126 (hplImpl.1 _) (by rw [hz]; norm_num)

theorem repStrictBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {α : PadicAlgCl p} {x y : F} (q : Quotient (fderivEqMul α))
    (H : EtaleCoordinates l D (adjoinEqA x y (some q : Pt α)) (0 : PadicAlgCl p))
    (hH : H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y (some q : Pt α))) (a : PadicAlgCl p)
    (ha : subalgebraInProof (0 : PadicAlgCl p) a) :
    ∃ ofRealIdentity subIffAsIdeal : PadicAlgCl p, ‖ofRealIdentity - (rep q).1‖ < 1 ∧ ‖subIffAsIdeal - (rep q).2‖ < 1 ∧
      H.u a (x - algebraMap (PadicAlgCl p) F ofRealIdentity) < 1 ∧
      H.u a (y - algebraMap (PadicAlgCl p) F subIffAsIdeal) < 1 := by
  have hz1Impl := algebraMapLtOne_5 H a ha
  obtain ⟨t, ht, hη⟩ := hH.value a ha
  simp only [adjoinEqA] at hz1Impl
  simp only [castAddEqZero] at hη
  split_ifs at hz1Impl hη with hk
  · refine ⟨(rep q).1 + a, (rep q).2 + t, by simpa using ha.1, by simpa using ht, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact hz1Impl
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
  · refine ⟨(rep q).1 + t, (rep q).2 + a, by simpa using ht, by simpa using ha.1, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact hz1Impl

theorem iIdentity_18 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i)) :
    ∀ (i j : Pt α) (a b : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a →
      subalgebraInProof (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b := by
  intro i j a b ha hb h
  have hpi := ((H i).place a ha).1
  have hpj := ((H j).place b hb).1
  have hb1 : ∀ (q : Quotient (fderivEqMul α)) (c : PadicAlgCl p), ‖c - (rep q).2‖ < 1 → ‖c‖ ≤ 1 := by
    intro q c hc
    have := IsUltrametricDist.norm_add_le_max (c - (rep q).2) (rep q).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le hc.le q.out.2.2.2)
  have hij : i = j := by
    rcases i with _ | q <;> rcases j with _ | q'
    · rfl
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value a ha
      obtain ⟨ofRealIdentity, subIffAsIdeal, -, hcyImpl, -, h1⟩ := repStrictBound q' (H (some q')) (hH (some q')) b hb
      have h1Impl := oneStrictBound_33 hpj hpi (fun f => (h f).symm) h1
      exact mapZeroSubZero_2 hpi hy (hb1 q' subIffAsIdeal hcyImpl) ht h1Impl h2
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value b hb
      obtain ⟨ofRealIdentity, subIffAsIdeal, -, hcyImpl, -, h1⟩ := repStrictBound q (H (some q)) (hH (some q)) a ha
      have h1Impl := oneStrictBound_33 hpi hpj h h1
      exact mapZeroSubZero_2 hpj hy (hb1 q subIffAsIdeal hcyImpl) ht h1Impl h2
    · congr 1
      obtain ⟨ofRealIdentity, subIffAsIdeal, hx, hy1, h1, h2⟩ := repStrictBound q (H (some q)) (hH (some q)) a ha
      obtain ⟨upTop, upTop_2, hx', hCoeffIdentity_8, h1Impl, h2'⟩ :=
        repStrictBound q' (H (some q')) (hH (some q')) b hb
      have e1 := subNeZeroAlgebraMapEq hpi h1
        (oneStrictBound_33 hpj hpi (fun f => (h f).symm) h1Impl)
      have e2 := subNeZeroAlgebraMapEq hpi h2
        (oneStrictBound_33 hpj hpi (fun f => (h f).symm) h2')
      subst e1 e2
      apply Quotient.out_equiv_out.1
      exact ⟨normLtOne_25 (by rw [norm_sub_rev]; exact hx) hx',
        normLtOne_25 (by rw [norm_sub_rev]; exact hy1) hCoeffIdentity_8⟩
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := algebraMapLtOne_5 (H i) a ha
  have h2 := algebraMapLtOne_5 (H i) b hb
  exact subNeZeroAlgebraMapEq hpi h1 (oneStrictBound_33 hpj hpi (fun f => (h f).symm) h2)

theorem primrecSuccEqZero_76 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (w : Pt α → Valuation F Γ) (hw : ∀ i : Pt α, (H i).Germ true (w i))
    (hallImpl : ∀ u : Valuation F Γ, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (hdegImpl : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, PlaceImpl (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, primrecSucc (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, PlaceImpl (PadicAlgCl p) v → (∃ f, primrecSucc (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | primrecSucc (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, primrecSucc (u t g) = 0) :
    ∀ g, {i | primrecSucc (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, primrecSucc (w i g) = 0 :=
  primrecSuccEqZero_83 p F D l α x y H w hw
    (gNePadicAlgCl p F D l α x y H (iIdentity_18 p F D l α x y hy H hH) hallImpl hdegImpl)

theorem oneIdentity_388 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem algebraMapEqOne_48 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  oneIdentity_388 ((Valuation.ne_zero_iff u).2 ((octic_map_nonzero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem algebraMapLeOne_27 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_48 hu hc).le

theorem polynomialEqOne {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine algebraMapEqOne_48 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have hdivImpl := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdivImpl; exact hP hdivImpl.symm
    have hdegImpl : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hdivImpl, map_mul, map_mul, ih _ hdegImpl hQ]
    simp [hx]

theorem oneBound_420 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, polynomialEqOne   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (polynomialEqOne        hu hx _ r rfl hr).le

theorem bLtMul {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem oneBound_390 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have hNeInProof : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) hNeInProof (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (oneBound_420 hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact bLtMul (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem primrecSuccEqZero_122 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : primrecSucc (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, primrecSucc]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := oneBound_390 hu           hx hfin g
    have hle' := oneBound_390             hu hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra hNeInProof
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle hNeInProof) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [primrecSucc]
    rfl

theorem aLtOne {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem aStrictBound_4 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem powIdentity_1176 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem primrecSuccIff_59 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (_hl : MaxCondition_5 p l) (hD : NumberFieldSmoothCurveCondition_2 D α x y) (h1 : ‖α‖ ≤ 1) (_h2 : ‖α ^ 3 - 27‖ = 1) (_hF : PairSpaceCondition D)
    (_hE : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i))
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p)) (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (_hP : ∀ i : Pt α, SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i)) :
    ∀ u : Valuation F Γ, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := algebraMapLeOne_27 hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra hNeInProof
      push Not at hNeInProof
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (algebraMapLeOne_27 hu a)))
          (hNeInProof a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(yNeTranscendental p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (primrecSuccEqZero_122 hu hx' hfin g)
    have hlinImpl : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' hlinImpl))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (bLtMul hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨b1Impl, b2Impl, hb1, hb2, hsum, hValuationEqBy_29⟩ := powIdentity_1176 α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) hValuationEqBy_29
    simp only [map_mul, map_neg, map_pow] at hP
    have hprodImpl : (y - algebraMap (PadicAlgCl p) F b1Impl) * (y - algebraMap (PadicAlgCl p) F b2Impl) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have hrestImpl : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (algebraMapLeOne_27 hu a)
        · rw [← map_pow]; exact algebraMapLeOne_27 hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F b1Impl) *
        (y - algebraMap (PadicAlgCl p) F b2Impl)) < 1 := by
      rw [hprodImpl, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hrestImpl) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (algebraMapLeOne_27 hu b))
    obtain ⟨b, hb, hDistEqBy_10⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases aStrictBound_4 (hyb b1Impl) (hyb b2Impl) hlt with h | h
      · exact ⟨b1Impl, hb1, h⟩
      · exact ⟨b2Impl, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : PadicAlgClCarrier α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (fderivEqMul α) := Quotient.mk (fderivEqMul α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := fderivEqMul α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have eyImpl : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [adjoinEqA, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [castAddEqZero, hs, ↓reduceIte]
          rw [eyImpl]; exact hDistEqBy_10
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [adjoinEqA, hs, ↓reduceIte]
          rw [eyImpl]; exact hDistEqBy_10
        · simp only [castAddEqZero, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with ha1Impl | ha1Impl
        · exact hab ⟨ha1Impl, hc.trans (max_le ha1Impl le_rfl)⟩
        · rw [max_eq_left ha1Impl.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos ha1Impl) 2) (sub_pos.2 ha1Impl)]
      have hIfPosIdentity : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have hb0Impl : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hIfPosIdentity; exact absurd hIfPosIdentity (not_lt.2 zero_le_one)
      have hubImpl : u (algebraMap (PadicAlgCl p) F b) = 1 := algebraMapEqOne_48 hu hb0Impl
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (octic_map_nonzero _).2 hb0Impl
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [hubImpl]; exact hDistEqBy_10), hubImpl]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one hIfPosIdentity)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hIfPosIdentity
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, hubImpl, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, hubImpl, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne_27 hu a)) hDistEqBy_10
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, hubImpl, one_mul, div_one, Valuation.map_sub_swap]
        exact hDistEqBy_10
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hlinImpl : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' hlinImpl hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (bLtMul hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply aLtOne (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply aLtOne (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

namespace primrecSuccEqZero_27

theorem transcendentalInProof_52 {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (g : F) (hg : g ∉ Set.range (algebraMap K F)) : Transcendental K g := by
  intro halg
  have hdegImpl := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one K g hdegImpl)
  exact hg ⟨c, hc⟩

theorem trdegEqOne_5 {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) :
    Algebra.trdeg K F = 1 := by
  have hind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.2 hx
  have hb : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]

theorem isAlgebraicInProof_74 {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) (g : F)
    (hg : Transcendental K g) : Algebra.IsAlgebraic K⟮g⟯ F := by
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.2 hg
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [trdegEqOne_5 x hx halg, Cardinal.mk_fintype, Fintype.card_unit,
        Nat.cast_one])
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem transcendentalFiniteDimensional_3 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (g : F)
    (hg : g ∉ Set.range (algebraMap K F)) :
    Transcendental K g ∧ FiniteDimensional K⟮g⟯ F := by
  have hgt := transcendentalInProof_52 g hg
  refine ⟨hgt, ?_⟩
  have halg : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
  have algebraMapSubscheme := isAlgebraicInProof_74 x hx halg g hgt
  let M : IntermediateField K⟮g⟯ F := IntermediateField.adjoin K⟮g⟯ {x}
  have coreInProof_94 : FiniteDimensional K⟮g⟯ M :=
    IntermediateField.adjoin.finiteDimensional (algebraMapSubscheme.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K⟮g⟯ x
  let : Algebra K⟮x⟯ M := ((IntermediateField.inclusion hle).toRingHom : K⟮x⟯ →+* M).toAlgebra
  have : IsScalarTower K⟮x⟯ M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite K⟮x⟯ M F
  exact Module.Finite.trans M F

theorem ratFuncEqAlgebraMap_2 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (hz : Transcendental K z)
    (hfin : FiniteDimensional K⟮z⟯ F) :
    ∃ φ : RatFunc K →+* F, φ RatFunc.X = z ∧ (∀ c : K, φ (algebraMap K (RatFunc K) c) = algebraMap K F c) ∧
      letI := φ.toAlgebra
      FiniteDimensional (RatFunc K) F ∧ finrank (RatFunc K) F = finrank K⟮z⟯ F := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →+* F := (algebraMap K⟮z⟯ F).comp e.toRingEquiv.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · show ((e RatFunc.X : K⟮z⟯) : F) = z
    exact RatFunc.algEquivOfTranscendental_X z hz
  · intro c
    show ((e (algebraMap K (RatFunc K) c) : K⟮z⟯) : F) = algebraMap K F c
    rw [e.commutes]
    rfl
  · let := φ.toAlgebra
    have hr : finrank (RatFunc K) F = finrank K⟮z⟯ F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    exact ⟨Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos), hr⟩

theorem idealEqOne_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
    [FunctionField K F] (P : Ideal (FunctionField.ringOfIntegers K F))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])})
      (FunctionField.ringOfIntegers K F)) :
    P.inertiaDeg K[X] = 1 := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  have := hPp
  have := hPl
  have hSubringGtMvPolynomial : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(X : K[X])})
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(X : K[X])}) P]
  let := Ideal.Quotient.field (Ideal.span {(X : K[X])})
  let := Ideal.Quotient.field P
  have e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃+* K :=
    (Ideal.quotEquivOfEq (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
  have : IsAlgClosed (K[X] ⧸ Ideal.span {(X : K[X])}) := IsAlgClosed.of_ringEquiv K _ e.symm
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem isDedekindDomainEqFinrank_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FunctionField K F] :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])}) (FunctionField.ringOfIntegers K F),
      (Ideal.span {(X : K[X])}).ramificationIdx' P = finrank (RatFunc K) F := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have : Module.Finite K[X] (FunctionField.ringOfIntegers K F) :=
    IsIntegralClosure.finite K[X] (RatFunc K) F _
  have : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  let S := FunctionField.ringOfIntegers K F
  let p := Ideal.span {(X : K[X])}
  let fp : Fintype (p.primesOver S) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p S
  have hh := Finset.sum_subtype (p := fun q => q ∈ p.primesOver S) (F := fp)
    (IsDedekindDomain.primesOverFinset p S)
    (fun _ => IsDedekindDomain.mem_primesOverFinset_iff hp0 _)
    (fun q => q.ramificationIdx K[X] * q.inertiaDeg K[X])
  rw [IsFractionRing.finrank_eq K[X] (RatFunc K) S F]
  refine Eq.trans ?_ (hh.trans hsum)
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  rw [Ideal.ramificationIdx'_eq_ramificationIdx p P hp0, idealEqOne_4 P hP, mul_one]

def toFunToLex_6 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex ((0 : ℝ), k)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((0 : ℝ), a + b) = toLex ((0 : ℝ) + 0, a + b)
    rw [add_zero]

def withZeroMultiplicative_5 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_6)

theorem withZeroEqMultiplicative (k : ℤ) :
    withZeroMultiplicative_5 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem iffWithZeroRecZeroCoe_2 (a b : WithZero (Multiplicative ℤ)) :
    withZeroMultiplicative_5 a ≤ withZeroMultiplicative_5 b ↔ a ≤ b := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [withZeroMultiplicative_5]
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => simp [withZeroMultiplicative_5]
    | coe n =>
      have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
      have hn : (n : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd n) := rfl
      rw [hm, hn, withZeroEqMultiplicative, withZeroEqMultiplicative, WithZero.exp_le_exp,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      simp

theorem primrecSuccIdentity_201 (k : ℤ) : primrecSucc (withZeroMultiplicative_5 (WithZero.exp k)) = -k := by
  simp [primrecSucc, withZeroEqMultiplicative]

theorem valueEqZero_1030 (γ : WithZero (Multiplicative ℤ)) :
    logLeNatAbs (withZeroMultiplicative_5 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs, withZeroMultiplicative_5]
  | coe m =>
    have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hm]
    simp [logLeNatAbs, withZeroEqMultiplicative]

theorem placeEqIdeal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F)) :
    ∃ v : Valuation F Γ, PlaceImpl K v ∧ (∃ f, primrecSucc (v f) = 1) ∧
      (∀ r : FunctionField.ringOfIntegers K F, v r ≤ 1) ∧ (∀ r : FunctionField.ringOfIntegers K F, v r < 1 ↔ r ∈ P.asIdeal) ∧
      primrecSucc (v (algebraMap K[X] F X)) = (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal := by
  classical
  have hmono : Monotone withZeroMultiplicative_5 :=
    fun a b h => (iffWithZeroRecZeroCoe_2 a b).2 h
  have app (x : F) : ((P.valuation F).map ⟨withZeroMultiplicative_5, hmono⟩) x =
      withZeroMultiplicative_5 (P.valuation F x) := rfl
  refine ⟨(P.valuation F).map ⟨withZeroMultiplicative_5, hmono⟩, ⟨fun g => ?_, fun c => ?_⟩, ?_,
    fun r => ?_, fun r => ?_, ?_⟩
  · rw [app]
    exact valueEqZero_1030 _
  · by_cases hc : c = 0
    · simp [hc, primrecSucc]
    · have hR : algebraMap K F c = algebraMap (FunctionField.ringOfIntegers K F) F
          (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
          IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hu : IsUnit (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) :=
        (Polynomial.isUnit_C.2 (Ne.isUnit hc)).map _
      have hnot : algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c) ∉
          P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      rw [hR, app, (P.valuation_eq_one_iff_notMem (K := F)).2 hnot]
      show primrecSucc (withZeroMultiplicative_5 (WithZero.exp 0)) = 0
      rw [primrecSuccIdentity_201, neg_zero]
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
    exact ⟨π, by rw [app, hπ, primrecSuccIdentity_201, neg_neg]⟩
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, app, ← map_one withZeroMultiplicative_5]
    exact hmono (P.valuation_le_one (K := F) r)
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, app, ← map_one withZeroMultiplicative_5, ← not_le,
      iffWithZeroRecZeroCoe_2, not_le]
    exact P.valuation_lt_one_iff_mem (K := F) r
  · have hX : algebraMap K[X] F X = algebraMap (FunctionField.ringOfIntegers K F) F
        (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have hr0 : algebraMap K[X] (FunctionField.ringOfIntegers K F) X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective K F)]
      exact Polynomial.X_ne_zero
    obtain ⟨n, hvImpl⟩ : ∃ n : ℕ,
        P.intValuation (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) =
          WithZero.exp (-(n : ℤ)) := ⟨_, P.intValuation_if_neg hr0⟩
    rw [hX, app, P.valuation_of_algebraMap, hvImpl, primrecSuccIdentity_201, neg_neg]
    have he : (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal = n := by
      apply Ideal.ramificationIdx'_spec
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, hvImpl]
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, hvImpl, WithZero.exp_le_exp]
        push_cast
        omega
    rw [he]

theorem functionFieldIff {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (_hu : PlaceImpl K u) (_hNeInProof : ∃ f, primrecSucc (u f) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F))
    (hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) (hAsIdealIff : ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal) :
    ∀ f, u f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal ∧ f = a / b := by
  intro f
  have hunit : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → u b = 1 := fun b hb =>
    le_antisymm (hR b) (not_lt.mp fun h => hb ((hAsIdealIff b).mp h))
  have hne0 : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → (b : F) ≠ 0 := by
    intro b hb h0
    apply hb
    have hb0Impl : b = 0 := by exact_mod_cast h0
    rw [hb0Impl]
    exact P.asIdeal.zero_mem
  have e : ∀ r : FunctionField.ringOfIntegers K F,
      algebraMap (FunctionField.ringOfIntegers K F) F r = (r : F) := fun r => rfl
  constructor
  · intro hf
    obtain ⟨n, d, hnd | hnd⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) P f
    · rw [e, e] at hnd
      exact ⟨n, d, d.2, eq_div_of_mul_eq (hne0 _ d.2) hnd⟩
    · rw [e, e] at hnd
      by_cases hn : n ∈ P.asIdeal
      · exfalso
        have h1 := congrArg u hnd
        rw [map_mul, hunit _ d.2] at h1
        have h2 : u f * u n < 1 :=
          calc u f * u n ≤ 1 * u n := by gcongr
            _ = u n := one_mul _
            _ < 1 := (hAsIdealIff n).mpr hn
        rw [h1] at h2
        exact lt_irrefl _ h2
      · exact ⟨d, n, hn, eq_div_of_mul_eq (hne0 _ hn) hnd⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [map_div₀, hunit b hb, div_one]
    exact hR a

theorem algebraMapLeOne_53 {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (u : Valuation F Γ) (hu : PlaceImpl K u) (hX : u (algebraMap K[X] F X) ≤ 1) (q : K[X]) :
    u (algebraMap K[X] F q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have e : algebraMap K[X] F (Polynomial.C a) = algebraMap K F a := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
        IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [e]; exact algebraMapLeOne_27 hu a
  | add p q hp hq => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact mul_le_one' h hX

theorem oneBound_279 {K F : Type} [Field K] [Field F] [Algebra K[X] F]
    (u : Valuation F Γ) (fMembership : ∀ q : K[X], u (algebraMap K[X] F q) ≤ 1) (f : F)
    (hf : IsIntegral K[X] f) : u f ≤ 1 := by
  by_contra hf1
  push Not at hf1
  obtain ⟨p, hm, h0⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul] at h0
  have rEqZero : u f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf1)
  have hNeInProof : u (f ^ p.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ rEqZero
  have hlt := Valuation.map_sum_lt u (s := Finset.range p.natDegree)
    (f := fun i => algebraMap K[X] F (p.coeff i) * f ^ i) hNeInProof (by
      intro i hi
      rw [map_mul, map_pow, map_pow]
      calc u (algebraMap K[X] F (p.coeff i)) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (fMembership _)
        _ < u f ^ p.natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact bLtMul (one_lt_pow' hf1 k.succ_ne_zero)
            (pow_ne_zero _ rEqZero))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt


theorem functionFieldIffAsIdeal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : PlaceImpl K u) (hNeInProof : ∃ f, primrecSucc (u f) ≠ 0)
    (hX : u (algebraMap K[X] F X) ≤ 1) :
    (∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F), ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal := by
  have fMembership := algebraMapLeOne_53 u hu hX
  have hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1 :=
    fun r => oneBound_279 u fMembership r r.2
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg0, hg⟩ : ∃ g : F, g ≠ 0 ∧ u g < 1 := by
    obtain ⟨f, hf⟩ := hNeInProof
    have rEqZero : f ≠ 0 := by rintro rfl; simp [primrecSucc] at hf
    have hf1 : u f ≠ 1 := by intro h; rw [h] at hf; exact hf primrecSuccIdentity_177.2
    rcases lt_or_gt_of_ne hf1 with h | h
    · exact ⟨f, rEqZero, h⟩
    · refine ⟨f⁻¹, inv_ne_zero rEqZero, ?_⟩
      apply aLtOne (b := u f)
      rw [← map_mul, inv_mul_cancel₀ rEqZero, map_one, one_mul]
      exact h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FunctionField.ringOfIntegers K F)) g
  have hb0Impl : (b : FunctionField.ringOfIntegers K F) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbF : ((b : FunctionField.ringOfIntegers K F) : F) ≠ 0 := by
    intro h; apply hb0Impl; exact Subtype.ext h
  have hab' : g * ((b : FunctionField.ringOfIntegers K F) : F) = (a : F) := hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0
    have : g * ((b : FunctionField.ringOfIntegers K F) : F) = 0 := by rw [hab']; rfl
    exact (mul_eq_zero.1 this).resolve_right hbF
  have ha : u (a : F) < 1 := by
    rw [← hab', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _)) hg
  let P : Ideal (FunctionField.ringOfIntegers K F) :=
    { carrier := {r | u (r : F) < 1}, add_mem' := fun {x y} hx hy => by
        show u ((x : F) + (y : F)) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by show u ((0 : FunctionField.ringOfIntegers K F) : F) < 1; simp
      smul_mem' := fun c x hx => by
        show u ((c : F) * (x : F)) < 1
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR c)) hx }
  have primeInProof_32 : P.IsPrime :=
    { ne_top' := by
        rw [Ideal.ne_top_iff_one]
        show ¬ u ((1 : FunctionField.ringOfIntegers K F) : F) < 1
        simp
      mem_or_mem' := fun {x y} hxy => by
        have h : u (x : F) * u (y : F) < 1 := by
          rw [← map_mul]; exact hxy
        exact aStrictBound_4 (hR x) (hR y) h }
  have hPb : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩
  exact ⟨⟨P, primeInProof_32, hPb⟩, fun r => Iff.rfl⟩

theorem iffValuationNeZeroIff_3 {F : Type} [Field F] (u v : Valuation F Γ)
    (hu : ∀ g, logLeNatAbs (u g) = 0) (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (h : ∀ f, u f ≤ 1 ↔ v f ≤ 1)
    (π π' : F) (hπ : primrecSucc (u π) = 1) (hπ' : primrecSucc (v π') = 1) (f : F) : u f < 1 ↔ v f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [primrecSuccIff_18 ((Valuation.ne_zero_iff u).2 hf) (hu f),
    primrecSuccIff_18 ((Valuation.ne_zero_iff v).2 hf) (hvImpl f),
    primrecSuccIdentity_97 u v hu hvImpl h π π' hπ hπ' f]

theorem algebraMapEqFinrank_13 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (T : Type) (u : T → Valuation F Γ) (hP : ∀ t, PlaceImpl K (u t))
    (h1 : ∀ t, ∃ f, primrecSucc (u t f) = 1) (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, PlaceImpl K v → (∃ f, primrecSucc (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    {t | u t (algebraMap K[X] F X) < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t (algebraMap K[X] F X) < 1), primrecSucc (u t (algebraMap K[X] F X)) =
        (finrank (RatFunc K) F : ℤ) := by
  classical
  set submoduleExpIdentity_4 : F := algebraMap K[X] F X with hFDivisibility
  set I : Ideal K[X] := Ideal.span {(X : K[X])} with hI
  have hIm : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hIntegrableGt_2 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have hRingOfIntegers_2 : submoduleExpIdentity_4 ≠ 0 := by
    rw [hFDivisibility, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact (octic_map_nonzero _).2 ((map_ne_zero_iff _
      (IsFractionRing.injective K[X] (RatFunc K))).2 Polynomial.X_ne_zero)
  have hSubmoduleMembership_4 : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F, RingHom.coe_comp]
    exact (algebraMap (RatFunc K) F).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  have : FaithfulSMul K[X] F := (faithfulSMul_iff_algebraMap_injective K[X] F).2 hSubmoduleMembership_4
  have : Module.IsTorsionFree K[X] F := inferInstance
  have : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Subalgebra.instIsTorsionFree _
  have hNeInProof : ∀ t, ∃ f, primrecSucc (u t f) ≠ 0 := fun t => by
    obtain ⟨f, hf⟩ := h1 t; exact ⟨f, by rw [hf]; exact one_ne_zero⟩
  have hF : ∀ t, u t submoduleExpIdentity_4 < 1 → (∀ r : FunctionField.ringOfIntegers K F, u t r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F),
        ∀ r : FunctionField.ringOfIntegers K F, u t r < 1 ↔ r ∈ P.asIdeal :=
    fun t ht => functionFieldIffAsIdeal (u t) (hP t) (hNeInProof t) ht.le
  choose P hEvalGtElim using fun t (ht : u t submoduleExpIdentity_4 < 1) => (hF t ht).2
  let IsAlgClosedIntegralCondition : FunctionField.ringOfIntegers K F := algebraMap K[X] _ X
  have hXR : ((IsAlgClosedIntegralCondition : FunctionField.ringOfIntegers K F) : F) = submoduleExpIdentity_4 := rfl
  have hAsIdealIdentity_4 : ∀ t (ht : u t submoduleExpIdentity_4 < 1), IsAlgClosedIntegralCondition ∈ (P t ht).asIdeal := fun t ht =>
    (hEvalGtElim t ht IsAlgClosedIntegralCondition).1 (by rw [hXR]; exact ht)
  have hmem : ∀ t (ht : u t submoduleExpIdentity_4 < 1),
      (P t ht).asIdeal ∈
        IsDedekindDomain.primesOverFinset I (FunctionField.ringOfIntegers K F) := by
    intro t ht
    rw [IsDedekindDomain.mem_primesOverFinset_iff hIntegrableGt_2]
    refine ⟨(P t ht).isPrime, ⟨?_⟩⟩
    refine hIm.eq_of_le ((P t ht).isPrime.comap _).ne_top ?_
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hAsIdealIdentity_4 t ht
  have hring : ∀ t (ht : u t submoduleExpIdentity_4 < 1) f, u t f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F,
      b ∉ (P t ht).asIdeal ∧ f = a / b := fun t ht =>
    functionFieldIff (u t) (hP t) (hNeInProof t) (P t ht) (hF t ht).1 (hEvalGtElim t ht)
  have subgroupZMod_3 : ∀ t (ht : u t submoduleExpIdentity_4 < 1),
      primrecSucc (u t submoduleExpIdentity_4) = (I.ramificationIdx' (P t ht).asIdeal : ℤ) := by
    intro t ht
    obtain ⟨v, mvPolynomialInProof_37, ⟨pairIdentity, rEqZero⟩, aevalPderiv_4, hValuationLtOne_3, hMvPolynomialPairIdentity_2⟩ := placeEqIdeal (K := K) (F := F) (P t ht)
    have hMvPolynomialIdentity_144 := functionFieldIff v mvPolynomialInProof_37 ⟨pairIdentity, by rw [rEqZero]; exact one_ne_zero⟩ (P t ht) aevalPderiv_4 hValuationLtOne_3
    have hValuationIff : ∀ f, u t f ≤ 1 ↔ v f ≤ 1 := fun f => by rw [hring t ht f, hMvPolynomialIdentity_144 f]
    obtain ⟨π, hπ⟩ := h1 t
    rw [primrecSuccIdentity_97 (u t) v (hP t).1 mvPolynomialInProof_37.1 hValuationIff π pairIdentity hπ rEqZero submoduleExpIdentity_4, hMvPolynomialPairIdentity_2]
  let g : T → Ideal (FunctionField.ringOfIntegers K F) :=
    fun t => if ht : u t submoduleExpIdentity_4 < 1 then (P t ht).asIdeal else ⊥
  have hg : ∀ t (ht : u t submoduleExpIdentity_4 < 1), g t = (P t ht).asIdeal := fun t ht => by
    simp only [g, dite_eq_left ht]
  have hinj : ∀ t (ht : u t submoduleExpIdentity_4 < 1) t' (ht' : u t' submoduleExpIdentity_4 < 1), g t = g t' → t = t' := by
    intro t ht t' ht' he
    rw [hg t ht, hg t' ht'] at he
    apply hd
    intro f
    rw [hring t ht f, hring t' ht' f, he]
  have hfin : {t | u t submoduleExpIdentity_4 < 1}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((IsDedekindDomain.primesOverFinset I
      (FunctionField.ringOfIntegers K F)).finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hg t ht]; exact hmem t ht
    · intro t ht t' ht' he; exact hinj t ht t' ht' he
  refine ⟨hfin, ?_⟩
  have hC := congrArg (Nat.cast : ℕ → ℤ) (isDedekindDomainEqFinrank_2 (K := K) (F := F))
  push_cast at hC
  rw [← hC]
  change ∑ᶠ t ∈ {t | u t submoduleExpIdentity_4 < 1}, primrecSucc (u t submoduleExpIdentity_4) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_bij (fun t _ => g t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : u t submoduleExpIdentity_4 < 1 := hfin.mem_toFinset.1 ht
    rw [hg t ht']; exact hmem t ht'
  · intro t ht t' ht' he
    exact hinj t (hfin.mem_toFinset.1 ht) t' (hfin.mem_toFinset.1 ht') he
  · intro Q hQ
    have hIsOpenEqErase := (IsDedekindDomain.mem_primesOverFinset_iff hIntegrableGt_2 _).1 hQ
    have hQp : Q.IsPrime := hIsOpenEqErase.1
    have hQl : I = Q.under K[X] := hIsOpenEqErase.2.1
    have hCoeffEqConstantCoeff : IsAlgClosedIntegralCondition ∈ Q := by
      have : (X : K[X]) ∈ Q.under K[X] := by
        rw [← hQl, hI]; exact Ideal.subset_span rfl
      exact this
    have hQb : Q ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at hCoeffEqConstantCoeff
      apply hRingOfIntegers_2; rw [← hXR, hCoeffEqConstantCoeff]; rfl
    let Q' : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F) := ⟨Q, hQp, hQb⟩
    obtain ⟨v, mvPolynomialInProof_37, ⟨pairIdentity, rEqZero⟩, aevalPderiv_4, hValuationLtOne_3, -⟩ := placeEqIdeal (K := K) (F := F) Q'
    obtain ⟨t, ht⟩ := hc v mvPolynomialInProof_37 ⟨pairIdentity, by rw [rEqZero]; exact one_ne_zero⟩
    obtain ⟨π, hπ⟩ := h1 t
    have hlt := iffValuationNeZeroIff_3 v (u t) mvPolynomialInProof_37.1 (hP t).1 ht pairIdentity π rEqZero hπ
    have htX : u t submoduleExpIdentity_4 < 1 := by rw [← hlt, ← hXR]; exact (hValuationLtOne_3 IsAlgClosedIntegralCondition).2 hCoeffEqConstantCoeff
    refine ⟨t, hfin.mem_toFinset.2 htX, ?_⟩
    show g t = Q
    rw [hg t htX]
    ext r
    rw [← hEvalGtElim t htX r, ← hlt]
    exact hValuationLtOne_3 r
  · intro t ht
    rw [hg t (hfin.mem_toFinset.1 ht)]
    exact subgroupZMod_3 t (hfin.mem_toFinset.1 ht)

theorem leAntisymmIntermediateFieldEq {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) :
    K⟮g⁻¹⟯ = K⟮g⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K g⁻¹)

theorem primrecSuccEqFinrank {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, PlaceImpl K (u t)) (h1 : ∀ t, ∃ f, primrecSucc (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, PlaceImpl K v → (∃ f, primrecSucc (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1)
    (z : F) (hz : z ∉ Set.range (algebraMap K F)) :
    {t | u t z < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t z < 1), primrecSucc (u t z) = (finrank K⟮z⟯ F : ℤ) := by
  obtain ⟨hzt, hzf⟩ := transcendentalFiniteDimensional_3 x hx hfin z hz
  obtain ⟨φ, hMvPolynomialEqMkQ, hφc, hφ⟩ := ratFuncEqAlgebraMap_2 z hzt hzf
  let : Algebra (RatFunc K) F := φ.toAlgebra
  obtain ⟨hfd, hrk⟩ := hφ
  let : Algebra K[X] F :=
    ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  have : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (hφc c).symm)
  have : FunctionField K F := hfd
  have hX : algebraMap K[X] F X = z := by
    show φ (algebraMap K[X] (RatFunc K) X) = z
    rw [RatFunc.algebraMap_X, hMvPolynomialEqMkQ]
  have hG := algebraMapEqFinrank_13 T u hP h1 hd hc
  rw [hX, hrk] at hG
  exact hG

theorem primrecSuccEqZero_124 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, PlaceImpl K (u t)) (h1 : ∀ t, ∃ f, primrecSucc (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, PlaceImpl K v → (∃ f, primrecSucc (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    ∀ g : F, g ≠ 0 → {t | primrecSucc (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, primrecSucc (u t g) = 0 := by
  intro g hg0
  by_cases hgcImpl : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := hgcImpl
    have h0 : ∀ t, primrecSucc (u t (algebraMap K F c)) = 0 := fun t => (hP t).2 c
    simp [h0]
  have hContinuousEqContinuousFderiv_2 : g⁻¹ ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, hc'⟩
    exact hgcImpl ⟨c⁻¹, by rw [map_inv₀, hc', inv_inv]⟩
  obtain ⟨hA, hsA⟩ := primrecSuccEqFinrank x hx hfin T u hP h1 hd hc g hgcImpl
  obtain ⟨hB, hsB⟩ := primrecSuccEqFinrank x hx hfin T u hP h1 hd hc g⁻¹ hContinuousEqContinuousFderiv_2
  rw [leAntisymmIntermediateFieldEq] at hsB
  have hinv : ∀ t, primrecSucc (u t g⁻¹) = -primrecSucc (u t g) := fun t => by
    rw [map_inv₀]; exact (primrecSuccIdentity_88 _).2
  have hlt : ∀ t, u t g < 1 ↔ 0 < primrecSucc (u t g) := fun t =>
    primrecSuccIff_18 ((Valuation.ne_zero_iff _).2 hg0) ((hP t).1 g)
  have hlt' : ∀ t, u t g⁻¹ < 1 ↔ primrecSucc (u t g) < 0 := fun t => by
    rw [primrecSuccIff_18 ((Valuation.ne_zero_iff _).2 (inv_ne_zero hg0)) ((hP t).1 _),
      hinv]
    omega
  have hsetImpl : {t | primrecSucc (u t g) ≠ 0} = {t | u t g < 1} ∪ {t | u t g⁻¹ < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, hlt, hlt']
    omega
  refine ⟨hsetImpl ▸ hA.union hB, ?_⟩
  have hdis : Disjoint {t | u t g < 1} {t | u t g⁻¹ < 1} := by
    rw [Set.disjoint_left]
    intro t h h'
    have a := (hlt t).1 h
    have b := (hlt' t).1 h'
    omega
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ ({t | u t g < 1} ∪ {t | u t g⁻¹ < 1})
    (fun t ht => by simp only [Set.mem_univ, true_iff, ← hsetImpl]; exact ht),
    finsum_mem_union hdis hA hB]
  have eB : ∑ᶠ t ∈ {t | u t g⁻¹ < 1}, primrecSucc (u t g) = -∑ᶠ t ∈ {t | u t g⁻¹ < 1}, primrecSucc (u t g⁻¹) := by
    rw [← finsum_mem_neg_distrib _ hB]
    exact finsum_mem_congr rfl (fun t _ => by rw [hinv, neg_neg])
  rw [eB]
  simp only [Set.mem_ofPred_eq]
  rw [hsA, hsB]
  ring

end primrecSuccEqZero_27


theorem primrecSuccEqZero_27 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : MaxCondition_5 p l) (hD : NumberFieldSmoothCurveCondition_2 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : PairSpaceCondition D)
    (hE : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i))
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p)) (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (hP : ∀ i : Pt α, SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i))
    (w : Pt α → Valuation F Γ) (hw : ∀ i : Pt α, (H i).Germ true (w i)) (_hwa : ∀ i : Pt α, IsHomogeneousSubalgebraCondition p (w i) ((H i).δ 0))
    (_hwv : ∀ (i : Pt α) g, ∃ t : PadicAlgCl p, logLeNatAbs (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (_hwr : ∀ (i : Pt α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, {i | primrecSucc (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, primrecSucc (w i g) = 0 := by
  have hA := yNeTranscendental p F D α x y hD
  exact primrecSuccEqZero_76 p F D l α x y hA.1 H hH w hw
    (primrecSuccIff_59 p F D l α x y hl hD h1 h2 hF hE H hH hP)
    (fun T u hAsIdealIff hUnitsGt hdu hcu => primrecSuccEqZero_27.primrecSuccEqZero_124 x hD.free
      (Module.finite_of_finrank_eq_succ hA.2.2.2.1) T u hAsIdealIff hUnitsGt hdu hcu)

theorem primrecSuccIff_33 {γ : Γ} (h : γ ≠ 0) :
    γ ≤ 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 ≤ primrecSucc γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    change Multiplicative.toAdd m ≤ (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.le_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ ≤ (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem primrecSuccIff_47 {γ : Γ} (h : γ ≠ 0) :
    γ < 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    change Multiplicative.toAdd m < (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.lt_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ < (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem valuationLtOne_172 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : MaxCondition_5 p l) (hD : NumberFieldSmoothCurveCondition_2 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : PairSpaceCondition D)
    (hE : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i))
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p)) (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (hP : ∀ i : Pt α, SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i))
    (w : Pt α → Valuation F Γ) (hw : ∀ i : Pt α, (H i).Germ true (w i)) (hwa : ∀ i : Pt α, IsHomogeneousSubalgebraCondition p (w i) ((H i).δ 0))
    (hwv : ∀ (i : Pt α) g, ∃ t : PadicAlgCl p, logLeNatAbs (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : Pt α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, (∀ i, w i g ≤ 1) → ∃ c : PadicAlgCl p, valuationInProof_5 (w none) (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  have hEi := fun i => padicAlgClLeOne p F D l (adjoinEqA x y i) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i) (hE i) (H i) (hH i) (w i)
    (hw i)
  have hG := algebraMapPadicAlgClEq p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  have hS := primrecSuccEqZero_27 p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  intro g hg
  by_cases hlt : logLeNatAbs (w none g) < 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact valuationLtOne_106 (w none) hlt
  obtain ⟨t, ht⟩ := hwr none g (hg none)
  refine ⟨t, ?_⟩
  by_cases h0 : g - algebraMap (PadicAlgCl p) F t = 0
  · rw [h0, valuationIdentity_203, map_zero, map_zero]
    exact zero_lt_one
  apply valuationLtOne_106
  by_contra hnl
  have hn0Impl : w none (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 h0
  obtain ⟨hAlgebraMapNeZero, subgroupZMod_3⟩ : logLeNatAbs (w none (g - algebraMap (PadicAlgCl p) F t)) = 0 ∧
      0 < primrecSucc (w none (g - algebraMap (PadicAlgCl p) F t)) := by
    rcases (primrecSuccIff_47 hn0Impl).1 ht with h3 | h3
    · exact absurd h3 hnl
    · exact h3
  have subIff_4 : w none (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    have := (w none).map_sub g (g - algebraMap (PadicAlgCl p) F t)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le (hg none) ht.le)
  have hti : ∀ i, w i (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro i
    by_cases ht0Impl : algebraMap (PadicAlgCl p) F t = 0
    · rw [ht0Impl, map_zero]; exact zero_le
    have hn1 : w none (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 ht0Impl
    have hni : w i (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 ht0Impl
    have hle : logLeNatAbs (w none (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      rcases (primrecSuccIff_33 hn1).1 subIff_4 with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have heq : logLeNatAbs (w i (algebraMap (PadicAlgCl p) F t)) =
        logLeNatAbs (w none (algebraMap (PadicAlgCl p) F t)) := by
      rw [((hEi i).1 t).1, ((hEi none).1 t).1]
    rw [primrecSuccIff_33 hni, heq, ((hEi i).1 t).2]
    rcases hle.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, le_rfl⟩
  have hnn : ∀ i, 0 ≤ primrecSucc (w i (g - algebraMap (PadicAlgCl p) F t)) := by
    intro i
    have hle : w i (g - algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      ((w i).map_sub _ _).trans (max_le (hg i) (hti i))
    have hni : w i (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 h0
    have hli : logLeNatAbs (w i (g - algebraMap (PadicAlgCl p) F t)) = 0 := by
      rw [hG i none]; exact hAlgebraMapNeZero
    rcases (primrecSuccIff_33 hni).1 hle with h3 | h3
    · rw [hli] at h3; exact absurd h3 (lt_irrefl 0)
    · exact h3.2
  have hpos := finsum_pos (f := fun i => primrecSucc (w i (g - algebraMap (PadicAlgCl p) F t))) hnn
    ⟨none, subgroupZMod_3⟩ (hS _).1
  rw [(hS _).2] at hpos
  exact lt_irrefl 0 hpos

theorem multiplicativeIdentity_18 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_neg]
    rfl

theorem algebraMapEqOne_57 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  rw [multiplicativeIdentity_18 _ h0, hu.1, hu.2 c, neg_zero]
  rfl

theorem algebraMapLeOne_56 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_57 hu hc).le

theorem oneStrictBound_114 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {g : F} (subgroupZMod_3 : primrecSucc (u g) = 1) : u g < 1 := by
  have h0 : u g ≠ 0 := by
    intro h; rw [h] at subgroupZMod_3; simp [primrecSucc] at subgroupZMod_3
  rw [multiplicativeIdentity_18 _ h0, hu.1 g, subgroupZMod_3, show (1 : Γ) = ((Multiplicative.ofAdd
    (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

theorem mulLtOne_16 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b ≤ 1) : u (a * b) < 1 := by
  rw [map_mul]
  calc u a * u b ≤ u a * 1 := mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact ha

theorem subLtOne_39 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b < 1) : u (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact u.map_add_lt ha (by rwa [Valuation.map_neg])

theorem addLeOne_8 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a + b) ≤ 1 :=
  (u.map_add a b).trans (max_le ha hb)

theorem mulLeOne_34 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem powLtOne_11 {F : Type} [Field F] {u : Valuation F Γ} {s t : F} (hs : u s ≤ 1)
    (ht : u t ≤ 1) (h : u (s - t) < 1) : ∀ n : ℕ, u (s ^ n - t ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have e : s ^ (n + 1) - t ^ (n + 1) = (s ^ n - t ^ n) * s + (s - t) * t ^ n := by ring
    rw [e]
    refine u.map_add_lt (mulLtOne_16 (powLtOne_11 hs ht h n) hs)
      (mulLtOne_16 h ?_)
    rw [map_pow]; exact pow_le_one' ht n

theorem aevalLtOne_6 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1) (q : K[X]) :
    u (aeval s q - algebraMap K F (q.eval s1)) < 1 := by
  have hs : u s ≤ 1 := by
    have e : s = (s - algebraMap K F s1) + algebraMap K F s1 := by ring
    rw [e]; exact addLeOne_8 h.le (algebraMapLeOne_56 hu s1)
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : aeval s (P + Q) - algebraMap K F ((P + Q).eval s1) =
        (aeval s P - algebraMap K F (P.eval s1)) + (aeval s Q - algebraMap K F (Q.eval s1)) := by
      rw [map_add, eval_add, map_add]; ring
    rw [e]; exact u.map_add_lt hP hQ
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, ← mul_sub, mul_comm]
    exact mulLtOne_16 (powLtOne_11 hs (algebraMapLeOne_56 hu s1) h n)
      (algebraMapLeOne_56 hu c)

theorem aevalLeOne_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1)
    (q : K[X]) : u (aeval s q) ≤ 1 := by
  have e : aeval s q = (aeval s q - algebraMap K F (q.eval s1)) + algebraMap K F (q.eval s1) := by
    ring
  rw [e]
  exact addLeOne_8 (aevalLtOne_6 hu h q).le (algebraMapLeOne_56 hu _)

theorem primrecSuccEqZero_47 {F : Type} [Field F] {u : Valuation F Γ} {g : F} (h1 : u g ≤ 1)
    (h2 : u g⁻¹ ≤ 1) : primrecSucc (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, primrecSucc]
  have hp : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h3 : u g = 1 := by
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have h4 := mul_le_mul_right h2 (u g)
    rw [hp, mul_one] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h4 hlt)
  rw [h3]
  rfl

theorem oneBound_321 {K F : Type} [Field K] [Field F] [Algebra K F] (s : F)
    (hs : 0 < Module.finrank K⟮s⟯ F) (h : F) :
    ∃ R : Finset K, ∀ u : Valuation F Γ, PlaceImpl K u → ∀ s1 : K, s1 ∉ R →
      u (s - algebraMap K F s1) < 1 → u h ≤ 1 := by
  have : Module.Finite K⟮s⟯ F := Module.finite_of_finrank_pos hs
  have hi : IsIntegral K⟮s⟯ h := IsIntegral.of_finite K⟮s⟯ h
  have hmonImpl : (minpoly K⟮s⟯ h).Monic := minpoly.monic hi
  have logHeightLeFinrank : aeval h (minpoly K⟮s⟯ h) = 0 := minpoly.aeval _ _
  have hn : 0 < (minpoly K⟮s⟯ h).natDegree := minpoly.natDegree_pos hi
  have hValuationIdentity : ∀ j, ∃ r q : K[X], (((minpoly K⟮s⟯ h).coeff j : K⟮s⟯) : F) = aeval s r / aeval s q :=
    fun j => (IntermediateField.mem_adjoin_simple_iff K _).1 ((minpoly K⟮s⟯ h).coeff j).2
  choose r q hrq using hValuationIdentity
  refine ⟨(Finset.range (minpoly K⟮s⟯ h).natDegree).biUnion fun j => (q j).roots.toFinset, ?_⟩
  intro u hu s1 hs1 hu1
  have hcoefImpl : ∀ j ∈ Finset.range (minpoly K⟮s⟯ h).natDegree,
      u (algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff j)) ≤ 1 := by
    intro j hj
    rw [IntermediateField.algebraMap_apply, hrq j, map_div₀]
    by_cases hq : q j = 0
    · simp [hq]
    have hNeInProof : (q j).eval s1 ≠ 0 := by
      intro h0
      exact hs1 (Finset.mem_biUnion.2 ⟨j, hj, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)⟩)
    have hq1Impl : u (aeval s (q j)) = 1 := by
      rw [← algebraMapEqOne_57 hu hNeInProof]
      refine u.map_eq_of_sub_lt ?_
      rw [algebraMapEqOne_57 hu hNeInProof]
      exact aevalLtOne_6 hu hu1 _
    rw [hq1Impl, div_one]
    exact aevalLeOne_10 hu hu1 _
  by_contra hgt
  push Not at hgt
  rw [hmonImpl.as_sum] at logHeightLeFinrank
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at logHeightLeFinrank
  set n := (minpoly K⟮s⟯ h).natDegree with hnd
  have hsum : u (∑ i ∈ Finset.range n, algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff i) * h ^ i) ≤
      u h ^ (n - 1) := by
    apply u.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc _ ≤ 1 * u h ^ i := mul_le_mul_left (hcoefImpl i hi) _
      _ = u h ^ i := one_mul _
      _ ≤ u h ^ (n - 1) := pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
  have heq := eq_neg_of_add_eq_zero_left logHeightLeFinrank
  have h5 : u h ^ (n - 1) * u h ≤ u h ^ (n - 1) * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_one, ← map_pow, heq, Valuation.map_neg]
    exact hsum
  have h6Impl : u h ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hgt))
  exact absurd (le_of_mul_le_mul_left h5 (zero_lt_iff.2 h6Impl)) (not_le.2 hgt)

theorem powIdentity_1135 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {α x1 y1Impl : K} {x y : F}
    (he : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hx : u (x - algebraMap K F x1) < 1) (hy : u (y - algebraMap K F y1Impl) < 1) :
    y1Impl ^ 2 + α * x1 * y1Impl + y1Impl = x1 ^ 3 := by
  by_contra hNeInProof
  have hc : y1Impl ^ 2 + α * x1 * y1Impl + y1Impl - x1 ^ 3 ≠ 0 := sub_ne_zero.2 hNeInProof
  have h1 := algebraMapEqOne_57 hu hc
  have hle := algebraMapLeOne_56 (F := F) hu
  have hxl : u x ≤ 1 := by
    have e : x = (x - algebraMap K F x1) + algebraMap K F x1 := by ring
    rw [e]; exact addLeOne_8 hx.le (hle x1)
  have uniformPoints_2 : u y ≤ 1 := by
    have e : y = (y - algebraMap K F y1Impl) + algebraMap K F y1Impl := by ring
    rw [e]; exact addLeOne_8 hy.le (hle y1Impl)
  have e : algebraMap K F (y1Impl ^ 2 + α * x1 * y1Impl + y1Impl - x1 ^ 3) =
      -((y - algebraMap K F y1Impl) * (y + algebraMap K F y1Impl) +
        ((x - algebraMap K F x1) * y + (y - algebraMap K F y1Impl) * algebraMap K F x1) *
          algebraMap K F α + (y - algebraMap K F y1Impl) -
        (x - algebraMap K F x1) * (x ^ 2 + x * algebraMap K F x1 + algebraMap K F x1 ^ 2)) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination he
  have hlt : u (algebraMap K F (y1Impl ^ 2 + α * x1 * y1Impl + y1Impl - x1 ^ 3)) < 1 := by
    rw [e, Valuation.map_neg]
    refine subLtOne_39 (u.map_add_lt (u.map_add_lt ?_ ?_) hy) ?_
    · exact mulLtOne_16 hy (addLeOne_8 uniformPoints_2 (hle y1Impl))
    · exact mulLtOne_16 (u.map_add_lt (mulLtOne_16 hx uniformPoints_2)
        (mulLtOne_16 hy (hle x1))) (hle α)
    · refine mulLtOne_16 hx (addLeOne_8 (addLeOne_8 ?_
        (mulLeOne_34 hxl (hle x1))) ?_)
      · rw [map_pow]; exact pow_le_one' hxl 2
      · rw [map_pow]; exact pow_le_one' (hle x1) 2
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem subalgebraDistinct_9 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (_hl : MaxCondition_5 p l) (hD : NumberFieldSmoothCurveCondition_2 D α x y) (_h1 : ‖α‖ ≤ 1) (_h2 : ‖α ^ 3 - 27‖ = 1) (_hF : PairSpaceCondition D)
    (_hE : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i))
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p)) (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (_hP : ∀ i : Pt α, SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i)) :
    ∀ g : F, {i : Pt α | ∃ a, subalgebraInProof (0 : PadicAlgCl p) a ∧ primrecSucc ((H i).u a g) ≠ 0}.Finite := by
  intro g
  obtain ⟨-, -, -, hx2, hy3Impl, -⟩ := yNeTranscendental p F D α x y hD
  obtain ⟨hOneBound_74, hCardEqBy_55⟩ := oneBound_321 x (by rw [hx2]; norm_num) g
  obtain ⟨hOneBound_75, hAevalAeval_7⟩ := oneBound_321 x (by rw [hx2]; norm_num) g⁻¹
  obtain ⟨hOneBound_76, hAevalAeval_6⟩ := oneBound_321 y (by rw [hy3Impl]; norm_num) g
  obtain ⟨hOneBound_77, hAevalAeval_8⟩ := oneBound_321 y (by rw [hy3Impl]; norm_num) g⁻¹
  let f : PadicAlgCl p × PadicAlgCl p → Pt α := fun P =>
    if h : P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1 then
      some (Quotient.mk (fderivEqMul α) ⟨P, h⟩) else none
  refine Set.Finite.subset ((((hOneBound_74 ∪ hOneBound_75) ×ˢ (hOneBound_76 ∪ hOneBound_77) : Finset _).finite_toSet.image f).insert
    none) ?_
  rintro (_ | q) ⟨a, ha, subgroupZMod_3⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  have hplImpl := ((H (some q)).place a ha).1
  have key : ∀ x1 y1Impl : PadicAlgCl p,
      (H (some q)).u a (x - algebraMap (PadicAlgCl p) F x1) < 1 →
      (H (some q)).u a (y - algebraMap (PadicAlgCl p) F y1Impl) < 1 →
      ‖x1 - (rep q).1‖ < 1 → ‖y1Impl - (rep q).2‖ < 1 →
      some q ∈ f '' ↑((hOneBound_74 ∪ hOneBound_75) ×ˢ (hOneBound_76 ∪ hOneBound_77)) := by
    intro x1 y1Impl hx hy hx0 hy0
    have hx1 : x1 ∈ hOneBound_74 ∪ hOneBound_75 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact subgroupZMod_3 (primrecSuccEqZero_47 (hCardEqBy_55 _ hplImpl x1 hn.1 hx) (hAevalAeval_7 _ hplImpl x1 hn.2 hx))
    have hy1 : y1Impl ∈ hOneBound_76 ∪ hOneBound_77 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact subgroupZMod_3 (primrecSuccEqZero_47 (hAevalAeval_6 _ hplImpl y1Impl hn.1 hy) (hAevalAeval_8 _ hplImpl y1Impl hn.2 hy))
    have hc := powIdentity_1135 hplImpl hD.eq hx hy
    have hnx : ‖x1‖ ≤ 1 := by
      calc ‖x1‖ = ‖(x1 - (rep q).1) + (rep q).1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x1 - (rep q).1‖ ‖(rep q).1‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hx0.le q.out.2.2.1
    have hny : ‖y1Impl‖ ≤ 1 := by
      calc ‖y1Impl‖ = ‖(y1Impl - (rep q).2) + (rep q).2‖ := by rw [sub_add_cancel]
        _ ≤ max ‖y1Impl - (rep q).2‖ ‖(rep q).2‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hy0.le q.out.2.2.2
    refine ⟨(x1, y1Impl), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx1, hy1⟩), ?_⟩
    have hvImpl : (y1Impl ^ 2 + α * x1 * y1Impl + y1Impl = x1 ^ 3 ∧ ‖x1‖ ≤ 1 ∧ ‖y1Impl‖ ≤ 1) := ⟨hc, hnx, hny⟩
    have hrel : (fderivEqMul α).r ⟨(x1, y1Impl), hvImpl⟩ q.out := ⟨hx0, hy0⟩
    have hq : Quotient.mk (fderivEqMul α) ⟨(x1, y1Impl), hvImpl⟩ = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    dsimp only [f]
    rw [dite_eq_left hvImpl, hq]
  obtain ⟨t, ht, hut⟩ := (hH (some q)).value a ha
  have hz : (H (some q)).u a (adjoinEqA x y (some q : Pt α) - algebraMap (PadicAlgCl p) F a) < 1 :=
    oneStrictBound_114 hplImpl ((H (some q)).place a ha).2
  by_cases hc : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
  · have ez : adjoinEqA x y (some q : Pt α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [adjoinEqA, ite_eq_left hc]
    have eη : castAddEqZero x y (some q : Pt α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [castAddEqZero, ite_eq_left hc]
    refine key ((rep q).1 + a) ((rep q).2 + t) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          adjoinEqA x y (some q : Pt α) - algebraMap (PadicAlgCl p) F a := by
        rw [ez, map_add, sub_sub]
      rw [e]; exact hz
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          castAddEqZero x y (some q : Pt α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · rw [add_sub_cancel_left]; exact ha.1
    · rw [add_sub_cancel_left]; exact ht
  · have ez : adjoinEqA x y (some q : Pt α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [adjoinEqA, ite_eq_right hc]
    have eη : castAddEqZero x y (some q : Pt α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [castAddEqZero, ite_eq_right hc]
    refine key ((rep q).1 + t) ((rep q).2 + a) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          castAddEqZero x y (some q : Pt α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          adjoinEqA x y (some q : Pt α) - algebraMap (PadicAlgCl p) F a := by
        rw [ez, map_add, sub_sub]
      rw [e]; exact hz
    · rw [add_sub_cancel_left]; exact ht
    · rw [add_sub_cancel_left]; exact ha.1

theorem oneIdentity_385 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem algebraMapEqOne_29 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  oneIdentity_385 ((Valuation.ne_zero_iff u).2 ((octic_map_nonzero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem algebraMapLeOne_28 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_29 hu hc).le

theorem polynomialEqOne_9 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine algebraMapEqOne_29 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have hdivImpl := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdivImpl; exact hP hdivImpl.symm
    have hdegImpl : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hdivImpl, map_mul, map_mul, ih _ hdegImpl hQ]
    simp [hx]

theorem oneBound_461 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, polynomialEqOne_9   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (polynomialEqOne_9        hu hx _ r rfl hr).le

theorem bLtMul_2 {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)
end ringOfIntegersInProof
end Arithmetic.PadicValuationGraphs
end
end
