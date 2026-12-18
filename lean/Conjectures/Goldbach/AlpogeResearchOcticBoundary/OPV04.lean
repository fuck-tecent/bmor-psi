import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV03

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.MvPolynomialAeval -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module
namespace ackBoundThin
namespace normLtAlgebraMap_3

theorem algebraMapBound_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (S : Multiset (PadicAlgCl p)) (hS : ∀ γ ∈ S, r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) :
    ∀ x : F, (∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) →
      PadicAlgClMaxCondition z c v r1 r2 (x * (S.map fun γ => z - algebraMap _ F γ).prod) →
      PadicAlgClMaxCondition z c v r1 r2 x := by
  induction S using Multiset.induction_on with
  | empty => intro x _ h; simpa using h
  | cons β S ih =>
    intro x hx h
    have hβ := hS β (Multiset.mem_cons_self β S)
    have hb : subalgebraInProof c β := ⟨lt_of_le_of_lt hβ.2 h2, hc.imp id fun h => lt_of_lt_of_le h hβ.1⟩
    have hNeInProof : z - algebraMap _ F β ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hE.free (by rw [h0]; exact isAlgebraic_algebraMap β)
    have hy : PadicAlgClMaxCondition z c v r1 r2 (x * (z - algebraMap _ F β)) := by
      refine ih (fun γ hγ => hS γ (Multiset.mem_cons_of_mem hγ)) _ ?_ ?_
      · intro b hb' hb1 hb2
        rw [map_mul]
        exact mul_le_one' (hx b hb' hb1 hb2) (algebraMapLeOne_21 (hu b hb') β)
      · simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_comm, mul_left_comm] using h
    rw [← mul_div_cancel_right₀ x hNeInProof]
    refine algebraMapInProof_119 hE hvImpl hu h1 h12 h2 hc _ hy hb hβ.1 hβ.2 ?_
    rw [map_mul]
    calc u β x * u β (z - algebraMap _ F β) ≤ u β (z - algebraMap _ F β) := by
          rw [mul_comm]; exact mul_le_one' le_rfl (hx β hb hβ.1 hβ.2)
      _ < 1 := algebraMapLtOne_34 (hu β hb)


theorem padicAlgClAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) :
    PadicAlgClMaxCondition z c v r1 r2 x := by
  obtain ⟨hC, -, -, hG, -, hMul⟩ := padicAlgClAlgebraMap_2 hE hvImpl h1 h12 h2 hc
  obtain ⟨A, Q, hQ, hPadicAlgCl_37⟩ := padicAlgClNeMvPolynomial hE x
  have hA := mvPolynomialAeval_52 hE hvImpl h1 h12 h2 hc A
  classical
  set f : PadicAlgCl p → F := fun γ => z - algebraMap _ F γ with hf
  set W := Q.roots.filter (fun γ => r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) with hW
  set O := Q.roots.filter (fun γ => ¬ (r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2)) with hO
  have hsplit : (Q.roots.map f).prod = (W.map f).prod * (O.map f).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hW, hO, Multiset.filter_add_not]
  have hQe : aeval z Q = algebraMap _ F Q.leadingCoeff * (Q.roots.map f).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp [f]
  have hQz : aeval z Q ≠ 0 := fun h => hE.free ⟨Q, hQ, h⟩
  rw [hQe, hsplit] at hQz
  have hl : algebraMap _ F Q.leadingCoeff ≠ 0 := left_ne_zero_of_mul hQz
  have hWO : (W.map f).prod * (O.map f).prod ≠ 0 := right_ne_zero_of_mul hQz
  have hWne : (W.map f).prod ≠ 0 := left_ne_zero_of_mul hWO
  have hOne : (O.map f).prod ≠ 0 := right_ne_zero_of_mul hWO
  have hy : x * (W.map f).prod = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A *
      (algebraMap _ F Q.leadingCoeff)⁻¹ * (O.map fun γ => (f γ)⁻¹).prod := by
    rw [hPadicAlgCl_37, hQe, hsplit, Multiset.prod_map_inv]
    field_simp
  have valuationInProof_86 : PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F Q.leadingCoeff)⁻¹ := by
    simpa [map_inv₀] using hC Q.leadingCoeff⁻¹
  have hProdEqBy_2 : PadicAlgClMaxCondition z c v r1 r2 (O.map fun γ => (f γ)⁻¹).prod := by
    refine Multiset.prod_induction _ _ (fun a b ha hb => hMul a b ha hb) ?_ ?_
    · simpa using hC 1
    · intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      have hγ' := (Multiset.mem_filter.1 hγ).2
      have hout : ‖γ‖ < r1 ∨ r2 < ‖γ‖ := by
        rcases le_or_gt r1 ‖γ‖ with hr | hr
        · exact Or.inr (lt_of_not_ge fun hh => hγ' ⟨hr, hh⟩)
        · exact Or.inl hr
      exact hG γ hout
  have hyw : PadicAlgClMaxCondition z c v r1 r2 (x * (W.map f).prod) := by
    rw [hy]
    exact hMul _ _ (hMul _ _ hA valuationInProof_86) hProdEqBy_2
  exact algebraMapBound_40 hE hvImpl hu h1 h12 h2 hc W (fun γ hγ => (Multiset.mem_filter.1 hγ).2) x
    hx hyw

theorem iffWithZeroNeZeroIffExists_3 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) : γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [subringIdentity_59, neg_eq_zero] at subgroupZMod_3
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at hPrimrecSuccEqZero_8
  rw [hLogLeLx, hLogBound_51, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem algebraMapIffNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) ≤ w (algebraMap _ F t') ↔ ‖t‖ ≤ ‖t'‖ := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases ht' : t' = 0
  · subst ht'
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le) (by simpa using ht)
    · intro h
      exact absurd (norm_le_zero_iff.mp h) ht
  rw [iffWithZeroNeZeroIffExists_3 (by simpa using ht) (by simpa using ht') (hw.1 _) (hw.1 _),
    hw.2.1, hw.2.1, Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')]

theorem algebraMapIffNorm_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) < w (algebraMap _ F t') ↔ ‖t‖ < ‖t'‖ := by
  rw [← not_le, ← not_le, algebraMapIffNorm hw]

theorem aevalEqSupport_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = (P.comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (P.coeff n * s ^ n)) := by
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have hq : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (C s * X) = z := by
    simp only [map_zero, sub_zero, map_mul, aeval_C, aeval_X]
    field_simp
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (P.comp (C s * X)) =
      aeval z P := by
    rw [aeval_comp, hq]
  rw [← hz, hw.2.2.1]
  simp only [comp_C_mul_X_coeff]

theorem aevalIffCoeff_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) (t : PadicAlgCl p) :
    w (aeval z P) ≤ w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n ≤ ‖t‖ := by
  rw [aevalEqSupport_16 hw hs, Finset.sup_le_iff]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (algebraMapIffNorm hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_nonneg _
  · intro h n _
    rw [algebraMapIffNorm hw, norm_mul, norm_pow]
    exact h n

theorem aevalIffCoeff_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) {t : PadicAlgCl p}
    (ht : t ≠ 0) :
    w (aeval z P) < w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n < ‖t‖ := by
  have hbot : (⊥ : Γ) < w (algebraMap _ F t) := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have h' : w (algebraMap _ F t) = 0 := h
    simp [ht] at h'
  rw [aevalEqSupport_16 hw hs, Finset.sup_lt_iff hbot]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (algebraMapIffNorm_4 hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_pos_iff.mpr ht
  · intro h n _
    rw [algebraMapIffNorm_4 hw, norm_mul, norm_pow]
    exact h n

theorem algebraMapIdentity_473 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have h := aevalEqSupport_16 hw hs X
  rw [aeval_X, X_comp, support_C_mul_X hs, Finset.sup_singleton, coeff_X_one, one_mul,
    pow_one] at h
  exact h

theorem iffMapDivDivLtOne {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hy : y ≠ 0) : w (x / y) < 1 ↔ w x < w y := by
  have hwy : w y ≠ 0 := by simpa using hy
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hwy)]

theorem i0Bound {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ i0 i1Impl : ℕ, (∀ a, ‖P.coeff a‖ ≤ A) ∧ ‖P.coeff i0‖ = A ∧
      ‖P.coeff i1Impl‖ = A ∧ ∀ a, ‖P.coeff a‖ = A → i0 ≤ a ∧ a ≤ i1Impl := by
  obtain ⟨a0, ha0, hmax⟩ :=
    P.support.exists_max_image (fun a => ‖P.coeff a‖) (support_nonempty.mpr hP)
  have hA : 0 < ‖P.coeff a0‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp ha0)
  have hle : ∀ a, ‖P.coeff a‖ ≤ ‖P.coeff a0‖ := by
    intro a
    by_cases ha : a ∈ P.support
    · exact hmax a ha
    · rw [Polynomial.notMem_support_iff.mp ha, norm_zero]
      exact hA.le
  set S := P.support.filter (fun a => ‖P.coeff a‖ = ‖P.coeff a0‖) with hSdef
  have hS : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, rfl⟩⟩
  refine ⟨‖P.coeff a0‖, hA, S.min' hS, S.max' hS, hle, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    (Finset.mem_filter.mp (S.max'_mem hS)).2, fun a ha => ?_⟩
  have haS : a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h0 => ?_, ha⟩
    rw [h0, norm_zero] at ha
    linarith
  exact ⟨S.min'_le a haS, S.le_max' a haS⟩

theorem coeffEqMul_6 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hAB : 0 < A * B) {i j : ℕ} (hPi : ‖P.coeff i‖ = A) (hQj : ‖Q.coeff j‖ = B)
    (hlt : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j), x ≠ (i, j) →
      ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ < A * B) :
    ‖(P * Q).coeff (i + j)‖ = A * B := by
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hOneBound_24 : ‖P.coeff i * Q.coeff j‖ = A * B := by rw [norm_mul, hPi, hQj]
  have hrestImpl : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      P.coeff x.1 * Q.coeff x.2‖ < A * B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty
      with h | h
    · rw [h, Finset.sum_empty, norm_zero]
      exact hAB
    · obtain ⟨x, hx, hx'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
        (fun x => P.coeff x.1 * Q.coeff x.2)
      obtain ⟨hNeInProof, hxm⟩ := Finset.mem_erase.mp hx
      refine hx'.trans_lt ?_
      rw [norm_mul]
      exact hlt x hxm hNeInProof
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hOneBound_24]; exact hrestImpl.ne'),
    hOneBound_24, max_eq_left hrestImpl.le]

theorem coeffLeMul_19 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hA : 0 ≤ A) (hP : ∀ a, ‖P.coeff a‖ ≤ A) (hQ : ∀ b, ‖Q.coeff b‖ ≤ B) (N : ℕ) :
    ‖(P * Q).coeff N‖ ≤ A * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQ 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hA

theorem coeffStrictBound_4 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (e : ℕ) (he : ∀ N, N ≠ e → ‖(P * Q).coeff N‖ < ‖(P * Q).coeff e‖) :
    ∃ d, ∀ k, k ≠ d → ‖P.coeff k‖ < ‖P.coeff d‖ := by
  obtain ⟨A, hA, i0, i1Impl, hPle, hi0Impl, hi1, hI0Bound⟩ := i0Bound P hP
  obtain ⟨B, hB, j0Impl, j1Impl, hleInProof, hj0, hj1, hI0Bound_2⟩ := i0Bound Q hQ
  have hAB := mul_pos hA hB
  have hbound := coeffLeMul_19 P Q hA.le hPle hleInProof
  have hToRealEqBy_2 : ∀ a, (a < i0 ∨ i1Impl < a) → ‖P.coeff a‖ < A := fun a ha =>
    lt_of_le_of_ne (hPle a) fun h' => by have := hI0Bound a h'; omega
  have hMaxIdentity_9 : ∀ b, (b < j0Impl ∨ j1Impl < b) → ‖Q.coeff b‖ < B := fun b hb =>
    lt_of_le_of_ne (hleInProof b) fun h' => by have := hI0Bound_2 b h'; omega
  have hCoeffIdentity_87 : ∀ a b, ‖P.coeff a‖ < A → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ ‖P.coeff a‖ * B :=
          mul_le_mul_of_nonneg_left (hleInProof b) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_right h hB
  have hCoeffIdentity_72 : ∀ a b, ‖Q.coeff b‖ < B → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ A * ‖Q.coeff b‖ :=
          mul_le_mul_of_nonneg_right (hPle a) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_left h hA
  have hlowImpl : ‖(P * Q).coeff (i0 + j0Impl)‖ = A * B := by
    refine coeffEqMul_6 P Q hAB hi0Impl hj0 fun x hx hNeInProof => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i0 with h | h | h
    · exact hCoeffIdentity_87 _ _ (hToRealEqBy_2 _ (Or.inl h))
    · exact absurd (Prod.ext h (by dsimp only; omega)) hNeInProof
    · exact hCoeffIdentity_72 _ _ (hMaxIdentity_9 _ (Or.inl (by omega)))
  have hAddBound_17 : ‖(P * Q).coeff (i1Impl + j1Impl)‖ = A * B := by
    refine coeffEqMul_6 P Q hAB hi1 hj1 fun x hx hNeInProof => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i1Impl with h | h | h
    · exact hCoeffIdentity_72 _ _ (hMaxIdentity_9 _ (Or.inr (by omega)))
    · exact absurd (Prod.ext h (by dsimp only; omega)) hNeInProof
    · exact hCoeffIdentity_87 _ _ (hToRealEqBy_2 _ (Or.inr h))
  have e1 : i0 + j0Impl = e := by
    by_contra hNeInProof
    have := he _ hNeInProof
    rw [hlowImpl] at this
    linarith [hbound e]
  have e2 : i1Impl + j1Impl = e := by
    by_contra hNeInProof
    have := he _ hNeInProof
    rw [hAddBound_17] at this
    linarith [hbound e]
  have hii : i0 ≤ i1Impl := (hI0Bound _ hi0Impl).2
  have hjj : j0Impl ≤ j1Impl := (hI0Bound_2 _ hj0).2
  refine ⟨i0, fun k hk => ?_⟩
  rw [hi0Impl]
  refine lt_of_le_of_ne (hPle k) fun h' => hk ?_
  have := hI0Bound k h'
  omega

theorem coeffStrictBound_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hz : z ≠ 0) {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (L M : (PadicAlgCl p)[X]) (m n : ℕ)
    (h : w (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d := by
  have hSubringMemDep : z ^ (m + n) ≠ 0 := pow_ne_zero _ hz
  have heq : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
      aeval z (L * M - X ^ (m + n)) / z ^ (m + n) := by
    simp only [map_sub, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [heq, iffMapDivDivLtOne w hSubringMemDep, map_pow, algebraMapIdentity_473 hw hs,
    show w (algebraMap _ F s) ^ (m + n) = w (algebraMap _ F (s ^ (m + n))) by
      rw [map_pow, map_pow],
    aevalIffCoeff_2 hw hs _ (pow_ne_zero _ hs)] at h
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hE : ∀ N, ‖(L * M).coeff N - if N = m + n then 1 else 0‖ * ‖s‖ ^ N < ‖s‖ ^ (m + n) := by
    intro N
    have := h N
    rwa [coeff_sub, coeff_X_pow, norm_pow] at this
  have hdiag : ‖(L * M).coeff (m + n)‖ = 1 := by
    have h1 := hE (m + n)
    rw [ite_eq_left rfl] at h1
    have h2 : ‖(L * M).coeff (m + n) - 1‖ < 1 := by
      have hp : 0 < ‖s‖ ^ (m + n) := pow_pos hs0 _
      nlinarith
    have h3 : (L * M).coeff (m + n) = 1 + ((L * M).coeff (m + n) - 1) := by ring
    rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne'),
      norm_one, max_eq_left h2.le]
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hsn : s ∈ nonZeroDivisors (PadicAlgCl p) := mem_nonZeroDivisors_of_ne_zero hs
  have hPQ : L.comp (C s * X) * M.comp (C s * X) = (L * M).comp (C s * X) :=
    (Polynomial.mul_comp L M _).symm
  obtain ⟨d, hd⟩ := coeffStrictBound_4 (L.comp (C s * X)) (M.comp (C s * X))
    (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn]) (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn])
    (m + n) (by
      intro N hN
      rw [hPQ, comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow,
        hdiag, one_mul]
      have := hE N
      rwa [ite_eq_right hN, sub_zero] at this)
  refine ⟨d, fun k hk => ?_⟩
  have := hd k hk
  rwa [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow] at this

theorem normNeCoeff {p : ℕ} [Fact p.Prime] (L : (PadicAlgCl p)[X])
    {s s' : PadicAlgCl p} (hs0 : 0 < ‖s‖) (hss : ‖s‖ < ‖s'‖) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff i‖ * ‖s‖ ^ i)
    (hj : ∀ k, k ≠ j → ‖L.coeff k‖ * ‖s'‖ ^ k < ‖L.coeff j‖ * ‖s'‖ ^ j) :
    ∃ τ : PadicAlgCl p, ‖s‖ < ‖τ‖ ∧ ‖τ‖ < ‖s'‖ ∧ ∃ k, k ≠ i ∧
      ‖L.coeff k‖ * ‖τ‖ ^ k = ‖L.coeff i‖ * ‖τ‖ ^ i ∧
      ∀ k', ‖L.coeff k'‖ * ‖τ‖ ^ k' ≤ ‖L.coeff i‖ * ‖τ‖ ^ i := by
  have hFinitePlaceIdentity_2 : 0 < ‖s'‖ := hs0.trans hss
  have isIntegralInProof_182 : 0 < ‖L.coeff i‖ := by
    have h1 := hi j hij.symm
    have h2 : 0 ≤ ‖L.coeff j‖ * ‖s‖ ^ j := by positivity
    rcases (norm_nonneg (L.coeff i)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hBInProof_3 : 0 < ‖L.coeff j‖ := by
    have h1 := hj i hij
    have h2 : 0 ≤ ‖L.coeff i‖ * ‖s'‖ ^ i := by positivity
    rcases (norm_nonneg (L.coeff j)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hij' : i < j := by
    by_contra hle
    push Not at hle
    obtain ⟨d, hd⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    have h1 := hi j hij.symm
    have h2 := hj i hij
    rw [hd, pow_add] at h1 h2
    have hpos : 0 < ‖s‖ ^ j := pow_pos hs0 j
    have h1Impl : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s‖ ^ d := by
      rw [hd]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ j) ?_ hpos.le
      linarith
    have h3 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s'‖ ^ d :=
      h1Impl.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss.le d)
        (norm_nonneg _))
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hFinitePlaceIdentity_2 j)
    rw [hd] at h4
    linarith
  have oneLeExpExp : ∀ k, ∃ τ : PadicAlgCl p, i < k → τ ^ (k - i) = L.coeff i / L.coeff k := by
    intro k
    by_cases hk : i < k
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (L.coeff i / L.coeff k)
        (by omega : 0 < k - i)
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose mvPowerSeriesFac hCardIdentity_10 using oneLeExpExp
  set S := L.support.filter (fun k => i < k) with hSdef
  have hjSImpl : j ∈ S :=
    Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp hBInProof_3), hij'⟩
  obtain ⟨mvPolynomialInProof, hMvPolynomialExistsMaxImage, hMvPolynomial_34⟩ := S.exists_min_image (fun k => ‖mvPowerSeriesFac k‖) ⟨j, hjSImpl⟩
  have hnorm : ∀ k ∈ S, ‖L.coeff k‖ * ‖mvPowerSeriesFac k‖ ^ (k - i) = ‖L.coeff i‖ := by
    intro k hk
    obtain ⟨mulIdentity_8, hik⟩ := Finset.mem_filter.mp hk
    have hPowBound_81 : ‖L.coeff k‖ ≠ 0 := norm_ne_zero_iff.mpr (Polynomial.mem_support_iff.mp mulIdentity_8)
    rw [← norm_pow, hCardIdentity_10 k hik, norm_div]
    field_simp
  have hsplit : ∀ (r : ℝ) (a b : ℕ), a ≤ b → r ^ b = r ^ (b - a) * r ^ a := by
    intro r a b hab
    rw [← pow_add, Nat.sub_add_cancel hab]
  obtain ⟨hMemFilter_12, hMemFilter_7⟩ := Finset.mem_filter.mp hMvPolynomialExistsMaxImage
  have hDivMulCancelIdentity : ‖s‖ < ‖mvPowerSeriesFac mvPolynomialInProof‖ := by
    have h1 := hi mvPolynomialInProof (by omega)
    rw [hsplit _ i mvPolynomialInProof hMemFilter_7.le] at h1
    have hCoeffEqNormPosIff : 0 < ‖L.coeff mvPolynomialInProof‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp hMemFilter_12)
    have h2 : ‖L.coeff mvPolynomialInProof‖ * ‖s‖ ^ (mvPolynomialInProof - i) < ‖L.coeff mvPolynomialInProof‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (mvPolynomialInProof - i) := by
      rw [hnorm mvPolynomialInProof hMvPolynomialExistsMaxImage]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ i) ?_ (pow_pos hs0 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (mvPolynomialInProof - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 hCoeffEqNormPosIff.le)
  have hMvPolynomialEqBy_29 : ‖mvPowerSeriesFac mvPolynomialInProof‖ < ‖s'‖ := by
    refine (hMvPolynomial_34 j hjSImpl).trans_lt ?_
    have h1 := hj i hij
    rw [hsplit _ i j hij'.le] at h1
    have h2 : ‖L.coeff j‖ * ‖mvPowerSeriesFac j‖ ^ (j - i) < ‖L.coeff j‖ * ‖s'‖ ^ (j - i) := by
      rw [hnorm j hjSImpl]
      refine lt_of_mul_lt_mul_right (a := ‖s'‖ ^ i) ?_ (pow_pos hFinitePlaceIdentity_2 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (j - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 hBInProof_3.le)
  refine ⟨mvPowerSeriesFac mvPolynomialInProof, hDivMulCancelIdentity, hMvPolynomialEqBy_29, mvPolynomialInProof, by omega, ?_, fun k' => ?_⟩
  · rw [hsplit _ i mvPolynomialInProof hMemFilter_7.le, ← mul_assoc, hnorm mvPolynomialInProof hMvPolynomialExistsMaxImage]
  · rcases lt_trichotomy k' i with h | h | h
    · have h1 := hi k' (by omega)
      rw [hsplit _ k' i h.le] at h1
      have h2 : ‖L.coeff k'‖ < ‖L.coeff i‖ * ‖s‖ ^ (i - k') := by
        refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ k') ?_ (pow_pos hs0 k').le
        linarith
      have h3 : ‖L.coeff k'‖ ≤ ‖L.coeff i‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (i - k') :=
        h2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hDivMulCancelIdentity.le _)
          (norm_nonneg _))
      rw [hsplit _ k' i h.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg (mvPowerSeriesFac mvPolynomialInProof)) k')
      linarith
    · rw [h]
    · by_cases hk' : k' ∈ L.support
      · have hMemFilterIdentity_12 : k' ∈ S := Finset.mem_filter.mpr ⟨hk', h⟩
        have h1 : ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (k' - i) ≤ ‖mvPowerSeriesFac k'‖ ^ (k' - i) :=
          pow_le_pow_left₀ (norm_nonneg _) (hMvPolynomial_34 k' hMemFilterIdentity_12) _
        have h2 : ‖L.coeff k'‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (k' - i) ≤ ‖L.coeff i‖ := by
          rw [← hnorm k' hMemFilterIdentity_12]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        rw [hsplit _ i k' h.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
      · rw [Polynomial.notMem_support_iff.mp hk', norm_zero, zero_mul]
        positivity

theorem normLeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (L M : (PadicAlgCl p)[X]) (m n : ℕ) {r1 r2 : ℝ}
    (hlocMon : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hE.free isAlgebraic_zero
  have hdom : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d :=
    fun s hs h1 h2 => coeffStrictBound_2 hz (hvImpl 0 s hs) hs.2.1 L M m n (hlocMon s hs h1 h2)
  by_cases hW : ∃ s0, IntegralIdentityLogCondition c 0 s0 ∧ r1 ≤ ‖s0‖ ∧ ‖s0‖ ≤ r2
  swap
  · exact ⟨1, one_ne_zero, 0, fun s hs h1 h2 => absurd ⟨s, hs, h1, h2⟩ hW⟩
  obtain ⟨s0, hs0, h01Impl, hAddSubgroupBound⟩ := hW
  obtain ⟨d0, hd0Impl⟩ := hdom s0 hs0 h01Impl hAddSubgroupBound
  have hmax : ∀ x : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖x‖ = ‖x‖ := fun x => by
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  have key : ∀ (mulBoundInProof constantCoeffEqAdd : PadicAlgCl p) (i j : ℕ), IntegralIdentityLogCondition c 0 mulBoundInProof → r1 ≤ ‖mulBoundInProof‖ → IntegralIdentityLogCondition c 0 constantCoeffEqAdd →
      ‖constantCoeffEqAdd‖ ≤ r2 → ‖mulBoundInProof‖ < ‖constantCoeffEqAdd‖ → i ≠ j →
      (∀ k, k ≠ i → ‖L.coeff k‖ * ‖mulBoundInProof‖ ^ k < ‖L.coeff i‖ * ‖mulBoundInProof‖ ^ i) →
      (∀ k, k ≠ j → ‖L.coeff k‖ * ‖constantCoeffEqAdd‖ ^ k < ‖L.coeff j‖ * ‖constantCoeffEqAdd‖ ^ j) → False := by
    intro mulBoundInProof constantCoeffEqAdd i j ha ha1Impl hb hb2 hab hij hi hj
    have hMulBoundEqNormPosIff : 0 < ‖mulBoundInProof‖ := norm_pos_iff.mpr ha.2.1
    obtain ⟨τ, hτ1, hτ2, k, hki, hLeAntisymmIdentity_3, hkle⟩ := normNeCoeff L hMulBoundEqNormPosIff hab hij hi hj
    have hτ : IntegralIdentityLogCondition c 0 τ := by
      refine ⟨Or.inr rfl, norm_pos_iff.mp (hMulBoundEqNormPosIff.trans hτ1), hτ2.trans hb.2.2.1, ?_⟩
      have := ha.2.2.2
      rw [hmax] at this ⊢
      exact this.trans hτ1
    obtain ⟨d', hd'⟩ := hdom τ hτ (ha1Impl.trans hτ1.le) (hτ2.trans_le hb2).le
    by_cases hdi : d' = i
    · subst hdi
      exact absurd hLeAntisymmIdentity_3 (hd' k hki).ne
    · exact absurd (hkle d') (not_le.mpr (hd' i (Ne.symm hdi)))
  have hValuationIff : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∀ k, k ≠ d0 → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d0‖ * ‖s‖ ^ d0 := by
    intro s hs h1 h2
    obtain ⟨d, hd⟩ := hdom s hs h1 h2
    by_cases hdd : d = d0
    · subst hdd
      exact hd
    exfalso
    rcases lt_trichotomy ‖s0‖ ‖s‖ with h | h | h
    · exact key s0 s d0 d hs0 h01Impl hs h2 h (Ne.symm hdd) hd0Impl hd
    · have ha := hd d0 (Ne.symm hdd)
      have hb := hd0Impl d hdd
      rw [h] at hb
      exact lt_asymm ha hb
    · exact key s s0 d d0 hs h1 hs0 hAddSubgroupBound h hdd hd hd0Impl
  have hL0Impl : L.coeff d0 ≠ 0 := by
    intro h0
    have := hd0Impl (d0 + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at this
    exact absurd this (not_lt.mpr (by positivity))
  refine ⟨L.coeff d0, hL0Impl, (d0 : ℤ) - m, fun s hs h1 h2 => ?_⟩
  have hsn : s ≠ 0 := hs.2.1
  have hw := hvImpl 0 s hs
  have hκ : algebraMap _ F (L.coeff d0) ≠ 0 := by simpa using hL0Impl
  have hden : algebraMap _ F (L.coeff d0) * z ^ d0 ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hz)
  have heq : aeval z L / z ^ m / (algebraMap _ F (L.coeff d0) * z ^ ((d0 : ℤ) - m)) - 1 =
      aeval z (L - C (L.coeff d0) * X ^ d0) / (algebraMap _ F (L.coeff d0) * z ^ d0) := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
    field_simp
  rw [heq, iffMapDivDivLtOne _ hden, map_mul, map_pow, algebraMapIdentity_473 hw hsn,
    show v 0 s (algebraMap _ F (L.coeff d0)) * v 0 s (algebraMap _ F s) ^ d0 =
      v 0 s (algebraMap _ F (L.coeff d0 * s ^ d0)) by rw [map_mul, map_pow, map_mul, map_pow],
    aevalIffCoeff_2 hw hsn _ (mul_ne_zero hL0Impl (pow_ne_zero _ hsn))]
  intro N
  rw [coeff_sub, coeff_C_mul_X_pow, norm_mul, norm_pow]
  by_cases hN : N = d0
  · subst hN
    rw [ite_eq_left rfl, sub_self, norm_zero, zero_mul]
    exact mul_pos (norm_pos_iff.mpr hL0Impl) (pow_pos (norm_pos_iff.mpr hsn) _)
  · rw [ite_eq_right hN, sub_zero]
    exact hValuationIff s hs h1 h2 N hN

theorem withZeroNeZeroIffExistsLt_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : logLeNatAbs γ < logLeNatAbs δ) :
    γ < δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have hy : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [logLeNatAbs]
  rw [hx, hy] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem algebraMapDistinct_29 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) {t : PadicAlgCl p} (ht : t ≠ 0) :
    w (algebraMap _ F t) ≠ 0 ∧ logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖ :=
  ⟨(Valuation.ne_zero_iff w).mpr ((octic_map_nonzero (algebraMap _ F)).mpr ht), hw.2.1 t⟩

theorem pushNotLe_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (g : F)
    (hIcoInclusion : PadicAlgClMaxCondition z c v r1 r2 g) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ)
    (hσ : IntegralIdentityLogCondition c a σ) (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hm : r1 = 0 ∨ ‖ρ‖ ≤ ‖a‖)
    (algebraMapInProof_148 : r1 ≤ max ‖a‖ ‖ρ‖) (algebraMapInProof_151 : max ‖a‖ ‖ρ‖ ≤ r2) (hσ1 : r1 ≤ max ‖a‖ ‖σ‖)
    (hσ2 : max ‖a‖ ‖σ‖ ≤ r2) : v a σ g ≤ v a ρ g := by
  by_contra hlt
  push Not at hlt
  have hg0 : v a σ g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  obtain ⟨ε, hε0, hPresheafIdentity⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (logLeNatAbs (v a σ g)))
  have hε : ε ≠ 0 := norm_pos_iff.mp hε0
  have differentiableOnEqExp : Real.log ‖ε‖ < logLeNatAbs (v a σ g) := (Real.log_lt_iff_lt_exp hε0).mpr hPresheafIdentity
  have hPowLePowIffLeftIdentity_2 : v a σ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := algebraMapDistinct_29 (hvImpl a σ hσ) hε
    exact withZeroNeZeroIffExistsLt_4 h1 hg0 (by rw [h2]; exact differentiableOnEqExp)
  have hInvAntiIdentity_2 : v a ρ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := algebraMapDistinct_29 (hvImpl a ρ hρ) hε
    exact withZeroNeZeroIffExistsLt_4 h1 hg0 (by rw [h2]; exact differentiableOnEqExp)
  obtain ⟨L, m, hm0, hL⟩ := hIcoInclusion ε hε
  have realInProof_59 : m = 0 ∨ ‖ρ‖ ≤ ‖a‖ := hm.imp hm0 id
  have hG := aevalBound_11 hE hvImpl L m hσ hρ hNormBound_2 realInProof_59
  have h1 := hL a σ hσ hσ1 hσ2
  have h2 := hL a ρ hρ algebraMapInProof_148 algebraMapInProof_151
  have hMulEqLeTrans_3 : v a ρ (aeval z L / z ^ m) ≤
      max (v a ρ g) (v a ρ (g - aeval z L / z ^ m)) := by
    have := Valuation.map_sub (v a ρ) g (g - aeval z L / z ^ m)
    simpa using this
  have finiteIndexInProof_21 : v a σ g ≤
      max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) := by
    have := Valuation.map_add (v a σ) (g - aeval z L / z ^ m) (aeval z L / z ^ m)
    simpa using this
  have hlast : max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) < v a σ g :=
    max_lt (lt_of_le_of_lt h1 hPowLePowIffLeftIdentity_2)
      (lt_of_le_of_lt (hG.trans hMulEqLeTrans_3) (max_lt hlt (lt_of_le_of_lt h2 hInvAntiIdentity_2)))
  exact lt_irrefl _ (lt_of_le_of_lt finiteIndexInProof_21 hlast)

theorem normZeroOnePosLe {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : ∀ b, subalgebraInProof c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hσ : IntegralIdentityLogCondition c a σ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hinImpl : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  by_cases hc0 : c = 0
  · have ha1Impl : ‖a‖ < 1 := by
      rcases hρ.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact one_pos
    have h0 : (0 : ℝ) ≤ max ‖a‖ ‖ρ‖ := le_max_of_le_left (norm_nonneg a)
    have hIcoInclusion := padicAlgClAlgebraMap hE hvImpl hu le_rfl h0 (max_lt ha1Impl hρ.2.2.1) (Or.inl hc0) g
      (fun b hb _ _ => hg b hb)
    exact pushNotLe_2 hE hvImpl g hIcoInclusion hρ hσ hNormBound_2 (Or.inl rfl) h0 le_rfl
      (le_max_of_le_left (norm_nonneg a)) (max_le_max le_rfl hNormBound_2)
  · obtain ⟨hAdjoinRootIdentity, hTsupportEqBallSubsetBall⟩ := hinImpl.resolve_left hc0
    have ha : subalgebraInProof c a := hρ.1.resolve_right (fun h => by
      rw [h, norm_zero] at hAdjoinRootIdentity
      exact absurd hAdjoinRootIdentity (not_lt.mpr (norm_nonneg _)))
    have e1 : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left hTsupportEqBallSubsetBall
    have e2 : max ‖a‖ ‖σ‖ = ‖a‖ := max_eq_left hAdjoinRootIdentity.le
    have hIcoInclusion := padicAlgClAlgebraMap hE hvImpl hu (norm_nonneg a) le_rfl ha.1
      (Or.inr (ha.2.resolve_left hc0)) g (fun b hb _ _ => hg b hb)
    exact pushNotLe_2 hE hvImpl g hIcoInclusion hρ hσ hNormBound_2 (Or.inr hTsupportEqBallSubsetBall) e1.ge e1.le e2.ge e2.le

theorem withZeroNeZeroIffExistsLe_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : logLeNatAbs γ ≤ logLeNatAbs δ)
    (h2 : primrecSucc γ = 0) (h3 : primrecSucc δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [primrecSucc]
  rw [hLogLeLx, hLogBound_51] at h1
  rw [subringIdentity_59, neg_eq_zero] at h2
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem algebraMapBound_41 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, primrecSucc (w' g) = 0)
    (padicAlgClAlgebraMap_3 : ∀ t : PadicAlgCl p, logLeNatAbs (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply withZeroNeZeroIffExistsLe_4 ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, padicAlgClAlgebraMap_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem algebraMapLtOne_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : ‖t‖ < 1) : w (algebraMap _ F t) < 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_lt_one
  rw [iffWithZeroNeZeroIffExists ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht)) (hw _), hwl]
  exact Real.log_neg (norm_pos_iff.mpr ht) h

theorem oneLeAlgebraMap_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : 1 ≤ ‖t‖) : 1 ≤ w (algebraMap _ F t) := by
  have e := algebraMapBound_41 hw hwl hw hwl (t := 1) (t' := t) (by rw [norm_one]; exact h)
  rwa [map_one, Valuation.map_one] at e

theorem algebraMapIdentity_377 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have e := hw.2.2.1 X
  rw [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one, map_div₀] at e
  have hs' : w (algebraMap _ F s) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hs)
  exact (div_eq_one_iff_eq hs').mp e

theorem algebraMapLeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (P : (PadicAlgCl p)[X]) (n : ℕ) (hn : P.coeff n ≠ 0) :
    w (algebraMap _ F (P.coeff n)) ≤ w (aeval (z / algebraMap _ F s) P) := by
  have e := hw.2.2.1 P
  rw [map_zero, sub_zero] at e
  rw [e]
  exact Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) (mem_support_iff.mpr hn)

theorem r1LeAeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (L : (PadicAlgCl p)[X]) (m : ℕ) {r1 : ℝ}
    (hr : 0 < r1) :
    ∃ β : PadicAlgCl p, 1 ≤ ‖β‖ ∧ ∀ (s : PadicAlgCl p) (w : Valuation F Γ),
      MvPolynomialCardCondition_27 z η 0 s w → s ≠ 0 → ‖s‖ < 1 → r1 ≤ ‖s‖ →
        w (aeval z L / z ^ m) ≤ w (algebraMap _ F β) := by
  obtain ⟨hValuePos_27, filterInProof_54⟩ := NormedField.exists_lt_norm (PadicAlgCl p)
    (1 + ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖)
  obtain ⟨hAevalEqDFunLike, hAddBound_15⟩ := NormedField.exists_lt_norm (PadicAlgCl p) (1 + r1⁻¹)
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr' : 0 ≤ r1⁻¹ := inv_nonneg.mpr hr.le
  refine ⟨hValuePos_27 * hAevalEqDFunLike ^ m, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  intro s w hw hs hs1 hrs
  have hz := algebraMapIdentity_377 hw hs
  have hP : w (aeval z L) ≤ w (algebraMap _ F hValuePos_27) := by
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow, hz]
    have h1 : w (algebraMap _ F s) ^ i ≤ 1 := pow_le_one' (algebraMapLtOne_30 hw.1 hw.2.1 hs1).le i
    apply mul_le_one' _ h1
    apply algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1
    have : ‖L.coeff i‖ ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
      Finset.single_le_sum (f := fun i => ‖L.coeff i‖) (fun i _ => norm_nonneg _) hi
    linarith
  have hZImpl : w z⁻¹ ≤ w (algebraMap _ F hAevalEqDFunLike) := by
    rw [map_inv₀, hz, ← map_inv₀, ← map_inv₀]
    apply algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1
    rw [norm_inv]
    have : ‖s‖⁻¹ ≤ r1⁻¹ := inv_anti₀ hr hrs
    linarith
  have e : w (algebraMap _ F (hValuePos_27 * hAevalEqDFunLike ^ m)) =
      w (algebraMap _ F hValuePos_27) * w (algebraMap _ F hAevalEqDFunLike) ^ m := by
    rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  rw [e, div_eq_mul_inv, ← inv_pow, Valuation.map_mul, Valuation.map_pow]
  exact mul_le_mul' hP (pow_le_pow_left' hZImpl m)

theorem mulLtOne_15 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (ha : w (a - 1) < 1) (hb : w (b - 1) < 1) : w (a * b - 1) < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ha) hb
  rw [map_mul]
  exact Left.mul_lt_one_of_lt_of_le ha hb.le

theorem algebraMapLtOne_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {r1 r2 : ℝ} (h1 : 0 < r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (h0 : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → primrecSucc (u b g) = 0) :
    (∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
    ∀ (κ : PadicAlgCl p) (k : ℤ) (s0 : PadicAlgCl p), IntegralIdentityLogCondition c 0 s0 → r1 ≤ ‖s0‖ → ‖s0‖ ≤ r2 →
      v 0 s0 (g / (algebraMap _ F κ * z ^ k) - 1) < 1 →
      ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 → v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hmax : ∀ s : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := fun s => by
    rw [norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hu1 : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b g = 1 := fun b hb hb1 hb2 =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr hg) ((hu b hb).1.1 g) (h0 b hb hb1 hb2)
  have hTotalDegreeLeG := padicAlgClAlgebraMap hE hvImpl hu h1.le h12 h2 hc g (fun b hb hb1 hb2 => (hu1 b hb hb1 hb2).le)
  have coeffReverse := padicAlgClAlgebraMap hE hvImpl hu h1.le h12 h2 hc g⁻¹ (fun b hb hb1 hb2 => by
    rw [map_inv₀, hu1 b hb hb1 hb2, inv_one])
  obtain ⟨L1, m1, -, hL1Impl⟩ := hTotalDegreeLeG 1 one_ne_zero
  obtain ⟨M1Impl, n1, -, hM1⟩ := coeffReverse 1 one_ne_zero
  obtain ⟨hAevalEqDFunLike, hAddBound_15, hB1⟩ := r1LeAeval (z := z) (η := η) L1 m1 h1
  obtain ⟨hCardEqPolynomialIdentity, hBBound_7, hB2⟩ := r1LeAeval (z := z) (η := η) M1Impl n1 h1
  have hβ : 1 ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le hAddBound_15 hBBound_7
  have hNormEqBy_59 : ‖hAevalEqDFunLike‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hBBound_7
  have hNormEqBy_37 : ‖hCardEqPolynomialIdentity‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hAddBound_15
  have hgB : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s g ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) ∧
        v 0 s g⁻¹ ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) := by
    intro s hs hs1 hs2Impl
    have hw := hvImpl 0 s hs
    have hs1' : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have hs2' : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact hs2Impl
    have lamInProof_88 : v 0 s (algebraMap _ F (1 : PadicAlgCl p)) ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) :=
      algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 (by rw [norm_one]; exact hβ)
    constructor
    · have e : g = (g - aeval z L1 / z ^ m1) + aeval z L1 / z ^ m1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hL1Impl 0 s hs hs1' hs2').trans lamInProof_88)
      exact (hB1 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hNormEqBy_59)
    · have e : g⁻¹ = (g⁻¹ - aeval z M1Impl / z ^ n1) + aeval z M1Impl / z ^ n1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hM1 0 s hs hs1' hs2').trans lamInProof_88)
      exact (hB2 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hNormEqBy_37)
  obtain ⟨ackBound_4, kInProof, algebraMapInProof_148⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have filterInProof_54 : hAevalEqDFunLike * hCardEqPolynomialIdentity ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    linarith
  have hε0 : ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity) ≠ 0 := div_ne_zero (norm_pos_iff.mp kInProof) filterInProof_54
  have hLe_100 : ‖ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity) * (hAevalEqDFunLike * hCardEqPolynomialIdentity)‖ < 1 := by
    rw [div_mul_cancel₀ _ filterInProof_54]
    exact algebraMapInProof_148
  have hMulLeOfLeOneLeftIdentity : ‖ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity)‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_div]
    calc ‖ackBound_4‖ / ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ ≤ ‖ackBound_4‖ := div_le_self (norm_nonneg _) hβ
      _ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by linarith
  obtain ⟨L, m, -, hL⟩ := hTotalDegreeLeG _ hε0
  obtain ⟨M, n, -, hM⟩ := coeffReverse _ hε0
  have key : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s ((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) < 1 ∧
        v 0 s (g * (aeval z M / z ^ n - g⁻¹)) < 1 := by
    intro s hs hs1 hs2Impl
    have hw := hvImpl 0 s hs
    have hB := hgB s hs hs1 hs2Impl
    have hs1' : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have hs2' : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact hs2Impl
    have eL := hL 0 s hs hs1' hs2'
    have mulBoundInProof_3 := hM 0 s hs hs1' hs2'
    have hAlgebraMapEqBy_74 : v 0 s (algebraMap _ F (ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity))) * v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) < 1 := by
      rw [← Valuation.map_mul, ← map_mul]
      exact algebraMapLtOne_30 hw.1 hw.2.1 hLe_100
    have flipCondition_12 : v 0 s (aeval z M / z ^ n) ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) := by
      have e : aeval z M / z ^ n = g⁻¹ - (g⁻¹ - aeval z M / z ^ n) := by ring
      rw [e]
      exact Valuation.map_sub_le _ hB.2 (mulBoundInProof_3.trans (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hMulLeOfLeOneLeftIdentity))
    constructor
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul' eL flipCondition_12) hAlgebraMapEqBy_74
    · rw [Valuation.map_mul, mul_comm, Valuation.map_sub_swap]
      exact lt_of_le_of_lt (mul_le_mul' mulBoundInProof_3 hB.1) hAlgebraMapEqBy_74
  have hlocMon : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1 := by
    intro s hs hs1 hs2Impl
    have e : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
        -((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) + g * (aeval z M / z ^ n - g⁻¹) := by
      rw [mul_sub g, mul_inv_cancel₀ hg]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (key s hs hs1 hs2Impl).2
    rw [Valuation.map_neg]
    exact (key s hs hs1 hs2Impl).1
  have colIdentityMemValuationSubring : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    obtain ⟨κ, hκ, k, hk⟩ := normLeAeval_2 hE hvImpl L M m n hlocMon
    refine ⟨κ, hκ, k, ?_⟩
    intro s hs hs1 hs2Impl
    have h11Impl := Valuation.map_eq_of_sub_lt (v 0 s)
      (x := 1) (y := aeval z L / z ^ m * (aeval z M / z ^ n))
      (by rw [Valuation.map_one]; exact hlocMon s hs hs1 hs2Impl)
    rw [Valuation.map_one] at h11Impl
    have hBlockTriangularEqBy : aeval z L / z ^ m ≠ 0 := by
      intro h
      rw [h, zero_mul, Valuation.map_zero] at h11Impl
      exact zero_ne_one h11Impl
    have flipCondition_12 : aeval z M / z ^ n ≠ 0 := by
      intro h
      rw [h, mul_zero, Valuation.map_zero] at h11Impl
      exact zero_ne_one h11Impl
    have hA : v 0 s (g / (aeval z L / z ^ m) - 1) < 1 := by
      have e : g / (aeval z L / z ^ m) - 1 = (g - aeval z L / z ^ m) * (aeval z M / z ^ n) /
          (aeval z L / z ^ m * (aeval z M / z ^ n)) := by
        rw [mul_div_mul_right _ _ flipCondition_12, sub_div, div_self hBlockTriangularEqBy]
      rw [e, map_div₀, h11Impl, div_one]
      exact (key s hs hs1 hs2Impl).1
    have e : g / (algebraMap _ F κ * z ^ k) =
        g / (aeval z L / z ^ m) * (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k)) := by
      rw [div_mul_div_comm, mul_comm g, mul_div_mul_left _ _ hBlockTriangularEqBy]
    rw [e]
    exact mulLtOne_15 _ hA (hk s hs hs1 hs2Impl)
  refine ⟨colIdentityMemValuationSubring, ?_⟩
  obtain ⟨realInProof_50, hOneStrictBound_3, k1Impl, hk1Impl⟩ := colIdentityMemValuationSubring
  intro κ k s0 hs0 hSubNeSubNeZero hSmallIdentity_3 hk0Impl s hs hs1 hs2Impl
  have hw0 := hvImpl 0 s0 hs0
  have hw := hvImpl 0 s hs
  have hz0Impl : z ≠ 0 := by
    intro h
    have e := algebraMapIdentity_377 hw0 hs0.2.1
    rw [h, Valuation.map_zero] at e
    exact ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hs0.2.1)) e.symm
  have hκ : κ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hk0Impl
    exact lt_irrefl _ hk0Impl
  have hq : g / (algebraMap _ F κ * z ^ k) =
      g / (algebraMap _ F realInProof_50 * z ^ k1Impl) * (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k)) := by
    have h1 : algebraMap _ F κ ≠ 0 := (octic_map_nonzero _).mpr hκ
    have h2 : algebraMap _ F realInProof_50 ≠ 0 := (octic_map_nonzero _).mpr hOneStrictBound_3
    have h3 : z ^ k ≠ 0 := zpow_ne_zero _ hz0Impl
    have h4 : z ^ k1Impl ≠ 0 := zpow_ne_zero _ hz0Impl
    rw [zpow_sub₀ hz0Impl, map_div₀]
    field_simp
  have hb0Impl := hk1Impl s0 hs0 hSubNeSubNeZero hSmallIdentity_3
  have hUbImpl : v 0 s0 (g / (algebraMap _ F realInProof_50 * z ^ k1Impl)) = 1 := by
    have := Valuation.map_eq_of_sub_lt (v 0 s0) (x := 1)
      (y := g / (algebraMap _ F realInProof_50 * z ^ k1Impl)) (by rw [Valuation.map_one]; exact hb0Impl)
    rwa [Valuation.map_one] at this
  have hq1Impl : v 0 s0 (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) < 1 := by
    have e : g / (algebraMap _ F realInProof_50 * z ^ k1Impl) *
        (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) =
        (g / (algebraMap _ F κ * z ^ k) - 1) - (g / (algebraMap _ F realInProof_50 * z ^ k1Impl) - 1) := by
      rw [hq]
      ring
    have e2 := congrArg (v 0 s0) e
    rw [Valuation.map_mul, hUbImpl, one_mul] at e2
    rw [e2, sub_eq_add_neg]
    refine Valuation.map_add_lt _ hk0Impl ?_
    rw [Valuation.map_neg]
    exact hb0Impl
  have hPadicAlgCl_7 := algebraMapIdentity_377 hw0 hs0.2.1
  have hAlgebraMapNeRoot_10 : algebraMap _ F s0 ≠ 0 := (octic_map_nonzero _).mpr hs0.2.1
  have hj : k1Impl - k = 0 := by
    rcases lt_trichotomy (k1Impl - k) 0 with hneg | hzeroImpl | hpos
    · exfalso
      obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) * z ^ j =
          -aeval (z / algebraMap _ F s0) (C (s0 ^ j) * X ^ j - C (realInProof_50 / κ)) := by
        rw [hj, zpow_neg, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow]
        field_simp
        ring
      have hc := algebraMapLeAeval_2 hw0 (C (s0 ^ j) * X ^ j - C (realInProof_50 / κ)) j (by
        rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C, ite_eq_right hj0, sub_zero]
        exact pow_ne_zero _ hs0.2.1)
      rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C, ite_eq_right hj0, sub_zero, map_pow,
        Valuation.map_pow, ← hPadicAlgCl_7, ← Valuation.map_pow] at hc
      have e2 := congrArg (v 0 s0) e
      rw [Valuation.map_neg, Valuation.map_mul] at e2
      rw [← e2] at hc
      have hzjImpl : v 0 s0 (z ^ j) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hz0Impl)
      have := mul_le_mul' (le_of_lt hq1Impl) (le_refl (v 0 s0 (z ^ j)))
      rw [one_mul] at this
      have hle := le_antisymm this hc
      have h1Impl : v 0 s0 (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) = 1 := by
        have := mul_right_cancel₀ hzjImpl (hle.trans (one_mul _).symm)
        exact this
      rw [h1Impl] at hq1Impl
      exact lt_irrefl _ hq1Impl
    · exact hzeroImpl
    · exfalso
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1 =
          aeval (z / algebraMap _ F s0) (C (realInProof_50 / κ * s0 ^ j) * X ^ j - 1) := by
        rw [hj, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow, map_one]
        field_simp
      have hc := algebraMapLeAeval_2 hw0 (C (realInProof_50 / κ * s0 ^ j) * X ^ j - 1) 0 (by
        rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj0), AddMonoidAlgebra.coeff_one_zero]
        norm_num)
      rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj0), AddMonoidAlgebra.coeff_one_zero, zero_sub,
        map_neg, Valuation.map_neg, map_one, Valuation.map_one, ← e] at hc
      exact absurd hq1Impl (not_lt.mpr hc)
  rw [hj, zpow_zero, mul_one] at hq hq1Impl
  rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub] at hq1Impl
  have hn : ‖realInProof_50 / κ - 1‖ < 1 := by
    by_contra hcon
    have := oneLeAlgebraMap_3 hw0.1 hw0.2.1 (not_lt.mp hcon)
    exact absurd hq1Impl (not_lt.mpr this)
  have hqs : v 0 s (algebraMap _ F (realInProof_50 / κ) - 1) < 1 := by
    rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub]
    exact algebraMapLtOne_30 hw.1 hw.2.1 hn
  rw [hq]
  exact mulLtOne_15 _ (hk1Impl s hs hs1 hs2Impl) hqs

end normLtAlgebraMap_3

theorem normLtAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) {a : PadicAlgCl p} (ha : subalgebraInProof c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, IntegralIdentityLogCondition c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1 := by
  exact normLtAlgebraMap_3.normLtAlgebraMap_4 hE hvImpl hu ha g hg

theorem padicAlgClLe {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : ∀ b, subalgebraInProof c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hσ : IntegralIdentityLogCondition c a σ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hinImpl : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  exact normLtAlgebraMap_3.normZeroOnePosLe hE hvImpl hu g hg hρ hσ hNormBound_2 hinImpl

theorem algebraMapDistinct_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ)
    (h0 : ∀ b, subalgebraInProof c b → ‖b‖ = ‖ρ‖ → primrecSucc (u b g) = 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < ‖ρ‖ := by
    right
    have h := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at h
  obtain ⟨⟨κ, hκ, k, hallImpl⟩, -⟩ := normLtAlgebraMap_3.algebraMapLtOne_6 hE hvImpl hu g hg
    (norm_pos_iff.mpr hρ.2.1) le_rfl hρ.2.2.1 hc (fun b hb h1 h2 => h0 b hb (le_antisymm h2 h1))
  exact ⟨κ, hκ, k, hallImpl ρ hρ le_rfl le_rfl⟩

theorem algebraMapLtOne_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ) (hσ : IntegralIdentityLogCondition c 0 σ)
    (h0 : ∀ b, subalgebraInProof c b → min ‖ρ‖ ‖σ‖ ≤ ‖b‖ → ‖b‖ ≤ max ‖ρ‖ ‖σ‖ → primrecSucc (u b g) = 0)
    {κ : PadicAlgCl p} {k : ℤ} (hk : v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1) :
    v 0 σ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < min ‖ρ‖ ‖σ‖ := by
    right
    have h1 := hρ.2.2.2
    have h2 := hσ.2.2.2
    rw [norm_zero, max_eq_right (norm_nonneg _)] at h1 h2
    exact lt_min h1 h2
  obtain ⟨-, htrImpl⟩ := normLtAlgebraMap_3.algebraMapLtOne_6 hE hvImpl hu g hg
    (lt_min (norm_pos_iff.mpr hρ.2.1) (norm_pos_iff.mpr hσ.2.1)) min_le_max
    (max_lt hρ.2.2.1 hσ.2.2.1) hc h0
  exact htrImpl κ k ρ hρ (min_le_left _ _) (le_max_left _ _) hk σ hσ (min_le_right _ _)
    (le_max_right _ _)

theorem normLtAlgebraMap_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (h : F) (hh : h ≠ 0) (h0 : ∀ a, subalgebraInProof c a → primrecSucc (u a h) = 0) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1 := by
  have v1 : ∀ (w : Valuation F Γ) (x : F), w (x - 1) < 1 → w x = 1 := by
    intro w x hx
    have := w.map_add_eq_of_lt_left (x := 1) (y := x - 1) (by rwa [w.map_one])
    rwa [add_sub_cancel, w.map_one] at this
  have hι : ∀ t : PadicAlgCl p, t ≠ 0 → algebraMap _ F t ≠ 0 := fun t ht =>
    (octic_map_nonzero _).mpr ht
  have submoduleInProof_54 : ∀ b, subalgebraInProof c b → ∀ t : PadicAlgCl p, t ≠ 0 → u b (algebraMap _ F t) = 1 := fun b hb t ht =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr (hι t ht)) ((hu b hb).1.1 _) ((hu b hb).1.2 t)
  have valuationEqOne_12 : ∀ b, subalgebraInProof c b → b ≠ 0 → u b z = 1 := by
    intro b hb hb0Impl
    have hNeInProof : u b (z - algebraMap _ F b) ≠ 0 := by
      intro h1
      have := (hu b hb).2.1
      rw [h1] at this
      simp [primrecSucc] at this
    have hlt := oneStrictBound_94 hNeInProof ((hu b hb).1.1 _) (by rw [(hu b hb).2.1]; exact one_pos)
    rw [← submoduleInProof_54 b hb b hb0Impl] at hlt
    have := (u b).map_add_eq_of_lt_left (x := algebraMap _ F b) (y := z - algebraMap _ F b) hlt
    rwa [add_sub_cancel, submoduleInProof_54 b hb b hb0Impl] at this
  have hzρ : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → v 0 ρ z = v 0 ρ (algebraMap _ F ρ) := by
    intro ρ hρ
    have := (hvImpl 0 ρ hρ).2.2.1 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι ρ hρ.2.1))]
      at this
    exact this
  have hz : z ≠ 0 := by
    obtain ⟨ackBound_4, kInProof⟩ := existsFlatVleft (p := p) hE.thin
    intro hz0Impl
    have := hzρ ackBound_4 kInProof
    rw [hz0Impl, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr (hι ackBound_4 kInProof.2.1) this.symm
  obtain ⟨ackBound_4, kInProof⟩ := existsFlatVleft (p := p) hE.thin
  obtain ⟨κ, hκ, k, hk⟩ := algebraMapDistinct_16 hE hvImpl hu h hh kInProof (fun b hb _ => h0 b hb)
  have hallImpl : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → v 0 ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 :=
    fun ρ hρ => algebraMapLtOne_7 hE hvImpl hu h hh kInProof hρ (fun b hb _ _ => h0 b hb) hk
  have hk0Impl : c = 0 → k = 0 := by
    intro hc
    have hLogEqAddNonneg : subalgebraInProof c 0 := ⟨by simp, Or.inl hc⟩
    obtain ⟨κ', hκ', r, hr, hg, -⟩ := normLtAlgebraMap hE hvImpl hu hLogEqAddNonneg h hh
    rw [h0 0 hLogEqAddNonneg, zpow_zero, mul_one] at hg
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < min r 1 → ‖κ'‖ = ‖κ‖ * ‖ρ‖ ^ k := by
      intro ρ kInProof hρr
      have hA : IntegralIdentityLogCondition c 0 ρ := ⟨Or.inr rfl, kInProof, lt_of_lt_of_le hρr (min_le_right _ _),
        by simp [hc, norm_pos_iff.mpr kInProof]⟩
      have e1 := v1 _ _ (hg ρ hA (lt_of_lt_of_le hρr (min_le_left _ _)))
      have e2 := v1 _ _ (hallImpl ρ hA)
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))] at e1
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr
        (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz)))] at e2
      rw [e1, map_mul, map_zpow₀, hzρ ρ hA, ← map_zpow₀, ← map_mul, ← map_zpow₀ (algebraMap _ F),
        ← map_mul] at e2
      have e3Impl := congrArg logLeNatAbs e2
      rw [(hvImpl 0 ρ hA).2.1, (hvImpl 0 ρ hA).2.1, norm_mul, norm_zpow] at e3Impl
      exact Real.log_injOn_pos (norm_pos_iff.mpr hκ')
        (mul_pos (norm_pos_iff.mpr hκ) (zpow_pos (norm_pos_iff.mpr kInProof) _)) e3Impl
    obtain ⟨realInProof_37, h1a, h1b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
    obtain ⟨impCastHomEq, h2aImpl, h2b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) h1a
    have k1Impl := key realInProof_37 (norm_pos_iff.mp h1a) h1b
    have k2Impl := key impCastHomEq (norm_pos_iff.mp h2aImpl) (lt_trans h2b h1b)
    rw [k1Impl] at k2Impl
    have k3 : ‖realInProof_37‖ ^ k = ‖impCastHomEq‖ ^ k := mul_left_cancel₀ (norm_ne_zero_iff.mpr hκ) k2Impl
    by_contra hk1Impl
    exact absurd ((zpow_left_inj₀ h1a.le h2aImpl.le hk1Impl).mp k3) (ne_of_gt h2b)
  have hf : ∀ b, subalgebraInProof c b → u b (h / (algebraMap _ F κ * z ^ k)) = 1 := by
    intro b hb
    have hubImpl : u b h = 1 :=
      oneIdentity_341 ((Valuation.ne_zero_iff _).mpr hh) ((hu b hb).1.1 _) (h0 b hb)
    have hDistLeO : u b z ^ k = 1 := by
      by_cases hb0Impl : b = 0
      · have hc : c = 0 := by
          rcases hb.2 with hc | hc
          · exact hc
          · rw [hb0Impl, norm_zero] at hc
            exact absurd hc (not_lt.mpr (norm_nonneg _))
        rw [hk0Impl hc, zpow_zero]
      · rw [valuationEqOne_12 b hb hb0Impl, one_zpow]
    rw [map_div₀, map_mul, map_zpow₀, hubImpl, submoduleInProof_54 b hb κ hκ, hDistLeO, mul_one, div_one]
  have hdisc : ∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    intro a ρ ha
    by_cases completionEqZero : ‖a‖ ≤ ‖ρ‖
    · have hA : IntegralIdentityLogCondition c 0 ρ := ⟨Or.inr rfl, ha.2.1, ha.2.2.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_lt_of_le ha.2.2.2 (max_le completionEqZero le_rfl)⟩
      rw [wIdentity_52 hE ha hA rfl (by simpa using completionEqZero) (hvImpl a ρ ha) (hvImpl 0 ρ hA)]
      exact hallImpl ρ hA
    · rw [not_le] at completionEqZero
      have hNeInProof : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at completionEqZero
        exact absurd completionEqZero (not_lt.mpr (norm_nonneg _))
      have ha0 : subalgebraInProof c a := ha.1.resolve_right hNeInProof
      have hca : ‖c‖ < ‖a‖ := by
        rcases ha0.2 with hc | hc
        · rw [hc, norm_zero]
          exact norm_pos_iff.mpr hNeInProof
        · exact hc
      have hAa : IntegralIdentityLogCondition c a a := ⟨Or.inl ha0, hNeInProof, ha0.1, by rwa [max_self]⟩
      have hA0Impl : IntegralIdentityLogCondition c 0 a := ⟨Or.inr rfl, hNeInProof, ha0.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact hca⟩
      have hmax := padicAlgClLe hE hvImpl hu (h / (algebraMap _ F κ * z ^ k) - 1)
        (fun b hb => le_trans (Valuation.map_sub _ _ _) (by rw [hf b hb, map_one, max_self]))
        hAa ha completionEqZero.le (Or.inr ⟨completionEqZero, le_rfl⟩)
      rw [wIdentity_52 hE hAa hA0Impl rfl (by simp) (hvImpl a a hAa) (hvImpl 0 a hA0Impl)] at hmax
      exact lt_of_le_of_lt hmax (hallImpl a hA0Impl)
  refine ⟨κ, hκ, k, hdisc, ?_⟩
  intro a ha
  have rEqZero : h / (algebraMap _ F κ * z ^ k) ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz))
  have subgroupZMod_3 : primrecSucc (u a (h / (algebraMap _ F κ * z ^ k))) = 0 := by
    rw [hf a ha]
    exact primrecSuccEqZero_10
  obtain ⟨κ', hκ', r, hr, hgvImpl, hgu⟩ := normLtAlgebraMap hE hvImpl hu ha _ rEqZero
  rw [subgroupZMod_3, zpow_zero, mul_one] at hgvImpl hgu
  obtain ⟨ρ, algebraMapInProof_148, algebraMapInProof_151⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
  have kInProof : ρ ≠ 0 := norm_pos_iff.mp algebraMapInProof_148
  have hA : IntegralIdentityLogCondition c a ρ := ⟨Or.inl ha, kInProof, lt_of_lt_of_le algebraMapInProof_151 (min_le_right _ _), by
    rcases ha.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_of_lt_of_le algebraMapInProof_148 (le_max_right _ _)
    · exact lt_of_lt_of_le hc (le_max_left _ _)⟩
  have e1 := hgvImpl ρ hA (lt_of_lt_of_le algebraMapInProof_151 (min_le_left _ _))
  have e2 := hdisc a ρ hA
  have hvf := v1 _ _ e2
  have hValueEqZero_54 : v a ρ (algebraMap _ F κ') = 1 := by
    have e3Impl := v1 _ _ e1
    rw [Valuation.map_div, hvf, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))]
      at e3Impl
    exact e3Impl.symm
  have hidImpl : h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' =
      algebraMap _ F κ' * (h / (algebraMap _ F κ * z ^ k) / algebraMap _ F κ' - 1) := by
    field_simp [hι κ' hκ']
  refine ⟨κ' - 1, ?_, ?_⟩
  · by_cases ht : κ' - 1 = 0
    · rw [ht, norm_zero]
      exact one_pos
    have hlt : v a ρ (algebraMap _ F (κ' - 1)) < 1 := by
      have e4 : algebraMap _ F (κ' - 1) = (h / (algebraMap _ F κ * z ^ k) - 1) -
          (h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ') := by
        rw [map_sub, map_one]
        ring
      rw [e4]
      apply Valuation.map_sub_lt _ e2
      rw [hidImpl, map_mul, hValueEqZero_54, one_mul]
      exact e1
    have hn : v a ρ (algebraMap _ F (κ' - 1)) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hι _ ht)
    rw [iffWithZeroNeZeroIffExists hn ((hvImpl a ρ hA).1 _), (hvImpl a ρ hA).2.1] at hlt
    exact (Real.log_neg_iff (norm_pos_iff.mpr ht)).mp hlt
  · have e5 : h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F (κ' - 1) =
        h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' := by
      rw [map_sub, map_one]
      ring
    rw [e5, hidImpl, map_mul, submoduleInProof_54 a ha κ' hκ', one_mul]
    exact hgu

theorem multiplicativeIdentity_48 {γ : Γ} (h0 : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem primrecSuccEqZero_92 : primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity_140 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_126 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  by_cases hx : x = 0
  · subst hx
    simp [primrecSucc]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe, toAdd_inv,
    ofLex_neg, Prod.snd_neg, neg_neg]

theorem primrecSuccIdentity_171 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSuccEqZero_92]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_140 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem oneIdentity_363 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  rw [multiplicativeIdentity_48 h0, hl, ho, neg_zero]
  rfl

theorem oneStrictBound_93 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  rw [multiplicativeIdentity_48 h0, hl]
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, by simp only; omega⟩

theorem algebraMapEqOne_58 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a b : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u) (hab : a ≠ b) :
    u (z - algebraMap _ F a) = 1 := by
  have h1 : u (algebraMap _ F (b - a)) = 1 := by
    apply oneIdentity_363
    · exact (Valuation.ne_zero_iff u).mpr ((octic_map_nonzero _).mpr (sub_ne_zero.mpr hab.symm))
    · exact hu.1.1 _
    · exact hu.1.2 _
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h2 := hu.2.1
    rw [h] at h2
    simp [primrecSucc] at h2
  have h2 : u (z - algebraMap _ F b) < 1 :=
    oneStrictBound_93 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have h3 : z - algebraMap _ F a = algebraMap _ F (b - a) + (z - algebraMap _ F b) := by
    rw [map_sub]
    ring
  rw [h3, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

theorem normLtAeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (_hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    (hfin : ∀ g : F, g ≠ 0 → {a | subalgebraInProof c a ∧ primrecSucc (u a g) ≠ 0}.Finite)
    (hunit : ∀ h : F, h ≠ 0 → (∀ a, subalgebraInProof c a → primrecSucc (u a h) = 0) →
      ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1) :
    ∀ g, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (g * aeval z Q / aeval z P - 1 - algebraMap _ F t) < 1 := by
  intro g hg
  have hz : ∀ a : PadicAlgCl p, z - algebraMap _ F a ≠ 0 := fun a h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hzneImpl : z ≠ 0 := hE.free.ne_zero
  let S := (hfin g hg).toFinset
  let P0 : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (primrecSucc (u a g)).toNat
  let LatticeSubmoduleCondition : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (-primrecSucc (u a g)).toNat
  have hP0 : aeval z P0 = ∏ a ∈ S, (z - algebraMap _ F a) ^ (primrecSucc (u a g)).toNat := by
    simp [P0, map_prod]
  have hAevalGtElim : aeval z LatticeSubmoduleCondition = ∏ a ∈ S, (z - algebraMap _ F a) ^ (-primrecSucc (u a g)).toNat := by
    simp [LatticeSubmoduleCondition, map_prod]
  have hAevalDistinct_23 : aeval z P0 ≠ 0 := by
    rw [hP0]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hAevalDistinct_27 : aeval z LatticeSubmoduleCondition ≠ 0 := by
    rw [hAevalGtElim]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hfac : ∀ b, subalgebraInProof c b → ∀ n : PadicAlgCl p → ℕ, (b ∉ S → n b = 0) →
      u b (∏ a ∈ S, (z - algebraMap _ F a) ^ n a) = u b (z - algebraMap _ F b) ^ n b := by
    intro b hb n hn
    rw [map_prod, Finset.prod_eq_single b]
    · rw [map_pow]
    · intro a _ hab
      rw [map_pow, algebraMapEqOne_58 (hu b hb) hab, one_pow]
    · intro hbSImpl
      rw [hn hbSImpl, pow_zero, map_one]
  set hq := g * aeval z LatticeSubmoduleCondition / aeval z P0 with rangePolynomial_2
  have hq0Impl : hq ≠ 0 := div_ne_zero (mul_ne_zero hg hAevalDistinct_27) hAevalDistinct_23
  have subgroupZMod_3 : ∀ b, subalgebraInProof c b → primrecSucc (u b hq) = 0 := by
    intro b hb
    have hbSImpl : b ∉ S → primrecSucc (u b g) = 0 := fun hbSImpl => by
      by_contra hNeInProof
      exact hbSImpl ((hfin g hg).mem_toFinset.mpr ⟨hb, hNeInProof⟩)
    have hπ : u b (z - algebraMap _ F b) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hz b)
    have primrecSuccPolynomial : primrecSucc (u b (z - algebraMap _ F b)) = 1 := (hu b hb).2.1
    have hg0 : u b g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    rw [rangePolynomial_2, Valuation.map_div, Valuation.map_mul, hP0, hAevalGtElim,
      hfac b hb (fun a => (primrecSucc (u a g)).toNat) (fun h => by simp [hbSImpl h]),
      hfac b hb (fun a => (-primrecSucc (u a g)).toNat) (fun h => by simp [hbSImpl h]), div_eq_mul_inv,
      primrecSuccIdentity_140 (mul_ne_zero hg0 (pow_ne_zero _ hπ)) (inv_ne_zero (pow_ne_zero _ hπ)),
      primrecSuccIdentity_140 hg0 (pow_ne_zero _ hπ), primrecSuccIdentity_126, primrecSuccIdentity_171 hπ,
      primrecSuccIdentity_171 hπ, primrecSuccPolynomial]
    omega
  obtain ⟨κ, hκ, k, h1, h2⟩ := hunit hq hq0Impl subgroupZMod_3
  refine ⟨C κ * X ^ k.toNat * P0, LatticeSubmoduleCondition * X ^ (-k).toNat, ?_⟩
  have hValueNonneg_22 : algebraMap _ F κ ≠ 0 := (octic_map_nonzero _).mpr hκ
  have hzkImpl : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
    have hk : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk]
    rw [zpow_sub₀ hzneImpl, zpow_natCast, zpow_natCast]
  have key : g * aeval z (LatticeSubmoduleCondition * X ^ (-k).toNat) / aeval z (C κ * X ^ k.toNat * P0) =
      hq / (algebraMap _ F κ * z ^ k) := by
    rw [hzkImpl, rangePolynomial_2]
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    field_simp
  rw [key]
  exact ⟨h1, h2⟩

end ackBoundThin

theorem ackBoundThin : DepTauCardDepData := by
  intro p _ F _ _ D z c η Φ hE
  obtain ⟨ackBound_4, kInProof⟩ := ackBoundThin.existsFlatVleft (p := p) hE.thin
  let v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ := fun a ρ =>
    if h : IntegralIdentityLogCondition c a ρ then Classical.choose (ackBoundThin.existsValuation_5 hE h)
    else Classical.choose (ackBoundThin.existsValuation_5 hE kInProof)
  have hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ackBoundThin.MvPolynomialCardCondition_27 z η a ρ (v a ρ) := fun a ρ h => by
    simp only [v, dite_eq_left h]
    exact Classical.choose_spec (ackBoundThin.existsValuation_5 hE h)
  have hv0Impl : ∀ a ρ, ¬ IntegralIdentityLogCondition c a ρ → v a ρ = v 0 ackBound_4 := fun a ρ h => by
    simp only [v, dite_eq_right h, dite_eq_left kInProof]
  let u : PadicAlgCl p → Valuation F Γ := fun a =>
    if h : subalgebraInProof c a then Classical.choose (ackBoundThin.existsValuation hE h) else v 0 ackBound_4
  have hu : ∀ a, subalgebraInProof c a → ackBoundThin.PlacePadicAlgClCondition z η a (u a) := fun a h => by
    simp only [u, dite_eq_left h]
    exact Classical.choose_spec (ackBoundThin.existsValuation hE h)
  refine ⟨{
      v := v
      u := u
      thin := hE.thin
      real := ?_
      norm := ?_
      algebraicIndependentIdentity := fun a ρ h P => (hvImpl a ρ h).2.2.1 P
      statement_eq_proof_type := fun a ρ b σ ha hb hr hab =>
        ackBoundThin.wIdentity_52 hE ha hb hr hab (hvImpl a ρ ha) (hvImpl b σ hb)
      place := fun a h => ⟨(hu a h).1, (hu a h).2.1⟩
      split := ackBoundThin.normLtAeval hE hvImpl hu (fun g hg => ackBoundThin.subalgebraDistinct_10 hE hu g hg)
        (fun h hh h0 => ackBoundThin.normLtAlgebraMap_3 hE hvImpl hu h hh h0)
      dense := fun a ρ h => ackBoundThin.aevalLtAlgebraMap hE h (hvImpl a ρ h)
      evalBoundInProof := fun a ρ h => ackBoundThin.algebraMapLeMul_3 hE h (hvImpl a ρ h) D }, ?_⟩
  · intro a ρ g
    by_cases h : IntegralIdentityLogCondition c a ρ
    · exact (hvImpl a ρ h).1 g
    · rw [hv0Impl a ρ h]
      exact (hvImpl 0 ackBound_4 kInProof).1 g
  · intro a ρ t
    by_cases h : IntegralIdentityLogCondition c a ρ
    · exact (hvImpl a ρ h).2.1 t
    · rw [hv0Impl a ρ h]
      exact (hvImpl 0 ackBound_4 kInProof).2.1 t
  · exact ⟨fun a ρ h => (hvImpl a ρ h).2.2.2, fun a h => (hu a h).2.2,
      fun a u' t ha hu' h1 ht h2 g => ackBoundThin.iffHKHu hE ha hu' h1 ht h2 (hu a ha) g⟩

end Arithmetic.PadicValuationGraphs
end
end
