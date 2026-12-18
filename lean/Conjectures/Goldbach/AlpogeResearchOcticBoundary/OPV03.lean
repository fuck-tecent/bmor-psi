import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV02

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

theorem mvPolynomialLeMul_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {a0 a1 e e' : F} {μ : Γ} (hμ : μ ≤ 1)
    (h0 : w a0 ≤ μ) (h1 : w a1 ≤ μ) (he : w e ≤ μ) (heImpl : w e' ≤ μ)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ) :
    w (MvPolynomial.aeval ![a0, a1, e] Φ - MvPolynomial.aeval ![a0, a1, e'] Φ) ≤
      μ * w (e - e') := by
  rw [mvPolynomialEqSupport_25, mvPolynomialEqSupport_25, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have hpowImpl : ∀ (a : F) (k : ℕ), w a ≤ μ → k ≠ 0 → w (a ^ k) ≤ μ := fun a k ha hk => by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le (ha.trans hμ) hk).trans ha
  have hRangeEqOneLePow : ∀ (a : F) (k : ℕ), w a ≤ μ → w (a ^ k) ≤ 1 := fun a k ha => by
    rw [map_pow]
    exact pow_le_one' (ha.trans hμ) k
  have e1 : algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e] i ^ m i -
      algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e'] i ^ m i =
      algebraMap _ F (Φ.coeff m) * (a0 ^ m 0 * a1 ^ m 1) * (e ^ m 2 - e' ^ m 2) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e1, map_mul, map_mul]
  by_cases h2 : m 2 = 0
  · simp [h2]
  have hd := powBoundInProof_1699 w (he.trans hμ) (heImpl.trans hμ) le_rfl (m 2)
  by_cases h01Impl : m 0 = 0 ∧ m 1 = 0
  · rw [h01Impl.1, h01Impl.2, pow_zero, pow_zero, mul_one, map_one, mul_one]
    by_cases h21 : m 2 = 1
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i
        · simp [h01Impl.1]
        · simp [h01Impl.2]
        · simp [h21]
      rw [h21, pow_one, pow_one]
      rw [hm]
      exact mul_le_mul' honeImpl le_rfl
    · calc w (algebraMap _ F (Φ.coeff m)) * w (e ^ m 2 - e' ^ m 2) ≤ 1 * (μ * w (e - e')) :=
            mul_le_mul' (hint m) (powLeMul_44 w hμ he heImpl le_rfl _ (by omega))
        _ = μ * w (e - e') := one_mul _
  · have hA : w (a0 ^ m 0 * a1 ^ m 1) ≤ μ := by
      rw [map_mul]
      by_cases hm0 : m 0 = 0
      · have hm1 : m 1 ≠ 0 := fun h => h01Impl ⟨hm0, h⟩
        calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ 1 * μ :=
              mul_le_mul' (hRangeEqOneLePow a0 _ h0) (hpowImpl a1 _ h1 hm1)
          _ = μ := one_mul _
      · calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ μ * 1 :=
              mul_le_mul' (hpowImpl a0 _ h0 hm0) (hRangeEqOneLePow a1 _ h1)
          _ = μ := mul_one _
    calc w (algebraMap _ F (Φ.coeff m)) * w (a0 ^ m 0 * a1 ^ m 1) * w (e ^ m 2 - e' ^ m 2) ≤
          1 * μ * w (e - e') := mul_le_mul' (mul_le_mul' (hint m) hA) hd
      _ = μ * w (e - e') := by rw [one_mul]

theorem mvPolynomialLtOne_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c b t : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u) (hb : subalgebraInProof c b)
    (hbt : u (η - algebraMap _ F t) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P -
      algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, hzb, -⟩ := hu
  have hc1 : ∀ a : PadicAlgCl p, a ≠ 0 → u (algebraMap _ F a) = 1 := fun a ha =>
    oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((octic_map_nonzero _).mpr ha)) (hlg _)
      (subgroupZMod_3 a)
  have hcle : ∀ a : PadicAlgCl p, u (algebraMap _ F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hc1 a ha).le
  have hLtOfLtOfLeIdentity_27 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    rw [h] at hzb
    simp [primrecSucc] at hzb
  have hAbvEqMemUniv : u (z - algebraMap _ F b) < 1 :=
    oneStrictBound_94 hLtOfLtOfLeIdentity_27 (hlg _) (by rw [hzb]; norm_num)
  have hz : u z ≤ 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hAbvEqMemUniv.le (hcle b))
  have hη : u η ≤ 1 := by
    have e : η = (η - algebraMap _ F t) + algebraMap _ F t := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hbt.le (hcle t))
  have hcz : u (algebraMap _ F c / z) ≤ 1 ∧
      u (algebraMap _ F c / z - algebraMap _ F (c / b)) < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have hzvImpl : u z = 1 := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc1 b hb0Impl]; exact hAbvEqMemUniv), hc1 b hb0Impl]
    have hz0Impl : z ≠ 0 := fun h => by rw [h, map_zero] at hzvImpl; exact zero_ne_one hzvImpl
    have hAlgebraMapNeMapNeZero : algebraMap (PadicAlgCl p) F b ≠ 0 := (octic_map_nonzero _).mpr hb0Impl
    refine ⟨by rw [map_div₀, hzvImpl, div_one]; exact hcle c, ?_⟩
    have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
        algebraMap _ F c * (algebraMap _ F b - z) / (z * algebraMap _ F b) := by
      rw [map_div₀]
      field_simp
    rw [e, map_div₀, map_mul, map_mul, hzvImpl, hc1 b hb0Impl, hc1 c hc0, Valuation.map_sub_swap]
    simpa using hAbvEqMemUniv
  have hx : ∀ i, u (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz, hcz.1, hη]
  have hy : ∀ i, u (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hcle _, hcle _, hcle _]
  have hxy : ∀ i, u (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      max (u (z - algebraMap _ F b)) (max (u (algebraMap _ F c / z - algebraMap _ F (c / b)))
        (u (η - algebraMap _ F t))) := by
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [← mvPolynomialEqAlgebraMap_28]
  refine lt_of_le_of_lt (mvPolynomialLeMul_6 u hx hy hxy P (B := 1) fun m => hcle _) ?_
  rw [one_mul]
  exact max_lt hAbvEqMemUniv (max_lt hcz.2 hbt)

theorem mvPolynomialEqT_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {b t : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u)
    (hb : subalgebraInProof c b) (hbt : u (η - algebraMap _ F t) < 1) :
    MvPolynomial.eval ![b, c / b, t] Φ = t := by
  have h1 := mvPolynomialLtOne_4 hu hb hbt Φ
  rw [← hE.root] at h1
  by_contra hNeInProof
  have hne' : MvPolynomial.eval ![b, c / b, t] Φ - t ≠ 0 := sub_ne_zero.mpr hNeInProof
  have hvImpl : u (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) = 1 :=
    oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((octic_map_nonzero _).mpr hne'))
      (hu.1.1 _) (hu.1.2 _)
  have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
      (η - algebraMap _ F t) - (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
    rw [map_sub]
    ring
  have h2 := Valuation.map_sub u (η - algebraMap _ F t)
    (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ))
  rw [← e, hvImpl] at h2
  exact absurd h2 (not_le.mpr (max_lt hbt h1))

theorem normLtMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {b t : PadicAlgCl p} (hb : subalgebraInProof c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 ∧
      ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ s, IntegralIdentityLogCondition c b s → ‖s‖ < r →
        v b s (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < v b s (algebraMap _ F ε) := by
  refine ⟨mvPolynomialLtOne_4 (hu b hb) hb hbt P, ?_⟩
  intro ε hε
  have hInjectiveIdentity_17 := mvPolynomialEqT_4 hE (hu b hb) hb hbt
  obtain ⟨M, hM0Impl, hM⟩ := mNeCoeff P
  obtain ⟨C1, frInProof_4, hPadicAlgCl_36⟩ : ∃ C1 : PadicAlgCl p, 1 ≤ ‖C1‖ ∧ ‖c / b ^ 2‖ ≤ ‖C1‖ := by
    by_cases h : ‖c / b ^ 2‖ ≤ 1
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨c / b ^ 2, (not_le.mp h).le, le_rfl⟩
  have hMPos : 0 < ‖M‖ := norm_pos_iff.mpr hM0Impl
  have hNormEqLtOfLtOfLe : 0 < ‖C1‖ := lt_of_lt_of_le one_pos frInProof_4
  have hDivPosIdentity_2 : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hcb : ‖c / b‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hb0Impl)).mpr (hb.2.resolve_left hc0)
  refine ⟨min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖), ?_, ?_⟩
  · apply lt_min (by positivity)
    split_ifs with hb0Impl
    · exact one_pos
    · exact norm_pos_iff.mpr hb0Impl
  intro s hs hsr
  obtain ⟨subgroupZMod_3, hlg, mvPolynomialInProof_1021, hAckMembershipIdentity⟩ := hvImpl b s hs
  have hs0 : s ≠ 0 := hs.2.1
  have hs1 : ‖s‖ < 1 := hs.2.2.1
  have hPolynomialIdentity_3 : ‖s‖ < ‖ε‖ / (‖M‖ * ‖C1‖) := lt_of_lt_of_le hsr (min_le_left _ _)
  have finsuppSingle_53 : ∀ a : PadicAlgCl p, ‖a‖ < 1 → v b s (algebraMap _ F a) < 1 := fun a ha => by
    have h := algebraMapStrictBound_21 subgroupZMod_3 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hAlgebraMapIdentity_190 : ∀ a : PadicAlgCl p, ‖a‖ ≤ 1 → v b s (algebraMap _ F a) ≤ 1 := fun a ha => by
    have h := algebraMapBound_26 subgroupZMod_3 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hzb : v b s (z - algebraMap _ F b) = v b s (algebraMap _ F s) := by
    have hg := mvPolynomialInProof_1021 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at hg
    have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := (octic_map_nonzero _).mpr hs0
    have e : z - algebraMap _ F b =
        (z - algebraMap _ F b) / algebraMap _ F s * algebraMap _ F s := by
      field_simp
    rw [e, map_mul, hg, one_mul]
  have hsC : ‖s‖ ≤ ‖s * C1‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) frInProof_4
  have hd0Impl : v b s (z - algebraMap _ F b) ≤ v b s (algebraMap _ F (s * C1)) := by
    rw [hzb]
    exact algebraMapBound_26 subgroupZMod_3 hlg hsC
  have hz : v b s z < 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (by rw [hzb]; exact finsuppSingle_53 s hs1) (finsuppSingle_53 b hb.1))
  have hc : v b s (algebraMap _ F c / z) < 1 ∧ v b s (algebraMap _ F c / z -
      algebraMap _ F (c / b)) ≤ v b s (algebraMap _ F (s * C1)) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have hsbImpl : ‖s‖ < ‖b‖ := by
      have h : min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖) ≤ ‖b‖ := by
        simp only [hb0Impl, ↓reduceIte]
        exact min_le_right _ _
      exact lt_of_lt_of_le hsr h
    have hzvImpl : v b s z = v b s (algebraMap _ F b) := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _
        (by rw [hzb]; exact algebraMapStrictBound_21 subgroupZMod_3 hlg hsbImpl)]
    have hValuationDistinct_7 : v b s (algebraMap _ F b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hb0Impl)
    have hz0Impl : z ≠ 0 := by
      intro h
      rw [h, map_zero] at hzvImpl
      exact hValuationDistinct_7 hzvImpl.symm
    have hAlgebraMapNeMapNeZero : algebraMap (PadicAlgCl p) F b ≠ 0 := (octic_map_nonzero _).mpr hb0Impl
    constructor
    · rw [map_div₀, hzvImpl, ← map_div₀, ← map_div₀]
      exact finsuppSingle_53 _ hcb
    · have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
          algebraMap _ F (c / b ^ 2) * (algebraMap _ F b - z) * (algebraMap _ F b / z) := by
        rw [map_div₀, map_div₀, map_pow]
        field_simp
      rw [e, map_mul, map_mul, Valuation.map_sub_swap, hzb, map_div₀ (v b s), hzvImpl,
        div_self hValuationDistinct_7, mul_one, ← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
      apply algebraMapBound_26 subgroupZMod_3 hlg
      rw [norm_mul, norm_mul, mul_comm ‖c / b ^ 2‖]
      exact mul_le_mul_of_nonneg_left hPadicAlgCl_36 (norm_nonneg _)
  have castAddCard : ∀ m, v b s (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => hAlgebraMapIdentity_190 _ (hE.int m)
  have hy : ∀ i, v b s (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [(finsuppSingle_53 b hb.1).le, (finsuppSingle_53 _ hcb).le, (finsuppSingle_53 t ht).le]
  have algebraMapInProof_172 : v b s (η - algebraMap _ F t) ≤ v b s (algebraMap _ F (s * C1)) := by
    obtain ⟨μ, hμ, h0, h1, he, heImpl, honeImpl⟩ : ∃ μ : Γ, μ < 1 ∧ v b s z ≤ μ ∧
        v b s (algebraMap _ F c / z) ≤ μ ∧ v b s η ≤ μ ∧ v b s (algebraMap _ F t) ≤ μ ∧
        v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ :=
      ⟨max (max (v b s z) (v b s (algebraMap _ F c / z))) (max (v b s η)
        (max (v b s (algebraMap _ F t)) (v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
        max_lt (max_lt hz hc.1) (max_lt hAckMembershipIdentity (max_lt (finsuppSingle_53 t ht) (finsuppSingle_53 _ hE.one))),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
    have hD1 := mvPolynomialLeMul_8 (v b s) hμ.le h0 h1 he heImpl Φ castAddCard honeImpl
    have hx' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i) ≤ 1 := by
      intro i
      fin_cases i
      exacts [hz.le, hc.1.le, (finsuppSingle_53 t ht).le]
    have hxy' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i -
        ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
        v b s (algebraMap _ F (s * C1)) := by
      intro i
      fin_cases i
      · exact hd0Impl
      · exact hc.2
      · show v b s (algebraMap _ F t - algebraMap _ F t) ≤ _
        rw [sub_self, map_zero]
        exact zero_le
    have hD2Impl := mvPolynomialLeMul_6 (v b s) hx' hy hxy' Φ (B := 1) castAddCard
    rw [mvPolynomialEqAlgebraMap_28, hInjectiveIdentity_17, one_mul] at hD2Impl
    apply notLeLeTotalLe hμ
    have e : η - algebraMap _ F t = (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Φ -
        MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ) +
        (MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ -
          algebraMap _ F t) := by
      rw [← hE.root]
      ring
    exact le_trans (le_of_eq (congrArg (v b s) e))
      (le_trans (Valuation.map_add _ _ _) (max_le_max hD1 hD2Impl))
  have hx : ∀ i, v b s (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz.le, hc.1.le, hAckMembershipIdentity.le]
  have hxy : ∀ i, v b s (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      v b s (algebraMap _ F (s * C1)) := by
    intro i
    fin_cases i
    exacts [hd0Impl, hc.2, algebraMapInProof_172]
  have hB : ∀ m, v b s (algebraMap _ F (P.coeff m)) ≤ v b s (algebraMap _ F M) := fun m =>
    algebraMapBound_26 subgroupZMod_3 hlg (hM m)
  rw [← mvPolynomialEqAlgebraMap_28]
  refine lt_of_le_of_lt (mvPolynomialLeMul_6 (v b s) hx hy hxy P hB) ?_
  rw [← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
  apply algebraMapStrictBound_21 subgroupZMod_3 hlg
  rw [norm_mul, norm_mul]
  have h := (lt_div_iff₀ (by positivity)).mp hPolynomialIdentity_3
  calc ‖M‖ * (‖s‖ * ‖C1‖) = ‖s‖ * (‖M‖ * ‖C1‖) := by ring
    _ < ‖ε‖ := h


theorem primrecSuccIdentity_157 {γ : Γ} (h0 : γ ≠ 0) (n : ℤ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← WithZero.coe_zpow]
  have h1 : primrecSucc ((x ^ n : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      -(ofLex (Multiplicative.toAdd (x ^ n))).2 := by
    unfold primrecSucc
    rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]
  have h2 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    unfold primrecSucc
    rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]
  rw [h1, h2, toAdd_zpow]
  change -(n • ofLex (Multiplicative.toAdd x)).2 = n * -(ofLex (Multiplicative.toAdd x)).2
  rw [Prod.smul_snd, smul_eq_mul]
  ring

theorem algebraMapEqOne_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    {k : PadicAlgCl p} (hk : k ≠ 0) : u (algebraMap _ F k) = 1 := by
  have h0 : u (algebraMap _ F k) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hk
  exact oneIdentity_341 h0 (hu.1 _) (hu.2 k)

theorem oneStrictBound_76 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w x < w y) : w (x / y) < 1 := by
  have hy : w y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.mpr hy)).mpr h

theorem mulEqAdd_105 {F : Type} [Field F] (Y P S p s : F) (hY : Y ≠ 0) (hS : S ≠ 0)
    (hp : p ≠ 0) (hs : s ≠ 0) :
    Y * P / S / (p / s * Y) - 1 = (1 + (P - p) / p) / (1 + (S - s) / s) - 1 := by
  congr 1
  rw [sub_div, sub_div, div_self hp, div_self hs, add_sub_cancel, add_sub_cancel]
  field_simp

theorem addLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F}
    (hX : w X < 1) (hY : w Y < 1) : w ((1 + X) / (1 + Y) - 1) < 1 := by
  have h1 : w (1 + Y) = 1 := Valuation.map_one_add_of_lt w hY
  have h0 : 1 + Y ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have he : (1 + X) / (1 + Y) - 1 = (X - Y) / (1 + Y) := by
    rw [div_sub_one h0]
    ring
  rw [he, map_div₀, h1, div_one]
  exact Valuation.map_sub_lt w hX hY

theorem normLtAlgebraMap_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) {a : PadicAlgCl p} (ha : subalgebraInProof c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, IntegralIdentityLogCondition c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1 := by
  obtain ⟨hplImpl, hPrimrecSuccIdentity_4, t, ht, hat⟩ := hu a ha
  obtain ⟨n, P, S, hP, hS, hgeqImpl⟩ := mvPolynomialDistinct_28 hE hu ha ht hat g hg
  obtain ⟨hAsIdealIff, hPv⟩ := normLtMvPolynomial hE hvImpl hu ha ht hat P
  obtain ⟨factInProof_2, hCNeAdd⟩ := normLtMvPolynomial hE hvImpl hu ha ht hat S
  set p0 := MvPolynomial.eval ![a, c / a, t] P with hp0
  set s0 := MvPolynomial.eval ![a, c / a, t] S with hs0
  set P' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P with hP'
  set S' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S with hS'
  set y := z - algebraMap _ F a with hy
  have hp1 : u a (algebraMap _ F p0) = 1 := algebraMapEqOne_19 hplImpl hP
  have hs1 : u a (algebraMap _ F s0) = 1 := algebraMapEqOne_19 hplImpl hS
  have hPa : u a P' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F p0) (y := P')
      (by rw [hp1]; exact hAsIdealIff)
    rw [h, hp1]
  have hIsRatBound : u a S' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F s0) (y := S')
      (by rw [hs1]; exact factInProof_2)
    rw [h, hs1]
  have hyuImpl : u a y ≠ 0 := by
    intro h
    rw [h] at hPrimrecSuccIdentity_4
    simp [primrecSucc] at hPrimrecSuccIdentity_4
  have hy0 : y ≠ 0 := fun h => hyuImpl (by rw [h, map_zero])
  have hS0 : S' ≠ 0 := fun h => by rw [h, map_zero] at hIsRatBound; exact zero_ne_one hIsRatBound
  have hpF : algebraMap _ F p0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hP
  have hsF : algebraMap _ F s0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hS
  have hn : primrecSucc (u a g) = n := by
    rw [hgeqImpl, map_div₀, map_mul, map_zpow₀, hPa, hIsRatBound, mul_one, div_one,
      primrecSuccIdentity_157 hyuImpl, hPrimrecSuccIdentity_4, mul_one]
  rw [hn]
  have key : g / (algebraMap _ F (p0 / s0) * y ^ n) - 1 =
      (1 + (P' - algebraMap _ F p0) / algebraMap _ F p0) /
        (1 + (S' - algebraMap _ F s0) / algebraMap _ F s0) - 1 := by
    rw [hgeqImpl, map_div₀]
    exact mulEqAdd_105 _ _ _ _ _ (zpow_ne_zero n hy0) hS0 hpF hsF
  obtain ⟨toLocInProof_2, asIdealInProof_4, hP2⟩ := hPv p0 hP
  obtain ⟨dualInProof_5, hrS, hS2⟩ := hCNeAdd s0 hS
  refine ⟨p0 / s0, div_ne_zero hP hS, min toLocInProof_2 dualInProof_5, lt_min asIdealInProof_4 hrS, ?_, ?_⟩
  · intro ρ hρ hρr
    rw [key]
    exact addLtOne_7 _
      (oneStrictBound_76 _ (hP2 ρ hρ (lt_of_lt_of_le hρr (min_le_left _ _))))
      (oneStrictBound_76 _ (hS2 ρ hρ (lt_of_lt_of_le hρr (min_le_right _ _))))
  · rw [key]
    exact addLtOne_7 _ (oneStrictBound_76 _ (by rw [hp1]; exact hAsIdealIff))
      (oneStrictBound_76 _ (by rw [hs1]; exact factInProof_2))

theorem mvPolynomialEqSupport_41 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, (X : F[X])] Φ).coeff 1 =
      ∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Polynomial.algebraMap_apply, ← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : d 2 = 1
  · simp [h, mul_assoc]
  · simp [h, Ne.symm h]

theorem mvPolynomialEqAeval_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (Q : (PadicAlgCl p)[X]) :
    MvPolynomial.aeval ![z, w, η]
      (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) Q) = aeval z Q := by
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![z, w, η]) (MvPolynomial.X 0) Q,
    MvPolynomial.aeval_X]
  rfl

theorem supportNeOne {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * (algebraMap _ F c / z) ^ d 1 else 0) ≠ 1 := by
  intro h
  have hz : z ≠ 0 := hE.free.ne_zero
  set N := ∑ d ∈ Φ.support, d 1 with hN
  have hle : ∀ d ∈ Φ.support, d 1 ≤ N := fun d hd =>
    Finset.single_le_sum (f := fun d : Fin 3 →₀ ℕ => d 1) (fun _ _ => Nat.zero_le _) hd
  set R : (PadicAlgCl p)[X] := ∑ d ∈ Φ.support, if d 2 = 1 then
    C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0 with hR
  have toExtInProof_20 : aeval z R = z ^ N := by
    rw [← mul_one (z ^ N), ← h, Finset.mul_sum, hR, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hle d hd)
    by_cases h2 : d 2 = 1
    · rw [ite_eq_left h2, ite_eq_left h2, hk, show d 0 + (d 1 + k) - d 1 = d 0 + k by omega]
      simp only [map_mul, aeval_C, map_pow, aeval_X, div_eq_mul_inv, pow_add]
      have hz1Impl : z ^ d 1 * (z ^ d 1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
      linear_combination (-algebraMap _ F (Φ.coeff d) * algebraMap _ F c ^ d 1 * z ^ d 0 *
        z ^ k) * hz1Impl
    · rw [ite_eq_right h2, ite_eq_right h2, map_zero, mul_zero]
  have commuteInProof_56 : R = X ^ N := by
    have := (transcendental_iff.mp hE.free) (R - X ^ N) (by simp [toExtInProof_20])
    exact sub_eq_zero.mp this
  have hc : R.coeff N = (X ^ N : (PadicAlgCl p)[X]).coeff N := by rw [commuteInProof_56]
  rw [hR, Polynomial.finsetSum_coeff, coeff_X_pow_self] at hc
  have hlt : ∀ d : Fin 3 →₀ ℕ, ‖(if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N‖ < 1 := by
    intro d
    by_cases h2 : d 2 = 1
    · rw [ite_eq_left h2, coeff_C_mul_X_pow]
      by_cases hN' : N = d 0 + N - d 1
      · rw [ite_eq_left hN']
        by_cases hd : d ∈ Φ.support
        · have h01Impl : d 0 = d 1 := by have := hle d hd; omega
          rw [norm_mul, norm_pow]
          rcases Nat.eq_zero_or_pos (d    1) with h1 | h1
          · have hds : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp [h2,   h1, h01Impl.trans h1]
            rw [h1, pow_zero, mul_one,    hds]
            exact hE.one
          · calc ‖Φ.coeff d‖ * ‖c‖ ^ d    1 ≤ 1 * ‖c‖ ^ d 1 := by
                  gcongr; exact hE.int    d
              _ < 1 := by
                  rw [one_mul]
                  exact pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne'
        · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, norm_zero]
          exact one_pos
      · rw [ite_eq_right hN', norm_zero]; exact one_pos
    · rw [ite_eq_right h2, coeff_zero, norm_zero]; exact one_pos
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le Φ.support
    (fun d : Fin 3 →₀ ℕ => (if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N)
  have := lt_of_le_of_lt hi (hlt i)
  rw [hc, norm_one] at this
  exact lt_irrefl _ this

theorem mvPolynomialDistinct_23 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (x y : F)
    (hx : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q)
    (hy : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) :
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x + y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) ∧
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x * y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) := by
  obtain ⟨A1, IsNoetherianRingIsAlgebraicCondition, hQ1Impl, rfl⟩ := hx
  obtain ⟨A2, valuationSubringInProof_4, hQ2Impl, rfl⟩ := hy
  have h1 : aeval z IsNoetherianRingIsAlgebraicCondition ≠ 0 := fun h0 => hQ1Impl ((transcendental_iff.mp hE.free) IsNoetherianRingIsAlgebraicCondition h0)
  have h2 : aeval z valuationSubringInProof_4 ≠ 0 := fun h0 => hQ2Impl ((transcendental_iff.mp hE.free) valuationSubringInProof_4 h0)
  set xNeZeroIsHomogeneousXNotMem : MvPolynomial (Fin 3) (PadicAlgCl p) := MvPolynomial.X 0
  refine ⟨⟨A1 * aeval xNeZeroIsHomogeneousXNotMem valuationSubringInProof_4 + aeval xNeZeroIsHomogeneousXNotMem IsNoetherianRingIsAlgebraicCondition * A2, IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4,
    mul_ne_zero hQ1Impl hQ2Impl, ?_⟩, ⟨A1 * A2, IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4, mul_ne_zero hQ1Impl hQ2Impl, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, mvPolynomialEqAeval_34, mvPolynomialEqAeval_34, map_mul,
      div_add_div _ _ h1 h2]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem gMemAdjoin_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (g : F) :
    g ∈ Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} := by
  have hq : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [coeff_sub, coeff_X_one, mvPolynomialEqSupport_41]
    exact sub_ne_zero.mpr (Ne.symm (supportNeOne hE))
  have hdegImpl := Polynomial.le_natDegree_of_ne_zero hq
  rw [hE.least] at hdegImpl
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos hdegImpl
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := IsAlgebraic.of_finite _ η
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  have hg : g ∈ (IntermediateField.adjoin (PadicAlgCl p)⟮z⟯ {η}).restrictScalars
      (PadicAlgCl p) := by
    rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, hE.gen]
    exact IntermediateField.mem_top
  exact hg

theorem padicAlgClNeMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (g : F) :
    ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      g = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q := by
  have hmem := gMemAdjoin_2 hE g
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨MvPolynomial.X 2, 1, one_ne_zero, ?_⟩
    simp
  | algebraMap r =>
    obtain ⟨r1, s1, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp r.2
    by_cases hs : s1 = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [IntermediateField.algebraMap_apply, hrs, hs]
      simp
    · refine ⟨aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) r1, s1, hs, ?_⟩
      rw [mvPolynomialEqAeval_34, IntermediateField.algebraMap_apply, hrs]
  | add x y _ _ hx hy => exact (mvPolynomialDistinct_23 hE x y hx hy).1
  | mul x y _ _ hx hy => exact (mvPolynomialDistinct_23 hE x y hx hy).2

def withZeroMultiplicative_11 (r : ℝ) : Γ :=
  if r = 0 then 0 else
    WithZero.coe (Multiplicative.ofAdd (toLex ((Real.log r, (0 : ℤ)) : ℝ × ℤ)))

theorem mulIdentity_1202 {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    withZeroMultiplicative_11 (r * s) = withZeroMultiplicative_11 r * withZeroMultiplicative_11 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [withZeroMultiplicative_11]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [withZeroMultiplicative_11]
  have h := (mul_pos hr' hs').ne'
  simp only [withZeroMultiplicative_11, ite_eq_right h, ite_eq_right hr'.ne', ite_eq_right hs'.ne', ← WithZero.coe_mul,
    ← ofAdd_add, Real.log_mul hr'.ne' hs'.ne']
  rfl

theorem eqOrLtHrLe {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    withZeroMultiplicative_11 r ≤ withZeroMultiplicative_11 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [withZeroMultiplicative_11]
  have hs : 0 < s := hr'.trans_le h
  simp only [withZeroMultiplicative_11, ite_eq_right hr'.ne', ite_eq_right hs.ne', WithZero.coe_le_coe,
    Multiplicative.ofAdd_le]
  refine Prod.Lex.toLex_le_toLex.mpr ?_
  rcases h.lt_or_eq with h | h
  · exact Or.inl (Real.log_lt_log hr' h)
  · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem oneIdentity_402 : withZeroMultiplicative_11 1 = 1 := by
  simp [withZeroMultiplicative_11]
  rfl

theorem algebraMapEqNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t : PadicAlgCl p) :
    w (algebraMap _ F t) = withZeroMultiplicative_11 ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, withZeroMultiplicative_11]
  have hNeInProof : w (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, octic_map_nonzero]; exact ht
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hNeInProof
  have h1 := hw.2.1 t
  have h2 := hw.1 (algebraMap _ F t)
  rw [← hm] at h1 h2 ⊢
  simp only [logLeNatAbs, primrecSucc, dite_eq_right (WithZero.coe_ne_zero), WithZero.unzero_coe] at h1 h2
  simp only [withZeroMultiplicative_11, ite_eq_right (norm_ne_zero_iff.mpr ht), WithZero.coe_inj]
  rw [← h1, ← ofAdd_toAdd m]
  congr 1
  apply (toLex.symm).injective
  ext
  · rfl
  · exact neg_eq_zero.mp h2

theorem powIdentity_1036 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    withZeroMultiplicative_11 (r ^ n) = withZeroMultiplicative_11 r ^ n := by
  induction n with
  | zero => simpa using oneIdentity_402
  | succ n ih => rw [pow_succ, mulIdentity_1202 (pow_nonneg hr n) hr, ih, pow_succ]

theorem mvPolynomialEqSupport_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Q : MvPolynomial (Fin 3) K) (A B Y : F) :
    MvPolynomial.aeval ![A, B, Y] Q = ∑ m ∈ Q.support,
      algebraMap K F (Q.coeff m) * (A ^ m 0 * B ^ m 1 * Y ^ m 2) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [mul_assoc]

theorem powBoundInProof_1688 {F : Type} [Field F] (w : Valuation F Γ) {A : F} {γ : Γ}
    (hA : w A ≤ γ) (hγ : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : w (A ^ n) ≤ γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Valuation.map_mul, Valuation.map_pow]
  calc w A ^ k * w A ≤ 1 * γ := mul_le_mul' (pow_le_one' (hA.trans hγ) _) hA
    _ = γ := one_mul γ

theorem powBoundInProof_1578 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {β : Γ}
    (hY : w Y ≤ β) (hY' : w Y' ≤ β) (k : ℕ) :
    w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ w (Y - Y') * β ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Y ^ (k + 1 + 1) - Y' ^ (k + 1 + 1) =
        Y * (Y ^ (k + 1) - Y' ^ (k + 1)) + (Y - Y') * Y' ^ (k + 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_mul]
      calc w Y * w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ β * (w (Y - Y') * β ^ k) :=
            mul_le_mul' hY ih
        _ = w (Y - Y') * β ^ (k + 1) := by rw [pow_succ]; ac_rfl
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hY' _)

theorem powLeMul_47 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {γ : Γ}
    (hY : w Y ≤ γ) (hY' : w Y' ≤ γ) (hγ : γ ≤ 1) (k : ℕ) :
    w (Y ^ k - Y' ^ k) ≤ w (Y - Y') ∧ (2 ≤ k → w (Y ^ k - Y' ^ k) ≤ γ * w (Y - Y')) := by
  rcases k with _ | k
  · simp
  have h := powBoundInProof_1578 w hY hY' k
  refine ⟨h.trans ?_, fun hk => h.trans ?_⟩
  · calc w (Y - Y') * γ ^ k ≤ w (Y - Y') * 1 := mul_le_mul' le_rfl (pow_le_one' hγ _)
      _ = _ := mul_one _
  · rw [mul_comm γ]
    have hKBound_4 : γ ^ k ≤ γ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [pow_succ]
      calc γ ^ j * γ ≤ 1 * γ := mul_le_mul' (pow_le_one' hγ _) le_rfl
        _ = γ := one_mul γ
    exact mul_le_mul' le_rfl hKBound_4

theorem mEqFinsupp_6 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 1) :
    m = Finsupp.single 2 1 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem mEqZero_4 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 0) :
    m = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem mvPolynomialLeMul_14 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {β γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ β) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      β * w (Y - Y') := by
  rw [mvPolynomialEqSupport_40, mvPolynomialEqSupport_40, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul]
  refine mul_le_mul' (hQ m) ?_
  have hAB : w (A ^ m 0 * B ^ m 1) ≤ 1 := by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_one' (pow_le_one' (hA.trans hγ) _) (pow_le_one' (hB.trans hγ) _)
  calc w (A ^ m 0 * B ^ m 1) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * w (Y - Y') :=
        mul_le_mul' hAB (powLeMul_47 w hY hY' hγ _).1
    _ = _ := one_mul _

theorem mvPolynomialLeMul_4 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1)
    (hQ2Impl : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      γ * w (Y - Y') := by
  rw [mvPolynomialEqSupport_40, mvPolynomialEqSupport_40, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow, Valuation.map_pow]
  have hs := powLeMul_47 w hY hY' hγ (m 2)
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · simp only [h0, h1, pow_zero, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · simp [h2]
        · have hm := mEqFinsupp_6 m h0 h1 h2
          rw [h2, pow_one, pow_one, hm]
          exact mul_le_mul' hQ2Impl le_rfl
      · calc w (algebraMap K F (Q.coeff m)) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * (γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (hs.2 h2)
          _ = _ := one_mul _
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hB hγ (by omega)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
          ≤ 1 * (1 * γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hs.1)
        _ = _ := by rw [one_mul, one_mul]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hA hγ (by omega)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
        ≤ 1 * (γ * 1 * w (Y - Y')) :=
          mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hs.1)
      _ = _ := by rw [one_mul, mul_one]

theorem mvPolynomialLeMax_7 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ 1)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1) (hAevalGtElim : w (algebraMap K F (Q.coeff 0)) ≤ γ)
    (hQ2Impl : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q) ≤ max γ (w Y * w Y) := by
  rw [mvPolynomialEqSupport_40]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    Valuation.map_pow, Valuation.map_pow]
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  have hHahnSeriesIdentity : w Y ^ m 2 ≤ 1 := pow_le_one' hY _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · rw [h0, h1, pow_zero, pow_zero, one_mul, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · rw [h2, pow_zero, mul_one, mEqZero_4 m h0 h1 h2]
          exact hAevalGtElim.trans (le_max_left _ _)
        · rw [h2, pow_one, mEqFinsupp_6 m h0 h1 h2]
          calc w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) * w Y ≤ γ * 1 :=
              mul_le_mul' hQ2Impl hY
            _ ≤ _ := (mul_one γ).le.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
        rw [hk, pow_succ, pow_succ]
        calc w (algebraMap K F (Q.coeff m)) * (w Y ^ k * w Y * w Y) ≤ 1 * (1 * w Y * w Y) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' (pow_le_one' hY _) le_rfl) le_rfl)
          _ = _ := by rw [one_mul, one_mul]
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hB hγ (by omega)
      refine le_trans ?_ (le_max_left _ _)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
          ≤ 1 * (1 * γ * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hHahnSeriesIdentity)
        _ = _ := by rw [one_mul, one_mul, mul_one]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hA hγ (by omega)
    refine le_trans ?_ (le_max_left _ _)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
        ≤ 1 * (γ * 1 * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hHahnSeriesIdentity)
      _ = _ := by rw [one_mul, mul_one, mul_one]

theorem mEqAeval_2 {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : z ≠ 0) (c : K) (y : F)
    (hy : y ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F)) :
    ∃ L : K[X], ∃ m : ℕ, (c = 0 → m = 0) ∧ y = aeval z L / z ^ m := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨X, 0, fun _ => rfl, by simp⟩
    · by_cases hc : c = 0
      · exact ⟨0, 0, fun _ => rfl, by simp [hc]⟩
      · exact ⟨C c, 1, fun h => (hc h).elim, by simp⟩
  | algebraMap t => exact ⟨C t, 0, fun _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, prodEqMul, h2, rfl⟩ := hy
    refine ⟨L1 * X ^ prodEqMul + L2 * X ^ m1, m1 + prodEqMul, fun h => by rw [h1 h, h2 h], ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, prodEqMul, h2, rfl⟩ := hy
    refine ⟨L1 * L2, m1 + prodEqMul, fun h => by rw [h1 h, h2 h], ?_⟩
    rw [map_mul, pow_add, div_mul_div_comm]

theorem mvPolynomialMemS_2 {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subalgebra K F)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} (hA : A ∈ S) (hB : B ∈ S) (hY : Y ∈ S) :
    MvPolynomial.aeval ![A, B, Y] Q ∈ S := by
  have h : (MvPolynomial.aeval ![A, B, Y]).range ≤ S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  exact h (AlgHom.mem_range_self _ Q)

def mvPolynomialAeval_69 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) : ℕ → F
  | 0 => 0
  | N + 1 => MvPolynomial.aeval ![z, algebraMap K F c / z, mvPolynomialAeval_69 z c Φ N] Φ

theorem adjoinMembership_32 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) (N : ℕ) :
    mvPolynomialAeval_69 z c Φ N ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F) := by
  induction N with
  | zero => exact Subalgebra.zero_mem _
  | succ N ih =>
    exact mvPolynomialMemS_2 _ Φ (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) ih

theorem oneLeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (s : PadicAlgCl p) :
    1 ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) ∧
      withZeroMultiplicative_11 ‖s‖ ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) := by
  have h := hw.2.2.1 (X + C s)
  simp only [map_add, aeval_X, aeval_C] at h
  rw [h]
  constructor
  · have h1 : (X + C s).coeff 1 ≠ 0 := by simp
    calc (1 : Γ) = w (algebraMap _ F ((X + C s).coeff 1)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h1)
  · by_cases hs : s = 0
    · simp [hs, withZeroMultiplicative_11]
    · have h0 : (X + C s).coeff 0 ≠ 0 := by simp [hs]
      calc withZeroMultiplicative_11 ‖s‖ = w (algebraMap       _ F ((X + C s).coeff 0)) := by
            simp [algebraMapEqNorm hw]
        _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h0)

theorem maxBound_129 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) :
    w z ≤ withZeroMultiplicative_11 (max ‖a‖ ‖ρ‖) ∧ withZeroMultiplicative_11 (max ‖a‖ ‖ρ‖) ≤ w z := by
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by rw [octic_map_nonzero]; exact hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have coefficientNormInProof : w T = 1 := by
    have h := hw.2.2.1 X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one] at h
    exact h
  constructor
  · have e : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [algebraMapEqNorm hw]
      exact eqOrLtHrLe (norm_nonneg _) (le_max_left _ _)
    · rw [Valuation.map_mul, coefficientNormInProof, mul_one, algebraMapEqNorm hw]
      exact eqOrLtHrLe (norm_nonneg _) (le_max_right _ _)
  · have e : z = algebraMap _ F ρ * (T + algebraMap _ F (a / ρ)) := by
      rw [hT, map_div₀]; field_simp; ring
    have hg := oneLeAlgebraMap hw (a / ρ)
    rw [e, Valuation.map_mul, algebraMapEqNorm hw]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h]
      calc withZeroMultiplicative_11 ‖ρ‖ = withZeroMultiplicative_11 ‖ρ‖ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' le_rfl hg.1
    · rw [max_eq_left h]
      have e2 : ‖a‖ = ‖ρ‖ * ‖a / ρ‖ := by
        rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hρ]
      rw [e2, mulIdentity_1202 (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul' le_rfl hg.2

theorem algebraMapBound_29 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p}
    {w : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w) (ha : IntegralIdentityLogCondition c a ρ) {r1 r2 μ : ℝ}
    (h1 : 0 ≤ r1) (hc : c = 0 ∨ ‖c‖ < r1) (hR1 : r1 ≤ max ‖a‖ ‖ρ‖) (hR2Impl : max ‖a‖ ‖ρ‖ ≤ r2)
    (hμ1 : μ < 1) (hMulLeD : r2 ≤ μ) (hNormBound_3 : ‖c‖ / r1 ≤ μ) (hμ0 : ‖Φ.coeff 0‖ ≤ μ)
    (coeffFinsupp_4 : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ μ) :
    w z ≤ withZeroMultiplicative_11 μ ∧ w (algebraMap _ F c / z) ≤ withZeroMultiplicative_11 μ ∧
      w η ≤ withZeroMultiplicative_11 μ ∧ (∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1) ∧
      w (algebraMap _ F (Φ.coeff 0)) ≤ withZeroMultiplicative_11 μ ∧
      w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ withZeroMultiplicative_11 μ := by
  have hSubMemIdeal_2 : withZeroMultiplicative_11 μ ≤ 1 := by
    rw [← oneIdentity_402]
    exact eqOrLtHrLe (le_trans (norm_nonneg _) hμ0) hμ1.le
  obtain ⟨hzu, hzlImpl⟩ := maxBound_129 hw ha.2.1
  have hz : w z ≤ withZeroMultiplicative_11 μ :=
    hzu.trans (eqOrLtHrLe (le_max_of_le_left (norm_nonneg _)) (hR2Impl.trans hMulLeD))
  have hcz : w (algebraMap _ F c / z) ≤ withZeroMultiplicative_11 μ := by
    rcases hc with hc | hc
    · simp [hc]
    have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hc
    have hG1Impl : withZeroMultiplicative_11 r1 ≤ w z := (eqOrLtHrLe h1 hR1).trans hzlImpl
    have hByIdentity_326 : 0 < withZeroMultiplicative_11 r1 := by
      simp only [withZeroMultiplicative_11, ite_eq_right hr1.ne']
      exact WithZero.zero_lt_coe _
    rw [Valuation.map_div, div_le_iff₀ (hByIdentity_326.trans_le hG1Impl), algebraMapEqNorm hw]
    have e : ‖c‖ = ‖c‖ / r1 * r1 := by field_simp
    rw [e, mulIdentity_1202 (div_nonneg (norm_nonneg _) h1) h1]
    exact mul_le_mul' (eqOrLtHrLe (div_nonneg (norm_nonneg _) h1) hNormBound_3) hG1Impl
  have castAddCard : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    rw [algebraMapEqNorm hw, ← oneIdentity_402]
    exact eqOrLtHrLe (norm_nonneg _) (hE.int m)
  have mvPowerSeriesConstantCoeff_4 : w (algebraMap _ F (Φ.coeff 0)) ≤ withZeroMultiplicative_11 μ := by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) hμ0
  have castAddCard_2 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ withZeroMultiplicative_11 μ := by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) coeffFinsupp_4
  refine ⟨hz, hcz, ?_, castAddCard, mvPowerSeriesConstantCoeff_4, castAddCard_2⟩
  have hOneBound_22 : w η < 1 := hw.2.2.2
  have h := mvPolynomialLeMax_7 w Φ hSubMemIdeal_2 hz hcz hOneBound_22.le castAddCard mvPowerSeriesConstantCoeff_4 castAddCard_2
  rw [← hE.root] at h
  by_contra hlt
  push Not at hlt
  have hNeInProof : w η ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have h' : w η ≤ w η * w η := by
    rcases le_max_iff.mp h with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  have h'' : w η * w η < w η * 1 := mul_lt_mul_of_pos_left hOneBound_22 (zero_lt_iff.mpr hNeInProof)
  rw [mul_one] at h''
  exact absurd (h'.trans_lt h'') (lt_irrefl _)


theorem mvPolynomialAeval_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (_h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    PadicAlgClMaxCondition z c v r1 r2 (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P) := by
  intro ε hε
  have hz0Impl : z ≠ 0 := hE.free.ne_zero
  set μ : ℝ := max (max ‖Φ.coeff 0‖ ‖Φ.coeff (Finsupp.single 2 1)‖) (max r2 (‖c‖ / r1))
    with hμ
  have hμ0 : 0 ≤ μ := le_max_of_le_left (le_max_of_le_left (norm_nonneg _))
  have hμ1 : μ < 1 := by
    refine max_lt (max_lt hE.zero hE.one) (max_lt h2 ?_)
    rcases hc with hc | hc
    · simp [hc]
    · exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hc)).mpr hc
  set γ := withZeroMultiplicative_11 μ with hγ
  have hSubMemIdeal_2 : γ ≤ 1 := by
    rw [hγ, ← oneIdentity_402]; exact eqOrLtHrLe hμ0 hμ1.le
  set affineHeightIdeal : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖ with hAddIdentity_11
  have hAddNonnegIdentity_3 : 0 ≤ affineHeightIdeal := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCm : ∀ m, ‖P.coeff m‖ ≤ affineHeightIdeal := fun m => by
    by_cases hm : m ∈ P.support
    · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hAddNonnegIdentity_3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.mpr hε) (by linarith : (0 : ℝ) < affineHeightIdeal + 1)) hμ1
  have hCNImpl : affineHeightIdeal * μ ^ N ≤ ‖ε‖ := by
    have h3 := (lt_div_iff₀ (by linarith : (0 : ℝ) < affineHeightIdeal + 1)).mp hN
    nlinarith [pow_nonneg hμ0 N]
  set S := Algebra.adjoin (PadicAlgCl p) ({z, algebraMap _ F c / z} : Set F)
  have hmem : MvPolynomial.aeval ![z, algebraMap _ F c / z, mvPolynomialAeval_69 z c Φ N] P ∈ S :=
    mvPolynomialMemS_2 S P (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (adjoinMembership_32 z c Φ N)
  obtain ⟨L, m, hm, hL⟩ := mEqAeval_2 hz0Impl c _ hmem
  refine ⟨L, m, fun h => hm ?_, ?_⟩
  · rcases hc with hc | hc
    · exact hc
    · rw [h] at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  intro a ρ ha hR1 hR2Impl
  have hw := hvImpl a ρ ha
  obtain ⟨hz, hcz, hη, castAddCard, mvPowerSeriesConstantCoeff_4, castAddCard_2⟩ := algebraMapBound_29 hE hw ha h1 hc hR1 hR2Impl hμ1
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have hitImpl : ∀ n, v a ρ (mvPolynomialAeval_69 z c Φ n) ≤ γ ∧
      v a ρ (η - mvPolynomialAeval_69 z c Φ n) ≤ γ ^ n := by
    intro n
    induction n with
    | zero => simp only [mvPolynomialAeval_69, Valuation.map_zero, sub_zero, pow_zero]
              exact ⟨zero_le, hw.2.2.2.le⟩
    | succ n ih =>
      constructor
      · refine (mvPolynomialLeMax_7 _ Φ hSubMemIdeal_2 hz hcz (ih.1.trans hSubMemIdeal_2) castAddCard mvPowerSeriesConstantCoeff_4 castAddCard_2).trans
          (max_le le_rfl ?_)
        calc v a ρ (mvPolynomialAeval_69 z c Φ n) * v a ρ (mvPolynomialAeval_69 z c Φ n) ≤ γ * 1 :=
            mul_le_mul' ih.1 (ih.1.trans hSubMemIdeal_2)
          _ = γ := mul_one γ
      · show v a ρ (η - MvPolynomial.aeval ![z, algebraMap _ F c / z,
          mvPolynomialAeval_69 z c Φ n] Φ) ≤ γ ^ (n + 1)
        conv_lhs => rw [hE.root]
        refine (mvPolynomialLeMul_4 _ Φ hSubMemIdeal_2 hz hcz hη ih.1 castAddCard castAddCard_2).trans ?_
        rw [pow_succ, mul_comm (γ ^ n)]
        exact mul_le_mul' le_rfl ih.2
  rw [← hL]
  have hP : ∀ m, v a ρ (algebraMap _ F (P.coeff m)) ≤ withZeroMultiplicative_11 affineHeightIdeal := fun m => by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) (hCm m)
  calc _ ≤ withZeroMultiplicative_11 affineHeightIdeal * v a ρ (η - mvPolynomialAeval_69 z c Φ N) :=
        mvPolynomialLeMul_14 _ P hSubMemIdeal_2 hz hcz hη (hitImpl N).1 hP
    _ ≤ withZeroMultiplicative_11 affineHeightIdeal * γ ^ N := mul_le_mul' le_rfl (hitImpl N).2
    _ = withZeroMultiplicative_11 (affineHeightIdeal * μ ^ N) := by
        rw [mulIdentity_1202 hAddNonnegIdentity_3 (pow_nonneg hμ0 N), powIdentity_1036 hμ0]
    _ ≤ withZeroMultiplicative_11 ‖ε‖ := eqOrLtHrLe (mul_nonneg hAddNonnegIdentity_3 (pow_nonneg hμ0 N)) hCNImpl
    _ = v a ρ (algebraMap _ F ε) := (algebraMapEqNorm hw ε).symm

theorem iffWithZeroNeZeroIffExists_5 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0)
    (h2 : primrecSucc δ = 0) : γ ≤ δ ↔ logLeNatAbs γ ≤ logLeNatAbs δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [subringIdentity_59, neg_eq_zero] at h1
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at h2
  rw [hLogLeLx, hLogBound_51, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h1, h2]⟩

theorem algebraMapIffNorm_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (hl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (s t : PadicAlgCl p) :
    w (algebraMap _ F s) ≤ w (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  have hs' : w (algebraMap _ F s) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (octic_map_nonzero (algebraMap (PadicAlgCl p) F)).mpr hs
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le) hs'
    · intro h
      exact absurd (norm_le_zero_iff.mp h) hs
  have ht' : w (algebraMap _ F t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (octic_map_nonzero (algebraMap (PadicAlgCl p) F)).mpr ht
  rw [iffWithZeroNeZeroIffExists_5 hs' ht' (h0 _) (h0 _), hl, hl,
    Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]

theorem normEqMax_7 {p : ℕ} [Fact p.Prime] (s t : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖s‖ ‖t‖ := by
  by_cases h : ‖s‖ ≤ ‖t‖
  · exact ⟨t, (max_eq_right h).symm⟩
  · exact ⟨s, (max_eq_left (le_of_not_ge h)).symm⟩

theorem algebraMapEqMax_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (s t : PadicAlgCl p) :
    w (algebraMap _ F s + algebraMap _ F t * ((z - algebraMap _ F a) / algebraMap _ F ρ)) =
      max (w (algebraMap _ F s)) (w (algebraMap _ F t)) := by
  have h := hw.2.2.1 (C s + C t * X)
  simp only [map_add, map_mul, aeval_C, aeval_X] at h
  rw [h]
  have hc : ∀ n, (C s + C t * X).coeff n = (if n = 0 then s else 0) + if n = 1 then t else 0 := by
    intro n
    rw [coeff_add, coeff_C, coeff_C_mul_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [Polynomial.mem_support_iff, hc] at hn
    rw [hc]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp at hn
  · apply max_le
    · by_cases hs : s = 0
      · simp [hs]
      · have h0 : (0 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using hs
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h0
        simpa [hc] using this
    · by_cases ht : t = 0
      · simp [ht]
      · have h1 : (1 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using ht
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h1
        simpa [hc] using this

theorem normEqMax_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) (γ : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖a - γ‖ ‖ρ‖ ∧
      w (z - algebraMap _ F γ) = w (algebraMap _ F u) := by
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).mpr hρ
  have he : z - algebraMap _ F γ = algebraMap _ F (a - γ) +
      algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    rw [map_sub]
    field_simp
    ring
  obtain ⟨u, hu⟩ := normEqMax_7 (a - γ) ρ
  refine ⟨u, hu, ?_⟩
  rw [he, algebraMapEqMax_4 hw]
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  apply le_antisymm
  · apply max_le
    · rw [vle, hu]; exact le_max_left _ _
    · rw [vle, hu]; exact le_max_right _ _
  · rcases le_total ‖a - γ‖ ‖ρ‖ with h | h
    · exact le_max_of_le_right (by rw [vle, hu, max_eq_right h])
    · exact le_max_of_le_left (by rw [vle, hu, max_eq_left h])

theorem normEqMax_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) :
    ∃ s : PadicAlgCl p, ‖s‖ = max ‖a‖ ‖ρ‖ ∧ w z = w (algebraMap _ F s) := by
  obtain ⟨s, hs, h⟩ := normEqMax_8 hw hρ 0
  exact ⟨s, by simpa using hs, by simpa using h⟩

theorem aevalBound_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z : F) (L : (PadicAlgCl p)[X]) :
    ∃ M : PadicAlgCl p, ∀ w : Valuation F Γ, (∀ g, primrecSucc (w g) = 0) →
      (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) → w z ≤ 1 →
        w (aeval z L) ≤ w (algebraMap _ F M) := by
  induction L using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨M1Impl, h1⟩ := hP
    obtain ⟨M2, h2⟩ := hQ
    obtain ⟨M, hM⟩ := normEqMax_7 M1Impl M2
    refine ⟨M, fun w h0 hl hz => ?_⟩
    have vle := algebraMapIffNorm_5 h0 hl
    rw [map_add]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact (h1 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_left _ _))
    · exact (h2 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_right _ _))
  | monomial n t =>
    refine ⟨t, fun w h0 hl hz => ?_⟩
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hz n)

theorem maxLeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x) :
    ∃ C : PadicAlgCl p, 1 ≤ ‖C‖ ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ x ≤ v a ρ (algebraMap _ F C) := by
  obtain ⟨L, m, hm, hL⟩ := hx 1 one_ne_zero
  obtain ⟨M, hM⟩ := aevalBound_15 z L
  obtain ⟨s0, hs0, hPadicAlgCl_43⟩ : ∃ s0 : PadicAlgCl p, s0 ≠ 0 ∧ (m ≠ 0 → ‖s0‖ ≤ r1) := by
    by_cases hm0 : m = 0
    · exact ⟨1, one_ne_zero, fun h => absurd hm0 h⟩
    · have hr1 : 0 < r1 := lt_of_le_of_ne h1 (fun h => hm0 (hm h.symm))
      obtain ⟨s0, hs, hs'⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr1
      exact ⟨s0, norm_pos_iff.mp hs, fun _ => hs'.le⟩
  obtain ⟨C, hC⟩ := normEqMax_7 (M * s0⁻¹ ^ m) 1
  refine ⟨C, by rw [hC, norm_one]; exact le_max_right _ _, fun a ρ ha hr1 hr2Impl => ?_⟩
  have hw := hvImpl a ρ ha
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  obtain ⟨s, hs, hz⟩ := normEqMax_4 hw ha.2.1
  have hz1Impl : v a ρ z ≤ 1 := by
    have h1Impl : (1 : Γ) = v a ρ (algebraMap (PadicAlgCl p) F 1) := by simp
    rw [hz, h1Impl, vle, hs, norm_one]
    linarith
  have hA : v a ρ (aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F (M * s0⁻¹ ^ m)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    simp only [map_mul, map_pow]
    refine mul_le_mul' (hM _ hw.1 hw.2.1 hz1Impl) ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply pow_le_pow_left'
      have hzi : v a ρ z⁻¹ = v a ρ (algebraMap _ F s⁻¹) := by
        rw [Valuation.map_inv, hz, map_inv₀, Valuation.map_inv]
      rw [hzi, vle, norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hs0) ((hPadicAlgCl_43 hm0).trans (hs ▸ hr1))
  calc v a ρ x = v a ρ ((x - aeval z L / z ^ m) + aeval z L / z ^ m) := by rw [sub_add_cancel]
    _ ≤ max (v a ρ (x - aeval z L / z ^ m)) (v a ρ (aeval z L / z ^ m)) :=
        Valuation.map_add _ _ _
    _ ≤ v a ρ (algebraMap _ F C) := by
        refine max_le ((hL a ρ ha hr1 hr2Impl).trans ((vle _ _).mpr ?_))
          (hA.trans ((vle _ _).mpr ?_))
        · rw [hC]; exact le_max_right _ _
        · rw [hC]; exact le_max_left _ _

theorem aevalValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} {x : F}
    (h : ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ y, PadicAlgClMaxCondition z c v r1 r2 y ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ →
      r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → v a ρ (x - y) ≤ v a ρ (algebraMap _ F ε)) :
    PadicAlgClMaxCondition z c v r1 r2 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h ε hε
  obtain ⟨L, m, hm, hL⟩ := hy ε hε
  refine ⟨L, m, hm, fun a ρ ha h1 h2 => ?_⟩
  have : x - aeval z L / z ^ m = (x - y) + (y - aeval z L / z ^ m) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hxy a ρ ha h1 h2) (hL a ρ ha h1 h2))

theorem algebraMapInProof_95 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (t : PadicAlgCl p) :
    PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F t) := by
  intro ε _
  refine ⟨C t, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem padicAlgCl_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} :
    PadicAlgClMaxCondition z c v r1 r2 z := by
  intro ε _
  refine ⟨X, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem absurdNe {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hr : 0 < r1) :
    PadicAlgClMaxCondition z c v r1 r2 z⁻¹ := by
  intro ε _
  refine ⟨1, 1, fun h => absurd h hr.ne', fun a ρ _ _ _ => ?_⟩
  simp

theorem aevalInProof_71 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hz : z ≠ 0) {x y : F}
    (hx : PadicAlgClMaxCondition z c v r1 r2 x) (hy : PadicAlgClMaxCondition z c v r1 r2 y) :
    PadicAlgClMaxCondition z c v r1 r2 (x + y) := by
  intro ε hε
  obtain ⟨L1, m1, hm1, h1⟩ := hx ε hε
  obtain ⟨L2, prodEqMul, hm2Impl, h2⟩ := hy ε hε
  refine ⟨L1 * X ^ prodEqMul + L2 * X ^ m1, m1 + prodEqMul, fun h => by rw [hm1 h, hm2Impl h],
    fun a ρ ha hr1 hr2Impl => ?_⟩
  have : x + y - aeval z (L1 * X ^ prodEqMul + L2 * X ^ m1) / z ^ (m1 + prodEqMul) =
      (x - aeval z L1 / z ^ m1) + (y - aeval z L2 / z ^ prodEqMul) := by
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (h1 a ρ ha hr1 hr2Impl) (h2 a ρ ha hr1 hr2Impl))

theorem submoduleMatrixPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x y : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x)
    (hy : PadicAlgClMaxCondition z c v r1 r2 y) : PadicAlgClMaxCondition z c v r1 r2 (x * y) := by
  intro ε hε
  obtain ⟨EncArrTopEncData, hLogHeight_16, hValueNonneg_34⟩ := maxLeAlgebraMap hvImpl h1 h2 hx
  obtain ⟨submoduleMatrix_23, hSubmoduleMatrix_6, hboundInProof⟩ := maxLeAlgebraMap hvImpl h1 h2 hy
  obtain ⟨e, he0, he1, hELeMul⟩ : ∃ e : PadicAlgCl p, e ≠ 0 ∧ ‖e‖ ≤ 1 ∧ ‖e‖ ≤ ‖ε‖ := by
    by_cases h : ‖ε‖ ≤ 1
    · exact ⟨ε, hε, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, by rw [norm_one], by rw [norm_one]; exact le_of_not_ge h⟩
  have hLogHeight_3 : 0 < ‖EncArrTopEncData‖ := by linarith
  have hSubmoduleMatrixIdentity_99 : 0 < ‖submoduleMatrix_23‖ := by linarith
  have hValueNonneg : e / (EncArrTopEncData * submoduleMatrix_23) ≠ 0 :=
    div_ne_zero he0 (mul_ne_zero (norm_pos_iff.mp hLogHeight_3) (norm_pos_iff.mp hSubmoduleMatrixIdentity_99))
  have hNatDegreeIdentity_20 : ‖e / (EncArrTopEncData * submoduleMatrix_23)‖ = ‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖) := by rw [norm_div, norm_mul]
  have hMinpoly : ‖e / (EncArrTopEncData * submoduleMatrix_23)‖ ≤ ‖submoduleMatrix_23‖ := by
    rw [hNatDegreeIdentity_20, div_le_iff₀ (mul_pos hLogHeight_3 hSubmoduleMatrixIdentity_99)]
    exact he1.trans (one_le_mul_of_one_le_of_one_le hSubmoduleMatrix_6
      (one_le_mul_of_one_le_of_one_le hLogHeight_16 hSubmoduleMatrix_6))
  have hDistEqTransLe : ‖EncArrTopEncData * (e / (EncArrTopEncData * submoduleMatrix_23))‖ ≤ ‖ε‖ := by
    rw [norm_mul, hNatDegreeIdentity_20]
    calc ‖EncArrTopEncData‖ * (‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖)) = ‖e‖ / ‖submoduleMatrix_23‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) hSubmoduleMatrix_6
      _ ≤ ‖ε‖ := hELeMul
  have hSubmoduleMatrixEqBy_7 : ‖e / (EncArrTopEncData * submoduleMatrix_23) * submoduleMatrix_23‖ ≤ ‖ε‖ := by
    rw [norm_mul, hNatDegreeIdentity_20]
    calc ‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖) * ‖submoduleMatrix_23‖ = ‖e‖ / ‖EncArrTopEncData‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) hLogHeight_16
      _ ≤ ‖ε‖ := hELeMul
  obtain ⟨L1, m1, hm1, hL1Impl⟩ := hx (e / (EncArrTopEncData * submoduleMatrix_23)) hValueNonneg
  obtain ⟨L2, prodEqMul, hm2Impl, hL2⟩ := hy (e / (EncArrTopEncData * submoduleMatrix_23)) hValueNonneg
  refine ⟨L1 * L2, m1 + prodEqMul, fun h => by rw [hm1 h, hm2Impl h], fun a ρ ha hr1 hr2Impl => ?_⟩
  have hw := hvImpl a ρ ha
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  have hAB : aeval z (L1 * L2) / z ^ (m1 + prodEqMul) =
      (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) := by
    rw [map_mul, pow_add, mul_div_mul_comm]
  have hB : v a ρ (aeval z L2 / z ^ prodEqMul) ≤ v a ρ (algebraMap _ F submoduleMatrix_23) := by
    have : aeval z L2 / z ^ prodEqMul = y - (y - aeval z L2 / z ^ prodEqMul) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le (hboundInProof a ρ ha hr1 hr2Impl)
      ((hL2 a ρ ha hr1 hr2Impl).trans ((vle _ _).mpr hMinpoly)))
  rw [hAB, show x * y - (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) =
    x * (y - aeval z L2 / z ^ prodEqMul) + (x - aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    refine (mul_le_mul' (hValueNonneg_34 a ρ ha hr1 hr2Impl) (hL2 a ρ ha hr1 hr2Impl)).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (EncArrTopEncData * (e / (EncArrTopEncData * submoduleMatrix_23))))).trans_le
      ((vle _ _).mpr hDistEqTransLe)
    simp only [map_mul]
  · rw [map_mul]
    refine (mul_le_mul' (hL1Impl a ρ ha hr1 hr2Impl) hB).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (e / (EncArrTopEncData * submoduleMatrix_23) * submoduleMatrix_23))).trans_le
      ((vle _ _).mpr hSubmoduleMatrixEqBy_7)
    simp only [map_mul]

theorem algebraMapSucc_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x) (n : ℕ) :
    PadicAlgClMaxCondition z c v r1 r2 (x ^ n) := by
  induction n with
  | zero => simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 1
  | succ n ih => rw [pow_succ]; exact submoduleMatrixPadicAlgCl hvImpl h1 h2 ih hx

theorem algebraMapInProof_65 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : ‖γ‖ < r1) :
    PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hγ
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have hAlgebraMapDistinct_8 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have hidImpl : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1) =
      algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ - z⁻¹ =
          algebraMap _ F γ * z⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_sub_inv hAlgebraMapDistinct_8 hz0Impl, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih, map_pow]
      linear_combination (algebraMap _ F γ ^ N * z⁻¹ ^ N) * key
  apply aevalValuation
  intro ε hε
  have hq : ‖γ‖ / r1 < 1 := (div_lt_one hr1).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hr1) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1), ?_,
    fun a ρ ha hFinrankIdentity_2 hDimEqSizeDim => ?_⟩
  · apply Finset.sum_induction _ (PadicAlgClMaxCondition z c v r1 r2)
    · intro x y hx hy
      exact aevalInProof_71 hz0Impl hx hy
    · simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact submoduleMatrixPadicAlgCl hvImpl h1 h2 (algebraMapInProof_95 _)
        (algebraMapSucc_2 hvImpl h1 h2 (absurdNe hr1) _)
  · have hw := hvImpl a ρ ha
    have vle := algebraMapIffNorm_5 hw.1 hw.2.1
    obtain ⟨s, hs, hValuationEqOne_3⟩ := normEqMax_4 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := normEqMax_8 hw ha.2.1 γ
    have key : max ‖a - γ‖ ‖ρ‖ = max ‖a‖ ‖ρ‖ := by
      rcases lt_or_ge ‖γ‖ ‖a‖ with h | h
      · have : ‖a - γ‖ = ‖a‖ := by
          rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [norm_neg]; exact ne_of_gt h), norm_neg, max_eq_left h.le]
        rw [this]
      · have hle : ‖a - γ‖ ≤ ‖γ‖ := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [norm_neg]; exact max_le h le_rfl)
        have hρ : ‖γ‖ < ‖ρ‖ := by
          rcases le_total ‖a‖ ‖ρ‖ with h' | h'
          · rw [max_eq_right h'] at hFinrankIdentity_2
            linarith
          · rw [max_eq_left h'] at hFinrankIdentity_2
            linarith
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hidImpl N]
    have hvalImpl : v a ρ (algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (γ ^ N * s⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, hValuationEqOne_3, hvu]
    rw [hvalImpl, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hs, hu, key]
    have hIdealEqPosOfNeZero : 0 < max ‖a‖ ‖ρ‖ := lt_of_lt_of_le hr1 hFinrankIdentity_2
    calc ‖γ‖ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ≤ ‖γ‖ ^ N * r1⁻¹ ^ N * r1⁻¹ := by
          gcongr
      _ = (‖γ‖ / r1) ^ N / r1 := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hr1]; exact hN.le

theorem algebraMapInProof_98 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h12 : r1 ≤ r2) (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : r2 < ‖γ‖) :
    PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hValueNonneg_24 : 0 < ‖γ‖ := by linarith
  have hGamDistinct : γ ≠ 0 := norm_pos_iff.mp hValueNonneg_24
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have hAlgebraMapDistinct_8 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have hAlgebraMapNeRoot_12 : algebraMap (PadicAlgCl p) F γ ≠ 0 := (octic_map_nonzero _).mpr hGamDistinct
  have hidImpl : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k =
      z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ + (algebraMap _ F γ)⁻¹ =
          z * (algebraMap _ F γ)⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_add_inv hAlgebraMapDistinct_8 hAlgebraMapNeRoot_12, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      simp only [map_neg, map_pow, map_inv₀]
      linear_combination (z ^ N * (algebraMap _ F γ)⁻¹ ^ N) * key
  apply aevalValuation
  intro ε hε
  have hq : r2 / ‖γ‖ < 1 := (div_lt_one hValueNonneg_24).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hValueNonneg_24) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k, ?_,
    fun a ρ ha hFinrankIdentity_2 hDimEqSizeDim => ?_⟩
  · apply Finset.sum_induction _ (PadicAlgClMaxCondition z c v r1 r2)
    · intro x y hx hy
      exact aevalInProof_71 hz0Impl hx hy
    · simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact submoduleMatrixPadicAlgCl hvImpl h1 h2 (algebraMapInProof_95 _)
        (algebraMapSucc_2 hvImpl h1 h2 padicAlgCl_18 _)
  · have hw := hvImpl a ρ ha
    have vle := algebraMapIffNorm_5 hw.1 hw.2.1
    obtain ⟨s, hs, hValuationEqOne_3⟩ := normEqMax_4 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := normEqMax_8 hw ha.2.1 γ
    have ha' : ‖a‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_left _ _).trans hDimEqSizeDim) hγ
    have hLamBound_4 : ‖ρ‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_right _ _).trans hDimEqSizeDim) hγ
    have key : max ‖a - γ‖ ‖ρ‖ = ‖γ‖ := by
      have : ‖a - γ‖ = ‖γ‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact ne_of_lt ha'), norm_neg, max_eq_right ha'.le]
      rw [this, max_eq_left hLamBound_4.le]
    rw [hidImpl N]
    have hvalImpl : v a ρ (z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (s ^ N * γ⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, hValuationEqOne_3, hvu]
    rw [hvalImpl, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hu, key]
    calc ‖s‖ ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ ≤ r2 ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ := by
          gcongr
          rw [hs]
          exact hDimEqSizeDim
      _ = (r2 / ‖γ‖) ^ N / ‖γ‖ := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hValueNonneg_24]; exact hN.le

theorem padicAlgClAlgebraMap_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (_hc : c = 0 ∨ ‖c‖ < r1) :
    (∀ t : PadicAlgCl p, PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F t)) ∧ PadicAlgClMaxCondition z c v r1 r2 z ∧
    (0 < r1 → PadicAlgClMaxCondition z c v r1 r2 z⁻¹) ∧
    (∀ γ : PadicAlgCl p, ‖γ‖ < r1 ∨ r2 < ‖γ‖ → PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹) ∧
    (∀ x y : F, PadicAlgClMaxCondition z c v r1 r2 x → PadicAlgClMaxCondition z c v r1 r2 y → PadicAlgClMaxCondition z c v r1 r2 (x + y)) ∧
    ∀ x y : F, PadicAlgClMaxCondition z c v r1 r2 x → PadicAlgClMaxCondition z c v r1 r2 y → PadicAlgClMaxCondition z c v r1 r2 (x * y) := by
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  refine ⟨fun t => algebraMapInProof_95 t, padicAlgCl_18, fun hr => absurdNe hr,
    fun γ hγ => ?_, fun x y hx hy => aevalInProof_71 hz0Impl hx hy,
    fun x y hx hy => submoduleMatrixPadicAlgCl hvImpl h1 h2 hx hy⟩
  rcases hγ with hγ | hγ
  · exact algebraMapInProof_65 hE hvImpl h1 h2 γ hγ
  · exact algebraMapInProof_98 hE hvImpl h1 h12 h2 γ hγ

theorem withZeroNeZeroIffExistsLe_8 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : logLeNatAbs γ ≤ logLeNatAbs δ)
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

theorem algebraMapBound_45 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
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
  apply withZeroNeZeroIffExistsLe_8 ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, padicAlgClAlgebraMap_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem aevalEqTaylor {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a s w) (hs : s ≠ 0) (L : (PadicAlgCl p)[X]) :
    w (aeval z L) = ((taylor a L).comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (((taylor a L).comp (C s * X)).coeff n)) := by
  have hs' : algebraMap _ F s ≠ 0 := (octic_map_nonzero _).mpr hs
  have key : aeval ((z - algebraMap _ F a) / algebraMap _ F s) ((taylor a L).comp (C s * X)) =
      aeval z L := by
    rw [Polynomial.aeval_comp, taylor_apply, Polynomial.aeval_comp]
    congr 1
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring_nf
  rw [← key, hw.2.2.1]

theorem aevalBound_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a σ ρ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a σ w) (hw' : MvPolynomialCardCondition_27 z η a ρ w') (hσ : σ ≠ 0) (hρ : ρ ≠ 0)
    (h : ‖σ‖ ≤ ‖ρ‖) (L : (PadicAlgCl p)[X]) : w (aeval z L) ≤ w' (aeval z L) := by
  rw [aevalEqTaylor hw hσ, aevalEqTaylor hw' hρ]
  apply Finset.sup_le
  intro n hn
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff] at hn
  have hT : (taylor a L).coeff n ≠ 0 := left_ne_zero_of_mul hn
  have hn' : n ∈ ((taylor a L).comp (C ρ * X)).support := by
    rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
    exact mul_ne_zero hT (pow_ne_zero _ hρ)
  refine le_trans ?_ (Finset.le_sup hn')
  apply algebraMapBound_45 hw.1 hw.2.1 hw'.1 hw'.2.1
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)

theorem algebraMapIdentity_477 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a s w) (hs : s ≠ 0) (ha : a ≠ 0) (h : ‖s‖ ≤ ‖a‖) :
    w z = w (algebraMap _ F a) := by
  have e := aevalEqTaylor hw hs X
  rw [aeval_X] at e
  rw [e]
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    apply algebraMapBound_45 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    rcases n with _ | _ | n
    · simp
    · simpa using h
    · simp [coeff_X]
  · have h0 : 0 ∈ ((taylor a (X : (PadicAlgCl p)[X])).comp (C s * X)).support := by
      rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff, taylor_X]
      simpa using ha
    refine le_trans ?_ (Finset.le_sup h0)
    apply algebraMapBound_45 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    simp

theorem aevalBound_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (_hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (L : (PadicAlgCl p)[X]) (m : ℕ) {a σ ρ : PadicAlgCl p} (hσ : IntegralIdentityLogCondition c a σ) (hρ : IntegralIdentityLogCondition c a ρ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hm : m = 0 ∨ ‖ρ‖ ≤ ‖a‖) :
    v a σ (aeval z L / z ^ m) ≤ v a ρ (aeval z L / z ^ m) := by
  have algebraMapInProof_146 : σ ≠ 0 := hσ.2.1
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hRepr := hvImpl a σ hσ
  have hLe_83 := hvImpl a ρ hρ
  have hL := aevalBound_7 hRepr hLe_83 algebraMapInProof_146 kInProof hNormBound_2 L
  have hz : v a σ (z ^ m) = v a ρ (z ^ m) := by
    rcases hm with rfl | hm
    · simp
    have ha : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hm
      exact kInProof (norm_le_zero_iff.mp hm)
    rw [map_pow, map_pow, algebraMapIdentity_477 hRepr algebraMapInProof_146 ha (hNormBound_2.trans hm),
      algebraMapIdentity_477 hLe_83 kInProof ha hm]
    congr 1
    exact le_antisymm (algebraMapBound_45 hRepr.1 hRepr.2.1 hLe_83.1 hLe_83.2.1 le_rfl)
      (algebraMapBound_45 hLe_83.1 hLe_83.2.1 hRepr.1 hRepr.2.1 le_rfl)
  rw [map_div₀, map_div₀, hz, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hL _

theorem iffWithZeroNeZeroIffExists_2 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) : γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : ∀ x : Multiplicative (ℝ ×ₗ ℤ), logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    intro x
    simp [logLeNatAbs]
  have ho : ∀ x : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    intro x
    simp [primrecSucc]
  rw [ho, neg_eq_zero] at subgroupZMod_3 hPrimrecSuccEqZero_8
  rw [hl, hl, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem leAntisymmH0Eq {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (hl : logLeNatAbs γ = logLeNatAbs γ') : γ = γ' :=
  le_antisymm ((iffWithZeroNeZeroIffExists_2 h0 h0Impl subgroupZMod_3 hPrimrecSuccEqZero_8).2 hl.le)
    ((iffWithZeroNeZeroIffExists_2 h0Impl h0 hPrimrecSuccEqZero_8 subgroupZMod_3).2 hl.ge)

theorem normIffAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (t t' : PadicAlgCl p) :
    ‖t‖ ≤ ‖t'‖ ↔ w (algebraMap _ F t) ≤ w (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, norm_zero, map_zero, map_zero]
    exact iff_of_true (norm_nonneg _) zero_le
  have hw : w (algebraMap _ F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht)
  by_cases ht' : t' = 0
  · rw [ht', norm_zero, map_zero, map_zero]
    exact iff_of_false (not_le.mpr (norm_pos_iff.mpr ht)) (not_le.mpr (zero_lt_iff.mpr hw))
  rw [iffWithZeroNeZeroIffExists_2 hw ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht'))
    (subgroupZMod_3 _) (subgroupZMod_3 _), hlg, hlg]
  exact (Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')).symm

theorem algebraMapBound_35 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) (β : PadicAlgCl p) :
    w (algebraMap _ F ρ) ≤ w (z - algebraMap _ F β) ∧
      w (algebraMap _ F (a - β)) ≤ w (z - algebraMap _ F β) := by
  have e := hw.2.2.1 (C ρ * X + C (a - β))
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).mpr hρ
  have h : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) (C ρ * X + C (a - β)) =
      z - algebraMap _ F β := by
    have h2 : algebraMap (PadicAlgCl p) F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) =
        z - algebraMap _ F a := by
      field_simp
    rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, h2, map_sub]
    ring
  rw [h] at e
  rw [e]
  constructor
  · have hm : 1 ∈ (C ρ * X + C (a - β)).support := by
      rw [Polynomial.mem_support_iff]
      simp [hρ]
    have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
    simpa using this
  · by_cases hab : a - β = 0
    · rw [hab, map_zero, map_zero]
      exact zero_le
    · have hm : 0 ∈ (C ρ * X + C (a - β)).support := by
        rw [Polynomial.mem_support_iff]
        simp [hab]
      have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
      simpa using this

theorem aevalLeOne_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {w : Valuation F Γ} (hz : w z ≤ 1)
    (hc : ∀ t : PadicAlgCl p, w (algebraMap _ F t) ≤ 1) (M : (PadicAlgCl p)[X]) :
    w (aeval z M) ≤ 1 := by
  refine Polynomial.induction_on M ?_ ?_ ?_
  · intro a
    rw [aeval_C]
    exact hc a
  · intro P Q hP hQ
    rw [map_add]
    exact (w.map_add _ _).trans (max_le hP hQ)
  · intro n a h
    have e : aeval z (C a * X ^ (n + 1)) = aeval z (C a * X ^ n) * z := by
      simp [pow_succ, mul_assoc]
    rw [e, map_mul]
    calc _ ≤ (1 : Γ) * 1 := mul_le_mul' h hz
      _ = 1 := one_mul 1

theorem padicAlgClEqEval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : z ≠ 0) (β : PadicAlgCl p) (L : (PadicAlgCl p)[X])
    (m : ℕ) (hm : β ≠ 0 ∨ m = 0) :
    ∃ M : (PadicAlgCl p)[X], ∃ t : PadicAlgCl p, t = L.eval β / β ^ m ∧
      (z - algebraMap _ F β) * (aeval z M / z ^ m) = aeval z L / z ^ m - algebraMap _ F t := by
  have hb : β ^ m ≠ 0 := by
    rcases hm with h | h
    · exact pow_ne_zero _ h
    · rw [h, pow_zero]
      exact one_ne_zero
  have oneLeExpExp : (L - C (L.eval β / β ^ m) * X ^ m).IsRoot β := by
    simp [IsRoot, hb]
  refine ⟨(L - C (L.eval β / β ^ m) * X ^ m) /ₘ (X - C β), L.eval β / β ^ m, rfl, ?_⟩
  have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr oneLeExpExp)
  rw [map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_C, aeval_C, map_pow, aeval_X] at e
  rw [← mul_div_assoc, e, sub_div, mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]

theorem normEqMax_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (L : (PadicAlgCl p)[X]) (m : ℕ)
    {r2 : ℝ} (h2 : r2 < 1) {a ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hr2Impl : max ‖a‖ ‖ρ‖ ≤ r2) :
    ∃ s, IntegralIdentityLogCondition c 0 s ∧ ‖s‖ = max ‖a‖ ‖ρ‖ ∧
      v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
  rcases le_or_gt ‖a‖ ‖ρ‖ with h | h
  · have hA : IntegralIdentityLogCondition c 0 ρ := by
      refine ⟨Or.inr rfl, hρ.2.1, hρ.2.2.1, ?_⟩
      rw [norm_zero, max_eq_right (norm_nonneg _)]
      have := hρ.2.2.2
      rwa [max_eq_right h] at this
    refine ⟨ρ, hA, (max_eq_right h).symm, ?_⟩
    rw [wIdentity_52 hE hρ hA rfl (by rw [sub_zero]; exact h) (hvImpl a ρ hρ) (hvImpl 0 ρ hA)]
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact (not_lt.mpr (norm_nonneg ρ)) h
    have hmxImpl : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left h.le
    have hca : ‖c‖ < ‖a‖ := by
      have := hρ.2.2.2
      rwa [hmxImpl] at this
    have ha1Impl : ‖a‖ < 1 := lt_of_le_of_lt (by rw [← hmxImpl]; exact hr2Impl) h2
    have hAa : IntegralIdentityLogCondition c a a := ⟨hρ.1, ha0, ha1Impl, by rw [max_self]; exact hca⟩
    have hA0Impl : IntegralIdentityLogCondition c 0 a :=
      ⟨Or.inr rfl, ha0, ha1Impl, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hca⟩
    refine ⟨a, hA0Impl, hmxImpl.symm, ?_⟩
    rw [← wIdentity_52 hE hAa hA0Impl rfl (le_of_eq (by rw [sub_zero])) (hvImpl a a hAa) (hvImpl 0 a hA0Impl)]
    exact aevalBound_11 hE hvImpl L m hρ hAa h.le (Or.inr le_rfl)

theorem evalLeNorm_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {β : PadicAlgCl p} (hβ : subalgebraInProof c β) (x : F) (hOneStrictBound_6 : u β x < 1) (L : (PadicAlgCl p)[X]) (m : ℕ)
    (hm : β ≠ 0 ∨ m = 0) (δ : PadicAlgCl p) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ σ, IntegralIdentityLogCondition c β σ → ‖σ‖ < μ →
      v β σ (x - aeval z L / z ^ m) ≤ v β σ (algebraMap _ F δ)) :
    ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := by
  have hz : z ≠ 0 := by
    intro h
    exact hE.free (by
      rw [h, ← map_zero (algebraMap (PadicAlgCl p) F)]
      exact isAlgebraic_algebraMap 0)
  obtain ⟨M, t0, ht0Impl, hM⟩ := padicAlgClEqEval hz β L m hm
  rw [← ht0Impl]
  by_cases h0 : t0 = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  have hP := (hu β hβ).1
  have submoduleInProof_54 : ∀ t : PadicAlgCl p, t ≠ 0 → u β (algebraMap _ F t) = 1 := fun t ht =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr ht)) (hP.1 _)
      (hP.2 t)
  have uc1 : ∀ t : PadicAlgCl p, u β (algebraMap _ F t) ≤ 1 := by
    intro t
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact zero_le
    · exact (submoduleInProof_54 t ht).le
  have hzb : u β (z - algebraMap _ F β) < 1 := by
    have hNeInProof : u β (z - algebraMap _ F β) ≠ 0 := by
      intro h1
      have := (hu β hβ).2.1
      rw [h1] at this
      simp [primrecSucc] at this
    exact oneStrictBound_94 hNeInProof (hP.1 _) (by rw [(hu β hβ).2.1]; exact one_pos)
  have hz1Impl : u β z ≤ 1 := by
    have e : z = (z - algebraMap _ F β) + algebraMap _ F β := by ring
    rw [e]
    exact ((u β).map_add _ _).trans (max_le hzb.le (uc1 β))
  have hzmImpl : u β (z ^ m) = 1 := by
    rcases hm with hb | hm0
    · have hlt : u β (z - algebraMap _ F β) < u β (algebraMap _ F β) := by
        rw [submoduleInProof_54 β hb]
        exact hzb
      have := (u β).map_add_eq_of_lt_left hlt
      rw [add_sub_cancel] at this
      rw [map_pow, this, submoduleInProof_54 β hb, one_pow]
    · rw [hm0, pow_zero, map_one]
  have hq : u β (aeval z M / z ^ m) ≤ 1 := by
    rw [Valuation.map_div, hzmImpl, div_one]
    exact aevalLeOne_11 hz1Impl uc1 M
  obtain ⟨g, hg⟩ : ∃ g, g = x - aeval z L / z ^ m := ⟨_, rfl⟩
  have hgt : u β (g + algebraMap _ F t0) < 1 := by
    have e : g + algebraMap _ F t0 = x - (z - algebraMap _ F β) * (aeval z M / z ^ m) := by
      rw [hM, hg]
      ring
    rw [e]
    refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt hOneStrictBound_6 ?_)
    rw [map_mul]
    calc _ ≤ u β (z - algebraMap _ F β) * 1 := mul_le_mul' le_rfl hq
      _ < 1 := by rw [mul_one]; exact hzb
  have hugImpl : u β g = 1 := by
    have h1 : u β (g + algebraMap _ F t0) < u β (algebraMap _ F t0) := by
      rw [submoduleInProof_54 t0 h0]
      exact hgt
    have := (u β).map_sub_eq_of_lt_right h1
    rw [add_sub_cancel_right, submoduleInProof_54 t0 h0] at this
    exact this
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at hugImpl
    exact zero_ne_one hugImpl
  obtain ⟨κ, hκ, r, hr, hvb, hubImpl⟩ := normLtAlgebraMap_4 hE hvImpl hu hβ g hg0
  have subgroupZMod_3 : primrecSucc (u β g) = 0 := by
    rw [hugImpl]
    exact primrecSuccEqZero_10
  rw [subgroupZMod_3, zpow_zero, mul_one] at hvb hubImpl
  have hκ' : algebraMap (PadicAlgCl p) F κ ≠ 0 := (octic_map_nonzero _).mpr hκ
  have hOneLeMul_8 : t0 / κ + 1 = 0 := by
    by_contra hNeInProof
    have e : algebraMap _ F (t0 / κ + 1) = (g + algebraMap _ F t0) / algebraMap _ F κ -
        (g / algebraMap _ F κ - 1) := by
      rw [map_add, map_div₀, map_one]
      field_simp
      ring
    have hlt : u β (algebraMap _ F (t0 / κ + 1)) < 1 := by
      rw [e]
      refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt ?_ hubImpl)
      rw [Valuation.map_div, submoduleInProof_54 κ hκ, div_one]
      exact hgt
    rw [submoduleInProof_54 _ hNeInProof] at hlt
    exact lt_irrefl _ hlt
  have mulIdentity_19 : ‖t0‖ = ‖κ‖ := by
    have e : t0 = -κ := by
      field_simp at hOneLeMul_8
      linear_combination hOneLeMul_8
    rw [e, norm_neg]
  obtain ⟨σ, algebraMapInProof_146, hσ⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr (lt_min hμ one_pos))
  have hHahnSeriesDistinct : σ ≠ 0 := norm_pos_iff.mp algebraMapInProof_146
  have hA : IntegralIdentityLogCondition c β σ := by
    refine ⟨Or.inl hβ, hHahnSeriesDistinct, lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    rcases hβ.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_max_of_lt_right algebraMapInProof_146
    · exact lt_max_of_lt_left hc
  have h1 := hvb σ hA (lt_of_lt_of_le hσ (min_le_left _ _))
  have h2 := hL σ hA (lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_left _ _)))
  rw [← hg] at h2
  have hw := hvImpl β σ hA
  have e1 : v β σ (g / algebraMap _ F κ) = 1 := by
    have := (v β σ).map_add_eq_of_lt_right (x := g / algebraMap _ F κ - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hκ')] at e1
  rw [mulIdentity_19]
  exact (normIffAlgebraMap hw.1 hw.2.1 κ δ).2 (by rw [← e1]; exact h2)

theorem algebraMapInProof_119 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (_h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : PadicAlgClMaxCondition z c v r1 r2 x)
    {β : PadicAlgCl p} (hβ : subalgebraInProof c β) (hAddBound_15 : r1 ≤ ‖β‖) (hBBound_7 : ‖β‖ ≤ r2) (hOneStrictBound_6 : u β x < 1) :
    PadicAlgClMaxCondition z c v r1 r2 (x / (z - algebraMap _ F β)) := by
  intro ε hε
  have hzt : ∀ t : PadicAlgCl p, z - algebraMap _ F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz : z ≠ 0 := by
    have := hzt 0
    rwa [map_zero, sub_zero] at this
  rcases le_or_gt r2 0 with hr2Impl | hr2Impl
  · refine ⟨0, 0, fun _ => rfl, fun a ρ hA _ hmax => ?_⟩
    exfalso
    have := norm_pos_iff.mpr hA.2.1
    linarith [le_max_right ‖a‖ ‖ρ‖]
  have hMulBound_34 : ∀ m : ℕ, (r1 = 0 → m = 0) → β ≠ 0 ∨ m = 0 := by
    intro m hm
    by_cases hb : β = 0
    · right
      apply hm
      rw [hb, norm_zero] at hAddBound_15
      linarith
    · exact Or.inl hb
  obtain ⟨μ, hμ, finsuppWeight_36⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ σ : PadicAlgCl p, ‖σ‖ < μ →
      r1 ≤ max ‖β‖ ‖σ‖ ∧ max ‖β‖ ‖σ‖ ≤ r2 := by
    by_cases hb : β = 0
    · refine ⟨r2, hr2Impl, fun σ hσ => ?_⟩
      rw [hb, norm_zero] at hAddBound_15 ⊢
      rw [max_eq_right (norm_nonneg _)]
      exact ⟨by linarith [norm_nonneg σ], hσ.le⟩
    · refine ⟨‖β‖, norm_pos_iff.mpr hb, fun σ hσ => ?_⟩
      rw [max_eq_left hσ.le]
      exact ⟨hAddBound_15, hBBound_7⟩
  have hres : ∀ (L : (PadicAlgCl p)[X]) (m : ℕ) (δ : PadicAlgCl p), (r1 = 0 → m = 0) →
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
        v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F δ)) →
      ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := fun L m δ hm hL =>
    evalLeNorm_2 hE hvImpl hu hβ x hOneStrictBound_6 L m (hMulBound_34 m hm) δ hμ
      (fun σ hA hσ => hL β σ hA (finsuppWeight_36 σ hσ).1 (finsuppWeight_36 σ hσ).2)
  obtain ⟨β', hValueNeZero_48, hMaxLtIdentity_2, encardEuclideanGeometry⟩ : ∃ β' : PadicAlgCl p, β' ≠ 0 ∧ ‖β'‖ < 1 ∧
      ∀ (L : (PadicAlgCl p)[X]) (m : ℕ), (r1 = 0 → m = 0) → ∀ a ρ, IntegralIdentityLogCondition c a ρ →
        r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → ∃ s, IntegralIdentityLogCondition c 0 s ∧ r1 ≤ ‖s‖ ∧ ‖s‖ ≤ r2 ∧
          v 0 s (algebraMap _ F β') ≤ v 0 s (z - algebraMap _ F β) ∧
          v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
    by_cases hb : β = 0
    · have hCoeffIdentity_12 : r1 = 0 := by
        rw [hb, norm_zero] at hAddBound_15
        linarith
      obtain ⟨s0, hs0, hPadicAlgCl_43⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr2Impl
      have hS0NeNormPosIff : s0 ≠ 0 := norm_pos_iff.mp hs0
      have hA0Impl : IntegralIdentityLogCondition c 0 s0 := by
        refine ⟨Or.inr rfl, hS0NeNormPosIff, by linarith, ?_⟩
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        rcases hc with hc | hc
        · rw [hc, norm_zero]
          exact hs0
        · exfalso
          rw [hCoeffIdentity_12] at hc
          exact (not_lt.mpr (norm_nonneg c)) hc
      refine ⟨s0, hS0NeNormPosIff, by linarith, fun L m hm a ρ hA h1Impl h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := normEqMax_5 hE hvImpl L m h2 hA h2'
      rcases le_or_gt ‖s0‖ ‖s‖ with hss | hss
      · refine ⟨s, hs, by rw [hsn]; exact h1Impl, by rw [hsn]; exact h2', ?_, hle⟩
        have hw := hvImpl 0 s hs
        exact ((normIffAlgebraMap hw.1 hw.2.1 s0 s).1 hss).trans
          (algebraMapBound_35 hw hs.2.1 β).1
      · refine ⟨s0, hA0Impl, by rw [hCoeffIdentity_12]; exact norm_nonneg _, hPadicAlgCl_43.le,
          (algebraMapBound_35 (hvImpl 0 s0 hA0Impl) hS0NeNormPosIff β).1, ?_⟩
        exact hle.trans (aevalBound_11 hE hvImpl L m hs hA0Impl hss.le (Or.inl (hm hCoeffIdentity_12)))
    · refine ⟨β, hb, hβ.1, fun L m hm a ρ hA h1Impl h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := normEqMax_5 hE hvImpl L m h2 hA h2'
      refine ⟨s, hs, by rw [hsn]; exact h1Impl, by rw [hsn]; exact h2', ?_, hle⟩
      have := (algebraMapBound_35 (hvImpl 0 s hs) hs.2.1 β).2
      rwa [zero_sub, map_neg, Valuation.map_neg] at this
  have hValueNonneg : ε * β' ≠ 0 := mul_ne_zero hε hValueNeZero_48
  obtain ⟨L, m, hm, hL⟩ := hx (ε * β') hValueNonneg
  obtain ⟨M, t0, ht0Impl, hM⟩ := padicAlgClEqEval hz β L m (hMulBound_34 m hm)
  refine ⟨M, m, hm, fun a ρ hA h1Impl h2' => ?_⟩
  have hw := hvImpl a ρ hA
  have kInProof := hA.2.1
  have hValueNonneg_5 : ε * β' * ρ ≠ 0 := mul_ne_zero hValueNonneg kInProof
  obtain ⟨L', m', hm', hL'⟩ := hx (ε * β' * ρ) hValueNonneg_5
  obtain ⟨M', hZeroLtOneDistinct, hSubtypeDistinct_3, hM'⟩ := padicAlgClEqEval hz β L' m' (hMulBound_34 m' hm')
  have ht : ‖t0‖ ≤ ‖ε * β'‖ := by
    rw [ht0Impl]
    exact hres L m _ hm hL
  have ht' : ‖hZeroLtOneDistinct‖ ≤ ‖ε * β' * ρ‖ := by
    rw [hSubtypeDistinct_3]
    exact hres L' m' _ hm' hL'
  have hMinLeRightIdentity_4 : ‖ε * β' * ρ‖ ≤ ‖ε * β'‖ := by
    rw [norm_mul (ε * β') ρ]
    exact mul_le_of_le_one_right (norm_nonneg _) hA.2.2.1.le
  have hNormEqBy_50 : ‖ε * β' * ρ‖ ≤ ‖ε * ρ‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖ε‖ * ‖β'‖ * ‖ρ‖ = (‖ε‖ * ‖ρ‖) * ‖β'‖ := by ring
      _ ≤ (‖ε‖ * ‖ρ‖) * 1 := mul_le_mul_of_nonneg_left hMaxLtIdentity_2.le (by positivity)
      _ = ‖ε‖ * ‖ρ‖ := mul_one _
  have hNeInProof := (Valuation.ne_zero_iff (v a ρ)).mpr (hzt β)
  have subringLeCard : v a ρ (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') ≤
      v a ρ (algebraMap _ F ε) := by
    have e : x / (z - algebraMap _ F β) - aeval z M' / z ^ m' =
        (x - aeval z L' / z ^ m' + algebraMap _ F hZeroLtOneDistinct) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, div_mul_cancel₀ _ (hzt β), mul_comm _ (z - _), hM']
      ring
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hNeInProof)]
    have hnum : v a ρ (x - aeval z L' / z ^ m' + algebraMap _ F hZeroLtOneDistinct) ≤
        v a ρ (algebraMap _ F (ε * β' * ρ)) :=
      ((v a ρ).map_add _ _).trans (max_le (hL' a ρ hA h1Impl h2')
        ((normIffAlgebraMap hw.1 hw.2.1 _ _).1 ht'))
    refine hnum.trans ?_
    calc v a ρ (algebraMap _ F (ε * β' * ρ)) ≤ v a ρ (algebraMap _ F (ε * ρ)) :=
          (normIffAlgebraMap hw.1 hw.2.1 _ _).1 hNormEqBy_50
      _ = v a ρ (algebraMap _ F ε) * v a ρ (algebraMap _ F ρ) := by rw [map_mul, map_mul]
      _ ≤ v a ρ (algebraMap _ F ε) * v a ρ (z - algebraMap _ F β) :=
          mul_le_mul' le_rfl (algebraMapBound_35 hw kInProof β).1
  have lieSubalgebraLeCard : v a ρ (aeval z M' / z ^ m' - aeval z M / z ^ m) ≤ v a ρ (algebraMap _ F ε) := by
    have eq : aeval z M' / z ^ m' - aeval z M / z ^ m =
        aeval z (M' * X ^ m - M * X ^ m') / z ^ (m' + m) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, pow_add]
      field_simp
    have hmm : r1 = 0 → m' + m = 0 := fun h => by rw [hm' h, hm h]
    obtain ⟨s, hs, hs1, hs2Impl, hSDistinct, hle⟩ := encardEuclideanGeometry _ _ hmm a ρ hA h1Impl h2'
    rw [← eq] at hle
    refine hle.trans ?_
    have hws := hvImpl 0 s hs
    have hPowStrictBound_2 : v 0 s (algebraMap _ F ε) = v a ρ (algebraMap _ F ε) :=
      leAntisymmH0Eq ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hε))
        ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hε)) (hws.1 _) (hw.1 _)
        (by rw [hws.2.1, hw.2.1])
    rw [← hPowStrictBound_2]
    have hmax : max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := by
      rw [norm_zero, max_eq_right (norm_nonneg _)]
    have hA1 := hL 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact hs2Impl)
    have hA2 := hL' 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact hs2Impl)
    have e : aeval z M' / z ^ m' - aeval z M / z ^ m = ((aeval z L' / z ^ m' - x) +
        (x - aeval z L / z ^ m) + algebraMap _ F (t0 - hZeroLtOneDistinct)) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, mul_comm (aeval z M' / z ^ m'),
        mul_comm (aeval z M / z ^ m), hM', hM, map_sub]
      ring
    have hns := (Valuation.ne_zero_iff (v 0 s)).mpr (hzt β)
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hns)]
    have hc0 := normIffAlgebraMap hws.1 hws.2.1
    have hnum : v 0 s ((aeval z L' / z ^ m' - x) + (x - aeval z L / z ^ m) +
        algebraMap _ F (t0 - hZeroLtOneDistinct)) ≤ v 0 s (algebraMap _ F (ε * β')) := by
      refine ((v 0 s).map_add _ _).trans (max_le (((v 0 s).map_add _ _).trans (max_le ?_ hA1)) ?_)
      · rw [Valuation.map_sub_swap]
        exact hA2.trans ((hc0 _ _).1 hMinLeRightIdentity_4)
      · rw [map_sub]
        exact (v 0 s).map_sub_le ((hc0 _ _).1 ht) ((hc0 _ _).1 (ht'.trans hMinLeRightIdentity_4))
    refine hnum.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' le_rfl hSDistinct
  have e : x / (z - algebraMap _ F β) - aeval z M / z ^ m =
      (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') +
        (aeval z M' / z ^ m' - aeval z M / z ^ m) := by ring
  rw [e]
  exact ((v a ρ).map_add _ _).trans (max_le subringLeCard lieSubalgebraLeCard)

theorem algebraMapLeOne_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · refine le_of_eq (oneIdentity_341 ?_ (hu.1 _) (hu.2 t))
    exact (Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)

theorem algebraMapLtOne_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η b u) : u (z - algebraMap _ F b) < 1 := by
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h1 := hu.2.1
    rw [h] at h1
    simp [primrecSucc] at h1
  exact oneStrictBound_94 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)

theorem algebraMapLeOne_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η b u) (γ : PadicAlgCl p) : u (z - algebraMap _ F γ) ≤ 1 := by
  have he : z - algebraMap _ F γ = (z - algebraMap _ F b) + algebraMap _ F (b - γ) := by
    rw [map_sub]; ring
  rw [he]
  exact Valuation.map_add_le u (algebraMapLtOne_34 hu).le (algebraMapLeOne_22 hu.1 _)
end normLtAlgebraMap_3
end ackBoundThin
end Arithmetic.PadicValuationGraphs
end
end
