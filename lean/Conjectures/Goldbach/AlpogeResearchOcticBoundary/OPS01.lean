import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.CoeffCondition -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

theorem xNeNorm_2 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, ht0Impl, ht1Impl⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0Impl hM'
  have hn0Impl : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hn0Impl
  have hynImpl : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (hynImpl ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem xNeNorm_4 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, hAevalEqZero, hx1⟩ := xNeNorm_2 p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := xNeNorm_2 p ‖x‖ hx1
  exact ⟨x, y, hx, hy, hAevalEqZero, hxy, hy1⟩

theorem inrNormZero {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : IntegralIdentityLogCondition c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem normPosIffInr {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : IntegralIdentityLogCondition c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem multiplicativeIdentity_47 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem primrecSuccIff_77 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ ≤ primrecSucc γ) := by
  rw [multiplicativeIdentity_47 γ hγ, multiplicativeIdentity_47 δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← multiplicativeIdentity_47 γ hγ, ← multiplicativeIdentity_47 δ hδ]

theorem algebraMapIdentity_605 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (ρ : PadicAlgCl p) (h : IntegralIdentityLogCondition c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.algebraicIndependentIdentity 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have hNeInProof : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq hNeInProof).mp h1

theorem algebraMapDistinct_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (hs : H.EtaleCoordinatesCondition_4) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, IntegralIdentityLogCondition c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have polynomialAeval_26 : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, algebraMapIdentity_605 H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have hq0Impl : H.v 0 ρ q ≠ 0 := by
    rw [polynomialAeval_26, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq hq0Impl] at h2
  rw [h2, polynomialAeval_26]

theorem primrecSuccIdentity_57 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    primrecSucc (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, hgerm⟩ := hw
  have hlg : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → logLeNatAbs (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, hUniv_5, hMulNeZeroIffIdentity⟩ := xNeNorm_2 p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (inrNormZero hx0 hUniv_5 hMulNeZeroIffIdentity)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := hgerm g hg0
  obtain ⟨x, y, hx, hy, hAevalEqZero, hxy, hy1⟩ := xNeNorm_4 p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      logLeNatAbs (w g) + (primrecSucc (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := normPosIffInr hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := inrNormZero hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx hAevalEqZero (hxy.trans hy1)
  have e2 := key y hy (hAevalEqZero.trans hxy) hy1
  have differentiableOnEqExp : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((primrecSucc (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) differentiableOnEqExp.ne

theorem hgermThinLe {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, hgerm⟩ := hw
  obtain ⟨x0, hx0, hUniv_5, hMulNeZeroIffIdentity⟩ := xNeNorm_2 p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (inrNormZero hx0 hUniv_5 hMulNeZeroIffIdentity)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨coeffIffRange, hPowIdentity_985, hrgImpl⟩ := hgerm g hg
  obtain ⟨comapInProof_2, hComapPowIdentity, hrh⟩ := hgerm h hh
  have hM1 : max (max coeffIffRange comapInProof_2) ‖c‖ < 1 := max_lt (max_lt hPowIdentity_985 hComapPowIdentity) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max coeffIffRange comapInProof_2) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      logLeNatAbs (w g) + (primrecSucc (w g) : ℝ) * Real.log ‖x‖ ≤ logLeNatAbs (w h) + (primrecSucc (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : coeffIffRange < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : comapInProof_2 < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, aevalInProof_83⟩ : ∃ ρ, IntegralIdentityLogCondition c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, normPosIffInr (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, inrNormZero hx hcx h2, by simp⟩
    have eg := hrgImpl ρ hρ (by rw [aevalInProof_83]; exact hgx)
    have submoduleGt_4 := hrh ρ hρ (by rw [aevalInProof_83]; exact hhx)
    rw [aevalInProof_83] at eg submoduleGt_4
    rw [← eg, ← submoduleGt_4]
    have hValuationIdentity_4 : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have hDegIdentity_2 : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (primrecSuccIff_77 _ _ hValuationIdentity_4 hDegIdentity_2).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have hMem_25 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [primrecSuccIff_77 _ _ hMem_25 derivationInProof_133]
  rcases lt_trichotomy (logLeNatAbs (w g)) (logLeNatAbs (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, hAevalEqZero, hx1⟩ := xNeNorm_2 p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx hAevalEqZero hx1
    have h6Impl : (0 : ℝ) < (primrecSucc (w h) : ℝ) - primrecSucc (w g) := by
      have : primrecSucc (w g) < primrecSucc (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg h6Impl hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := logLeNatAbs (w g) - logLeNatAbs (w h) with hd
    set e := |(primrecSucc (w h) : ℝ) - primrecSucc (w g)| with he
    have hd0Impl : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have hq0Impl : 0 < d / (e + 1) := div_pos hd0Impl (by linarith)
    have hexpImpl : Real.exp (-(d / (e + 1))) < 1 :=
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, hAevalEqZero, hx1⟩ := xNeNorm_2 p _ (max_lt hM1 hexpImpl)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) hAevalEqZero)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) hAevalEqZero) hx1
    have h6Impl : d ≤ ((primrecSucc (w h) : ℝ) - primrecSucc (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((primrecSucc (w h) : ℝ) - primrecSucc (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have h8Impl : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h9Impl : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem dropIdentity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.SubmoduleMatrixCondition_3 (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := primrecSuccIdentity_57 (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [algebraMapIdentity_605 _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, hByIdentity_215⟩ := algebraMapDistinct_15 (A.H i) (A.dirInProof i)
  have hDz := primrecSuccIdentity_57 (A.H i) b w hw (D (A.z i)) κ hκ _ hByIdentity_215
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => hgermThinLe (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold GenIndexLocRedData.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem xEqMultiplicative_2 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (logLeNatAbs x, -primrecSucc x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold logLeNatAbs primrecSucc
  rw [dite_eq_right hx, dite_eq_right hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem multiplicativeEqR_11 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem primrecSuccIdentity_47 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem mulEqPrimrecSucc_18 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [xEqMultiplicative_2 x hx, xEqMultiplicative_2 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR_11, primrecSuccIdentity_47]
  exact ⟨trivial, by ring⟩

theorem primrecSuccIff_23 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  rw [xEqMultiplicative_2 x hx, xEqMultiplicative_2 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [multiplicativeEqR_11, primrecSuccIdentity_47, neg_le_neg_iff]

theorem primrecSuccIdentity_175 : logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, multiplicativeEqR_11, primrecSuccIdentity_47]
  simp

theorem primrecSuccIdentity_24 : logLeNatAbs 0 = 0 ∧ primrecSucc 0 = 0 := by
  unfold logLeNatAbs primrecSucc
  simp

theorem primrecSuccIff_54 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) : x ≤ 1 ↔ 0 ≤ primrecSucc x := by
  rw [primrecSuccIff_23 hx one_ne_zero, primrecSuccIdentity_175.1, primrecSuccIdentity_175.2, h0]
  simp

theorem xEqOne_7 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) (h1 : primrecSucc x = 0) : x = 1 := by
  rw [xEqMultiplicative_2 x hx, h0, h1, neg_zero]
  rfl

theorem algebraMapEqOne_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine xEqOne_7 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem oneIdentity_390 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem prodDistinct_3 {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ logLeNatAbs (v s.prod) = (s.map fun x => logLeNatAbs (v x)).sum ∧
      primrecSucc (v s.prod) = (s.map fun x => primrecSucc (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [primrecSuccIdentity_175]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (mulEqPrimrecSucc_18 ha h0).1, (mulEqPrimrecSucc_18 ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem polynomialEqAlgebraMap_8 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem sumEqCount {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem algebraMapNePrimrecSucc_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a : PadicAlgCl p} (ha : subalgebraInProof c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      primrecSucc (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hplImpl, h1⟩ := H.place a ha
  have hNeInProof : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, primrecSuccIdentity_24.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNeInProof, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((primrecSuccIff_54 hNeInProof (hplImpl.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, primrecSuccIdentity_175.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      algebraMapEqOne_25 hplImpl (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, ite_eq_right hb]
    exact ⟨one_ne_zero, primrecSuccIdentity_175.2⟩

theorem polynomialNePrimrecSucc_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a : PadicAlgCl p} (ha : subalgebraInProof c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ primrecSucc (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have hplImpl := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    algebraMapEqOne_25 hplImpl (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := prodDistinct_3 (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (algebraMapNePrimrecSucc_4 H ha α).1)
  rw [polynomialEqAlgebraMap_8, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← sumEqCount]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (algebraMapNePrimrecSucc_4 H ha α).2

theorem algebraMapDistinct_20 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      logLeNatAbs (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem algebraMapStrictBound_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le (algebraMapDistinct_20 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [primrecSuccIff_23 (algebraMapDistinct_20 H a ρ ht).1 (algebraMapDistinct_20 H a ρ hs).1,
    (algebraMapDistinct_20 H a ρ ht).2, (algebraMapDistinct_20 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem algebraMapIdentity_403 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z 0) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.algebraicIndependentIdentity 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have hNeInProof := (algebraMapDistinct_20 H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq hNeInProof).1 h

theorem algebraMapIdentity_540 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z 0) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := algebraMapIdentity_403 H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact algebraMapStrictBound_10 H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact algebraMapStrictBound_10 H 0 ρ h)]

theorem algebraMapDistinct_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, IntegralIdentityLogCondition 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      logLeNatAbs (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [primrecSuccIdentity_175]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (algebraMapIdentity_540 H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := algebraMapDistinct_20 H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (mulEqPrimrecSucc_18 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (algebraMapIdentity_540 H hρ α).2 hlt
      have hc := algebraMapDistinct_20 H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (mulEqPrimrecSucc_18 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem polynomialDistinct_13 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : submoduleInProof_22 D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, IntegralIdentityLogCondition 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      logLeNatAbs (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := algebraMapDistinct_18 H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := algebraMapDistinct_20 H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [polynomialEqAlgebraMap_8, map_mul, (mulEqPrimrecSucc_18 hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem normNeZero_3 (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hSubmoduleIdentity_25 : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have kInProof : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at hSubmoduleIdentity_25; linarith
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.2 kInProof
  have algebraMapInProof_148 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have hRStrictBound : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have hNormEqNormMul_2 : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have hSpaceMvPolynomial : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at hNormEqNormMul_2; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) hRStrictBound, ?_, hσ1, kInProof⟩
  nlinarith

theorem primrecSuccNonneg_58 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, subalgebraInProof c a → H.u a g ≤ 1) : 0 ≤ primrecSucc (w g) := by
  subst hc
  by_cases g0Impl : g = 0
  · rw [g0Impl, map_zero, primrecSuccIdentity_24.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g g0Impl
  obtain ⟨r, hr1, hr⟩ := hw.2 g g0Impl
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → IntegralIdentityLogCondition 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have hvImpl : ∀ ρ, IntegralIdentityLogCondition 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := oneIdentity_390 _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have hAevalGtElim : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, hAevalGtElim, e1⟩
  obtain ⟨ackBound_4, hValueNonneg_29, -, hAckBoundOnePos, hAbsurdDistinct, hAckBoundEqMvPolynomial⟩ := normNeZero_3 p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := hvImpl ackBound_4 (hadm ackBound_4 hAckBoundEqMvPolynomial (hAckBoundOnePos.trans hAbsurdDistinct))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, subalgebraInProof 0 a →
      primrecSucc (H.u a (Polynomial.aeval z Q)) ≤ primrecSucc (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have hplImpl := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := algebraMapEqOne_25 hplImpl h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
    have hAevalGtElim := (polynomialNePrimrecSucc_2 H.tosubmoduleInProof_22 ha Q hQ).1
    have hs := (mulEqPrimrecSucc_18 hg0 hAevalGtElim).2
    rw [e1] at hs
    have evalEvalInProof_15 := (primrecSuccIff_54 hg0 (hplImpl.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : subalgebraInProof 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(polynomialNePrimrecSucc_2 H.tosubmoduleInProof_22 ha' Q hQ).2, (polynomialNePrimrecSucc_2 H.tosubmoduleInProof_22 ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨LieRangeCondition, hRP, AP, hP'⟩ := polynomialDistinct_13 H.tosubmoduleInProof_22 P hP
  obtain ⟨SubmoduleMatrixCondition_4, extInProof_16, subringInProof_12, hQ'⟩ := polynomialDistinct_13 H.tosubmoduleInProof_22 Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max LieRangeCondition SubmoduleMatrixCondition_4) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → logLeNatAbs (w g) + primrecSucc (w g) * Real.log ‖t‖ = AP - subringInProof_12 +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht ht1Impl t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have hNormIdentity_21 : LieRangeCondition < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hNormIdentity_37 : SubmoduleMatrixCondition_4 < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have addBoundCls := hadm t t0 ht1Impl
    obtain ⟨-, -, e⟩ := hvImpl t addBoundCls
    obtain ⟨hp0, hp1⟩ := hP' t addBoundCls hNormIdentity_21
    obtain ⟨hq0Impl, hq1Impl⟩ := hQ' t addBoundCls hNormIdentity_37
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (mulEqPrimrecSucc_18 hg0 hq0Impl).1
    rw [e, hp1, hq1Impl] at hm
    have hgerm := hr t addBoundCls (by rw [ite_eq_left rfl]; exact hr')
    rw [ite_eq_left rfl] at hgerm
    linarith
  obtain ⟨ρ, σ, hR, hSqrtEqBy_4, hσ1, kInProof⟩ :=
    normNeZero_3 p (max r (max LieRangeCondition SubmoduleMatrixCondition_4)) (max_lt hr1 (max_lt hRP extInProof_16))
  have algebraMapInProof_146 : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt hSqrtEqBy_4)
  have hPowIdentityIdentity_3 := key ρ hR (hSqrtEqBy_4.trans hσ1) kInProof
  have hKeyIdentity_3 := key σ (hR.trans hSqrtEqBy_4) hσ1 algebraMapInProof_146
  have differentiableOnEqExp : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 kInProof) hSqrtEqBy_4
  have hprodImpl : ((primrecSucc (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination hKeyIdentity_3 - hPowIdentityIdentity_3
  rcases mul_eq_zero.1 hprodImpl with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (primrecSucc (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem baseInProof_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, subalgebraInProof (A.c i) a → ∀ g ∈ base, primrecSucc ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.HyperbolicNumberFieldCondition base (i, 0) w :=
  ⟨{a | subalgebraInProof (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => primrecSuccNonneg_58 (A.H i) hc w hw g hg⟩

namespace polynomialGerm

open Polynomial

def CoeffCondition_25 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def CoeffCondition_31 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem multiplicativeIdentity_25 {γ : Γ} (h : γ ≠ 0) (ho : primrecSucc γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [primrecSucc, dite_eq_right h, WithZero.unzero_coe] at ho
    omega
  simp only [logLeNatAbs, dite_eq_right h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem iffWithZeroCoeLeCoe_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ ≤ δ ↔ logLeNatAbs γ ≤ logLeNatAbs δ := by
  have e1 := multiplicativeIdentity_25 hγ h1
  have e2 := multiplicativeIdentity_25 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem iffValuationNeZeroIff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DualNumberInProof p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.finsuppStrictBound x ≤ S.finsuppStrictBound y ↔ logLeNatAbs (S.w d x) ≤ logLeNatAbs (S.w d y) := by
  rw [iffWithZeroCoeLeCoe_4 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y), ← S.size d x, ← S.size d y]

theorem derivativeEqPadicAlgCl {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem derivativeIdentity_48 {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem derivativeEqPadicAlgCl_2 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem derivativeEqZero_9 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [derivativeEqPadicAlgCl, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem powIdentity_951 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeffIdentity_233 {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem derivativeEqZero_8 {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := derivativeIdentity_48 (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [derivativeEqPadicAlgCl_2, derivativeEqZero_9, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [derivativeEqPadicAlgCl, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have hNeInProof : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left hNeInProof

theorem coeffEqZero_86 {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := derivativeEqZero_8 B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem derivativeEqPow_7 {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have intermediateFieldAdjoin_53 : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [intermediateFieldAdjoin_53]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem sumLeM_8 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sumLtM_2 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coeffLeMul_8 {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine sumLeM_8 _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem coeffLePow_13 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeffLeMul_8 _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem coeffLeNorm_2 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem coeffBound_31 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem coeffPos {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : CoeffCondition_25 P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem coeffIdentity_281 {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : CoeffCondition_25 P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := coeffPos P r hr k hP
  have hubImpl := coeffLeMul_8 P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using hubImpl (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmainImpl : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have hrestImpl : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, hmainImpl]
        positivity
      refine sumLtM_2 _ _ _ hpos fun x hx => ?_
      obtain ⟨hxneImpl, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply hxneImpl
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, hmainImpl, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrestImpl.ne', max_eq_left hrestImpl.le, hmainImpl]
  exact ⟨fun n => heq ▸ hubImpl n, heq⟩

theorem coeffBound_32 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : CoeffCondition_25 P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (coeffPos P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, hn0Impl, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have hN0NeNeOfMemErase : n0 ≠ k := Finset.ne_of_mem_erase hn0Impl
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 hN0NeNeOfMemErase), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem coeffBound_28 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [derivativeEqPadicAlgCl, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem padicAlgClLeDerivative {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : CoeffCondition_25 P r k) (hQ : CoeffCondition_25 Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with algebraMapInProof_146 | algebraMapInProof_146
  · refine ⟨0, ?_⟩
    rw [algebraMapInProof_146, norm_zero, zero_mul, zero_mul]
    positivity
  have hSpaceMvPolynomial : 0 < ‖σ‖ := norm_pos_iff.2 algebraMapInProof_146
  obtain ⟨hPMembership, hYbar⟩ := coeffPos P r hr k hP
  obtain ⟨hAlgebraicNumbersEqBy_3, hKrullDimLE⟩ := coeffPos Q r hr k' hQ
  obtain ⟨naturalInProof_38, hδ1, hMinLeLeftIdentity_3, hdP⟩ := coeffBound_32 P r hr k hP
  obtain ⟨derivationInProof_10, hδ2, hDerivationCoeffBound, hMvPolynomialIdentity_8⟩ := coeffBound_32 Q r hr k' hQ
  have hMaxEqMaxLt_5 : max naturalInProof_38 derivationInProof_10 < 1 := max_lt hMinLeLeftIdentity_3 hDerivationCoeffBound
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hSpaceMvPolynomial hMaxEqMaxLt_5
  have hValueNonneg : 0 ≤ max naturalInProof_38 derivationInProof_10 := le_max_of_le_left hδ1
  obtain ⟨hBNotMemRoots, htP⟩ := coeffBound_28 P r hr k _ hValueNonneg fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hPMembership.le)
  obtain ⟨hBMemRoots, hQMembership⟩ := coeffBound_28 Q r hr k' _ hValueNonneg fun n hn =>
    (hMvPolynomialIdentity_8 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hAlgebraicNumbersEqBy_3.le)
  obtain ⟨δ, hMulEqLeMulOfOneLeRight⟩ : ∃ x : ℝ, x = max naturalInProof_38 derivationInProof_10 := ⟨_, rfl⟩
  rw [← hMulEqLeMulOfOneLeRight] at hM hValueNonneg hMaxEqMaxLt_5 hBNotMemRoots htP hBMemRoots hQMembership
  obtain ⟨hValuationLeOneIffIdentity_6, hCoeffInProof_29⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← hCoeffInProof_29] at hPMembership hYbar hBNotMemRoots htP ⊢
  obtain ⟨πQ, hCoeffInProof_30⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← hCoeffInProof_30] at hAlgebraicNumbersEqBy_3 hKrullDimLE hBMemRoots hQMembership ⊢
  obtain ⟨MvPolynomialDerivationCarrier, polynomialInProof_117⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨SubfieldCountableCondition_3, hQMembership_2⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← polynomialInProof_117] at hBNotMemRoots htP
  rw [← hQMembership_2] at hBMemRoots hQMembership
  obtain ⟨MvPolynomialBallCondition, castInProof_95⟩ : ∃ B, B = MvPolynomialDerivationCarrier - P := ⟨_, rfl⟩
  obtain ⟨basisDim, hIsCoprimeEqOfMulLeftRight⟩ : ∃ B, B = SubfieldCountableCondition_3 - Q := ⟨_, rfl⟩
  rw [← castInProof_95] at hBNotMemRoots htP
  rw [← hIsCoprimeEqOfMulLeftRight] at hBMemRoots hQMembership
  obtain ⟨evalIff_6, hEvalIffDerivative⟩ : ∃ t, t = X * derivative MvPolynomialBallCondition - C (k : PadicAlgCl p) * MvPolynomialBallCondition := ⟨_, rfl⟩
  obtain ⟨spanInsert_2, hSpanInsertDerivative⟩ : ∃ t, t = X * derivative basisDim - C (k' : PadicAlgCl p) * basisDim := ⟨_, rfl⟩
  rw [← hEvalIffDerivative] at htP
  rw [← hSpanInsertDerivative] at hQMembership
  obtain ⟨GP, errInProof_16⟩ : ∃ G, G = ∑ i ∈ Finset.range M, MvPolynomialBallCondition ^ i * MvPolynomialDerivationCarrier ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨SubsemiringDepSubringCondition, hGLeLam⟩ : ∃ G, G = ∑ i ∈ Finset.range M, basisDim ^ i * SubfieldCountableCondition_3 ^ (M - 1 - i) := ⟨_, rfl⟩
  have coreInProof : X * derivative MvPolynomialDerivationCarrier - C (k : PadicAlgCl p) * MvPolynomialDerivationCarrier = 0 := by
    have h := derivativeEqZero_9 (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [polynomialInProof_117]
    exact h
  have hLogIdentity_18 : X * derivative SubfieldCountableCondition_3 - C (k' : PadicAlgCl p) * SubfieldCountableCondition_3 = 0 := by
    have h := derivativeEqZero_9 (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [hQMembership_2]
    exact h
  have hEvalIffIdentity_11 := derivativeEqPow_7 P MvPolynomialDerivationCarrier MvPolynomialBallCondition evalIff_6 GP (k : PadicAlgCl p) M coreInProof castInProof_95 hEvalIffDerivative errInProof_16
  have hSpanInsertIdentity_2 := derivativeEqPow_7 Q SubfieldCountableCondition_3 basisDim spanInsert_2 SubsemiringDepSubringCondition (k' : PadicAlgCl p) M hLogIdentity_18 hIsCoprimeEqOfMulLeftRight hSpanInsertDerivative hGLeLam
  have hEvalIffIdentity_8 : (-evalIff_6 * GP).coeff (k * M) = 0 :=
    coeffEqZero_86 MvPolynomialBallCondition evalIff_6 GP (P.coeff k) k M hEvalIffDerivative (by rw [errInProof_16, polynomialInProof_117])
  have hSpanInsertIdentity : (-spanInsert_2 * SubsemiringDepSubringCondition).coeff (k' * M) = 0 :=
    coeffEqZero_86 basisDim spanInsert_2 SubsemiringDepSubringCondition (Q.coeff k') k' M hSpanInsertDerivative (by rw [hGLeLam, hQMembership_2])
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = (-evalIff_6 * GP) * SubfieldCountableCondition_3 ^ M - (-spanInsert_2 * SubsemiringDepSubringCondition) * MvPolynomialDerivationCarrier ^ M +
      C σ * (MvPolynomialDerivationCarrier ^ M * SubfieldCountableCondition_3 ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * SubfieldCountableCondition_3 ^ M * (evalIff_6 * MvPolynomialBallCondition ^ M)) + P * MvPolynomialDerivationCarrier ^ M * (spanInsert_2 * basisDim ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (MvPolynomialDerivationCarrier ^ M * SubfieldCountableCondition_3 ^ M) =
      P * (Q * Z) + E := by
    have bijOnInProof_6 : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [hZImpl, hE, bijOnInProof_6]
    linear_combination (Q * SubfieldCountableCondition_3 ^ M) * hEvalIffIdentity_11 - (P * MvPolynomialDerivationCarrier ^ M) * hSpanInsertIdentity_2
  have hPowEqCoeff_4 : MvPolynomialDerivationCarrier ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [polynomialInProof_117, powIdentity_951]
  have hPowEqCoeff_3 : SubfieldCountableCondition_3 ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [hQMembership_2, powIdentity_951]
  have hZs : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have e3Impl : C σ * (MvPolynomialDerivationCarrier ^ M * SubfieldCountableCondition_3 ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [hPowEqCoeff_4, hPowEqCoeff_3, pow_add, C_mul, C_mul]
      ring
    rw [hZImpl, coeff_add, coeff_sub, e3Impl, coeff_C_mul_X_pow, ite_eq_left rfl, hPowEqCoeff_3,
      coeffIdentity_233, hEvalIffIdentity_8, zero_mul, hPowEqCoeff_4, add_comm (k * M) (k' * M),
      coeffIdentity_233, hSpanInsertIdentity, zero_mul, sub_zero, zero_add]
  obtain ⟨j0Impl, hj0⟩ := coeffBound_31 Z r hr
  have hμ : ‖σ‖ * (hValuationLeOneIffIdentity_6 ^ M * πQ ^ M) ≤ ‖Z.coeff j0Impl‖ * r ^ j0Impl := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [hZs, hCoeffInProof_29, hCoeffInProof_30, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have hMPos : 0 < hValuationLeOneIffIdentity_6 ^ M * πQ ^ M := mul_pos (pow_pos hPMembership M) (pow_pos hAlgebraicNumbersEqBy_3 M)
  have hMinpolyIdentity_3 : 0 < ‖Z.coeff j0Impl‖ * r ^ j0Impl := lt_of_lt_of_le (mul_pos hSpaceMvPolynomial hMPos) hμ
  have hAevalNePoint := coeffIdentity_281 Q Z r hr k' j0Impl hQ hj0
  have hCoeffIdentityIdentity_5 := coeffIdentity_281 P (Q * Z) r hr k (k' + j0Impl) hP hAevalNePoint.1
  have hbig : ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl)) =
      hValuationLeOneIffIdentity_6 * (πQ * (‖Z.coeff j0Impl‖ * r ^ j0Impl)) := by
    rw [hCoeffIdentityIdentity_5.2, hAevalNePoint.2, hCoeffInProof_29, hCoeffInProof_30]
  have hCoeffIdentity_92 : ∀ n, ‖(MvPolynomialDerivationCarrier ^ M).coeff n‖ * r ^ n ≤ hValuationLeOneIffIdentity_6 ^ M :=
    coeffLePow_13 MvPolynomialDerivationCarrier r hr _ hPMembership.le (by rw [polynomialInProof_117, hCoeffInProof_29]; exact coeffLeNorm_2 _ _ r hr) M
  have hCoeffIdentity_85 : ∀ n, ‖(SubfieldCountableCondition_3 ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    coeffLePow_13 SubfieldCountableCondition_3 r hr _ hAlgebraicNumbersEqBy_3.le (by rw [hQMembership_2, hCoeffInProof_30]; exact coeffLeNorm_2 _ _ r hr) M
  have hsP : 0 ≤ δ * hValuationLeOneIffIdentity_6 := mul_nonneg hValueNonneg hPMembership.le
  have hSMemQ : 0 ≤ δ * πQ := mul_nonneg hValueNonneg hAlgebraicNumbersEqBy_3.le
  have hPadicAlgCl_18 := coeffLePow_13 MvPolynomialBallCondition r hr _ hsP hBNotMemRoots M
  have hPadicAlgCl_10 := coeffLePow_13 basisDim r hr _ hSMemQ hBMemRoots M
  have h1 := coeffLeMul_8 _ _ r hr _ _ (mul_nonneg hAlgebraicNumbersEqBy_3.le (pow_nonneg hAlgebraicNumbersEqBy_3.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (coeffLeMul_8 Q (SubfieldCountableCondition_3 ^ M) r hr _ _ hAlgebraicNumbersEqBy_3.le (pow_nonneg hAlgebraicNumbersEqBy_3.le M) hKrullDimLE hCoeffIdentity_85)
    (coeffLeMul_8 evalIff_6 (MvPolynomialBallCondition ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP hPadicAlgCl_18)
  have h2 := coeffLeMul_8 _ _ r hr _ _ (mul_nonneg hPMembership.le (pow_nonneg hPMembership.le M))
    (mul_nonneg hSMemQ (pow_nonneg hSMemQ M))
    (coeffLeMul_8 P (MvPolynomialDerivationCarrier ^ M) r hr _ _ hPMembership.le (pow_nonneg hPMembership.le M) hYbar hCoeffIdentity_92)
    (coeffLeMul_8 spanInsert_2 (basisDim ^ M) r hr _ _ hSMemQ (pow_nonneg hSMemQ M) hQMembership hPadicAlgCl_10)
  have hEb : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * hValuationLeOneIffIdentity_6 * (δ * hValuationLeOneIffIdentity_6) ^ M) = δ ^ (M + 1) * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) := by
      ring
    have e2 : hValuationLeOneIffIdentity_6 * hValuationLeOneIffIdentity_6 ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < hValuationLeOneIffIdentity_6 * πQ := mul_pos hPMembership hAlgebraicNumbersEqBy_3
  have hgt : ‖E.coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl)) <
      ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl)) := by
    rw [hbig]
    calc ‖E.coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl))
        ≤ δ ^ (M + 1) * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) := hEb _
      _ ≤ δ ^ M * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hValueNonneg hMaxEqMaxLt_5.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (hValuationLeOneIffIdentity_6 * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = hValuationLeOneIffIdentity_6 * (πQ * (‖σ‖ * (hValuationLeOneIffIdentity_6 ^ M * πQ ^ M))) := by ring
      _ ≤ hValuationLeOneIffIdentity_6 * (πQ * (‖Z.coeff j0Impl‖ * r ^ j0Impl)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hAlgebraicNumbersEqBy_3.le) hPMembership.le
  have hlt : ‖E.coeff (k + (k' + j0Impl))‖ < ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have hDerivative_4 : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (MvPolynomialDerivationCarrier ^ M * SubfieldCountableCondition_3 ^ M)).coeff (k + (k' + j0Impl))‖ = ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have hDD : MvPolynomialDerivationCarrier ^ M * SubfieldCountableCondition_3 ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [hPowEqCoeff_4, hPowEqCoeff_3, pow_add, C_mul]
    ring
  rw [hDD, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at hDerivative_4
  split_ifs at hDerivative_4 with hle
  · refine ⟨k + (k' + j0Impl) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = hValuationLeOneIffIdentity_6 ^ M * πQ ^ M := by
      rw [hCoeffInProof_29, hCoeffInProof_30, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + j0Impl)) =
        r ^ (k + (k' + j0Impl) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ hMPos
    calc ‖σ‖ * hValuationLeOneIffIdentity_6 * πQ * (hValuationLeOneIffIdentity_6 ^ M * πQ ^ M) = hValuationLeOneIffIdentity_6 * (πQ * (‖σ‖ * (hValuationLeOneIffIdentity_6 ^ M * πQ ^ M))) := by ring
      _ ≤ hValuationLeOneIffIdentity_6 * (πQ * (‖Z.coeff j0Impl‖ * r ^ j0Impl)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hAlgebraicNumbersEqBy_3.le) hPMembership.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl)) := hbig.symm
      _ = _ := by
          rw [← hDerivative_4, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at hDerivative_4
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + j0Impl))‖ * r ^ (k + (k' + j0Impl)) := by
      rw [hbig]
      exact mul_pos hPMembership (mul_pos hAlgebraicNumbersEqBy_3 hMinpolyIdentity_3)
    rw [← hDerivative_4, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem nhdsWithinIio_2 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : CoeffCondition_31 P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      CoeffCondition_25 P r' k := by
  obtain ⟨hk, hmax, hlowImpl⟩ := hP
  have hkInProof : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have h1a : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    h1a.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (hlowImpl n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have hq0Impl : 0 < r' / r := div_pos h0 hr
    have hq1Impl : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hqqImpl : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ hq0Impl hq1Impl h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left hqqImpl (by positivity)

theorem padicAlgClLeDerivative_2 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : CoeffCondition_31 P r k) (hQ : CoeffCondition_31 Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have coreInProof : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have hLogIdentity_18 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, hd1Impl, hd2Impl⟩ :=
    (h1.and (h2.and ((nhdsWithinIio_2 P r hr k hP).and
      (nhdsWithinIio_2 Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := padicAlgClLeDerivative P Q r' h0 k k' hd1Impl hd2Impl τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem existsCoeffCondition_7 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, CoeffCondition_31 P r k := by
  obtain ⟨n0, hn0Impl, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 hn0Impl)) (pow_pos hr _)
  have hallImpl : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, hallImpl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push Not at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem aEqB_152 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : CoeffCondition_31 P r a) (hb : CoeffCondition_31 P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem coeffCondition_98 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : CoeffCondition_25 P r k) : CoeffCondition_31 P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem sumLtC_4 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem sumLeC_10 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem coeffIdentity_247 {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem coeffConditionEqCoeff {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : CoeffCondition_31 A r a) (hB : CoeffCondition_31 B r b) :
    CoeffCondition_31 (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have hCoeffEqMulPos : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have extInProof_2 : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) extInProof_2
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) hCoeffEqMulPos
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hrestImpl : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine sumLtC_4 _ _ (pow_nonneg hr.le _) (mul_pos hCoeffEqMulPos extInProof_2) fun x hx => ?_
      obtain ⟨hNeInProof, hx⟩ := Finset.mem_erase.1 hx
      rw [coeffIdentity_247 A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push Not at hc
      exact hNeInProof (Prod.ext (by omega) (by omega))
    have hmainImpl : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := coeffIdentity_247 A B r _ (a, b) hmem
    have hpowImpl : 0 < r ^ (a + b) := pow_pos hr _
    have hNeInProof : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at hmainImpl
      rw [hmainImpl] at hrestImpl
      exact lt_irrefl _ hrestImpl
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hNeInProof, max_eq_left]
    · exact hmainImpl
    · rw [← hmainImpl] at hrestImpl
      exact (lt_of_mul_lt_mul_right hrestImpl hpowImpl.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos hCoeffEqMulPos extInProof_2))
  · rw [htop, Polynomial.coeff_mul]
    refine sumLeC_10 _ _ (pow_nonneg hr.le _) (mul_pos hCoeffEqMulPos extInProof_2).le fun x hx => ?_
    rw [coeffIdentity_247 A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) hCoeffEqMulPos.le
  · rw [htop, Polynomial.coeff_mul]
    refine sumLtC_4 _ _ (pow_nonneg hr.le _) (mul_pos hCoeffEqMulPos extInProof_2) fun x hx => ?_
    rw [coeffIdentity_247 A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push Not at hc
    omega

theorem coeffCondition_56 {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : CoeffCondition_31 A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    CoeffCondition_31 (A + E) r m := by
  have hpowImpl : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (hpowImpl n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (hpowImpl n)
  have rEPred_3 : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (hpowImpl m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt rEPred_3),
      max_eq_left rEPred_3.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem coeffConditionEqMvPolynomial {p : ℕ} [Fact p.Prime] (P0 LatticeSubmoduleCondition P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (mvPolynomialInProof hValuePos_43 : ℕ) (hP0 : CoeffCondition_25 P0 r mvPolynomialInProof) (hAevalGtElim : CoeffCondition_25 LatticeSubmoduleCondition r hValuePos_43)
    (aevalInProof_80 : ∃ j, ∀ n, ‖(P * LatticeSubmoduleCondition - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', CoeffCondition_31 P r k ∧ CoeffCondition_31 Q r k' ∧ (k : ℤ) - k' = (mvPolynomialInProof : ℤ) - hValuePos_43 := by
  obtain ⟨j, hj⟩ := aevalInProof_80
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have hPNeBot : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := existsCoeffCondition_7 Q hQ hr
  obtain ⟨k, hk⟩ := existsCoeffCondition_7 P hPNeBot hr
  have h1 := (coeffConditionEqCoeff hr (coeffCondition_98 hr hP0) hk').1
  have h2 := coeffCondition_56 hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * LatticeSubmoduleCondition - P0 * Q) = P * LatticeSubmoduleCondition by ring] at h2
  have h3 := (coeffConditionEqCoeff hr hk (coeffCondition_98 hr hAevalGtElim)).1
  have he := aEqB_152 h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem algebraMapIdentity_383 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (hρ : IntegralIdentityLogCondition c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact kInProof
  have hcoefImpl : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.algebraicIndependentIdentity 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← hcoefImpl n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | hNeInProof
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← hcoefImpl 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ hNeInProof (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, hcoefImpl]⟩

theorem algebraMapIffNorm_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [iffWithZeroCoeLeCoe_4 ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem aevalNeLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (hρ : IntegralIdentityLogCondition c 0 ρ) (P0 LatticeSubmoduleCondition P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : CoeffCondition_25 P0 ‖ρ‖ k) (hAevalGtElim : CoeffCondition_25 LatticeSubmoduleCondition ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (aevalInProof_80 : H.v 0 ρ (aeval z P * aeval z LatticeSubmoduleCondition / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        logLeNatAbs (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have hAevalDistinct_33 : aeval z LatticeSubmoduleCondition ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at aevalInProof_80
    exact lt_irrefl _ aevalInProof_80
  have hAevalDistinct_50 : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at aevalInProof_80
    exact lt_irrefl _ aevalInProof_80
  have hlt : H.v 0 ρ (aeval z (P * LatticeSubmoduleCondition - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z LatticeSubmoduleCondition / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * LatticeSubmoduleCondition - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at aevalInProof_80
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero hAevalDistinct_50 hQ
    exact (div_lt_one₀ hpos).1 aevalInProof_80
  have hIntegrableGtMul : ∃ j, ∀ n, ‖(P * LatticeSubmoduleCondition - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (algebraMapIdentity_383 H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((algebraMapIdentity_383 H ρ hρ (P * LatticeSubmoduleCondition - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [algebraMapIffNorm_3] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, padicAlgCl_23, hLP, toConeInProof, hkkImpl⟩ := coeffConditionEqMvPolynomial P0 LatticeSubmoduleCondition P Q ‖ρ‖ hr k k' hP0 hAevalGtElim hIntegrableGtMul
  obtain ⟨n, hn⟩ := padicAlgClLeDerivative_2 P Q ‖ρ‖ hr kl padicAlgCl_23 hLP toConeInProof τ
  have mulIdentity_19 : (kl : PadicAlgCl p) - (padicAlgCl_23 : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← hkkImpl]
    push_cast
    ring
  rw [mulIdentity_19] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have ht0Impl : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have mvPolynomialInProof_37 : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (algebraMapIdentity_383 H ρ hρ P).2
    rw [hm, algebraMapIffNorm_3, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have hValuationLtOne_3 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff padicAlgCl_23 * ρ ^ padicAlgCl_23)) := by
    obtain ⟨m, hm⟩ := (algebraMapIdentity_383 H ρ hρ Q).2
    rw [hm, algebraMapIffNorm_3, norm_mul, norm_mul, norm_pow, norm_pow]
    exact toConeInProof.2.1 m
  have hNMembership : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff padicAlgCl_23 * ρ ^ padicAlgCl_23))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((algebraMapIdentity_383 H ρ hρ N).1 n)
    rw [algebraMapIffNorm_3]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff padicAlgCl_23 * ρ ^ padicAlgCl_23))) :=
        mul_le_mul' le_rfl (mul_le_mul' mvPolynomialInProof_37 hValuationLtOne_3)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff padicAlgCl_23 * ρ ^ padicAlgCl_23))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := hNMembership
  have hNeInProof : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using ht0Impl)
  have hAevalDistinct_2 : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact hNeInProof (le_antisymm hle zero_le)
  refine ⟨hAevalDistinct_2, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (iffWithZeroCoeLeCoe_4 hNeInProof ((Valuation.ne_zero_iff _).2 hAevalDistinct_2) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem algebraMapBound_49 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [iffWithZeroCoeLeCoe_4 ((Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem algebraMapStrictBound_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((octic_map_nonzero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le)
  rw [iffWithZeroCoeLeCoe_4 hvt ((Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem algebraMapNeLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (padicAlgCl_21 : PadicAlgCl p) (hValueNonneg_22 : padicAlgCl_21 ≠ 0)
    (hst : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F padicAlgCl_21 * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : IntegralIdentityLogCondition c 0 ρ) (g : F) (hg : g ≠ 0) (P0 LatticeSubmoduleCondition : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : CoeffCondition_25 P0 ‖ρ‖ k) (hQ : CoeffCondition_25 LatticeSubmoduleCondition ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ) ≠ 0 ∧
      Real.log (‖padicAlgCl_21‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        logLeNatAbs (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (octic_map_nonzero _).2 hx
  have hv0Impl : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have hSubNeNormPosIff : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.algebraicIndependentIdentity 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (hv0Impl _ (hι _ kInProof))] at h1
    exact h1
  have hz0Impl : z ≠ 0 := fun h0 =>
    hv0Impl _ (hι _ kInProof) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have algebraMapInProof_174 := hι padicAlgCl_21 hValueNonneg_22
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F padicAlgCl_21 * z) - 1 := ⟨_, rfl⟩
  have hSubMemPow : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F padicAlgCl_21 * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have hAlgebraMapIdentity_163 : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε hSubMemPow, mul_one, hzρ]
  have listHeightLog : H.v 0 ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) = 1 := by
    have e : g * aeval z LatticeSubmoduleCondition / aeval z P0 = 1 + (g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have hAevalDistinct_10 : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at listHeightLog
    exact zero_ne_one listHeightLog
  have hAevalDistinct_13 : aeval z LatticeSubmoduleCondition ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at listHeightLog
    exact zero_ne_one listHeightLog
  obtain ⟨n, hn⟩ := (algebraMapIdentity_383 H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (algebraMapIdentity_383 H ρ hρ LatticeSubmoduleCondition).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (LatticeSubmoduleCondition.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have hgcImpl : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (hv0Impl _ hAevalDistinct_10)] at listHeightLog
    rw [eq_div_iff (hv0Impl _ hAevalDistinct_13), listHeightLog]
  have hg0 : H.v 0 ρ g ≠ 0 := hv0Impl g hg
  have hCgNeMapZero : cg ≠ 0 := fun h0 => hg0 (by rw [hgcImpl, h0, map_zero, map_zero])
  obtain ⟨t0, hEqZeroOrEqSucc, hAbsPow⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have ht0Impl : t0 ≠ 0 := norm_pos_iff.1 hEqZeroOrEqSucc
  have hAlgebraMapEqBy_79 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := algebraMapStrictBound_3 H 0 ρ t0 1 (by rw [norm_one]; exact hAbsPow.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have hAlgebraMapStrictBound_3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    algebraMapStrictBound_3 H 0 ρ _ _ (hAbsPow.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero hCgNeMapZero ht0Impl)
  rw [map_mul, map_mul, ← hgcImpl] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left hAlgebraMapEqBy_79 (zero_lt_iff.2 hg0))
  have hrgImpl : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← hrgImpl, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have hIsRootEqMemRoots : β * r = g - r := by
    rw [hβ]
    field_simp
  have hBGtIdentity : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← hIsRootEqMemRoots, map_mul, ← hrgImpl, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have hAddBound_15 : H.v 0 ρ β < 1 := hBGtIdentity.trans hAlgebraMapEqBy_79
  have hMulBound_34 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := hBGtIdentity.trans hAlgebraMapStrictBound_3
  have hAddIdentity_203 : H.v 0 ρ (1 + β) = 1 := hv1 β hAddBound_15
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have aevalInProof_80 : H.v 0 ρ (aeval z P * aeval z LatticeSubmoduleCondition / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z LatticeSubmoduleCondition / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, hAddIdentity_203, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs hAddBound_15)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨hClosedBallMembership, eqnsInProof_3⟩ := aevalNeLog H ρ hρ P0 LatticeSubmoduleCondition P Q k k' hP hQ hPz hQz aevalInProof_80 τ (hm ▸ hτ')
  rw [← hm] at eqnsInProof_3
  obtain ⟨hContinuousEqBy_2, hXc⟩ : ∃ hContinuousEqBy_2 : F, hContinuousEqBy_2 = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← hXc] at hClosedBallMembership eqnsInProof_3
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) := by
    rw [iffWithZeroCoeLeCoe_4 (hv0Impl _ (hι _ hSubNeNormPosIff)) (hv0Impl _ hClosedBallMembership) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact eqnsInProof_3
  have hInrIdentity_2 : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    algebraMapBound_49 H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have ecInProof_2 : H.v 0 ρ hContinuousEqBy_2 ≤ H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ hContinuousEqBy_2 = H.v 0 ρ ((hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (hInrIdentity_2.trans hXm)
  have hDr : D r / r = algebraMap (PadicAlgCl p) F padicAlgCl_21 * (1 + ε) * hContinuousEqBy_2 := by
    rw [hr, hXc, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have hAddDistinct_23 : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hAddIdentity_203
    exact zero_ne_one hAddIdentity_203
  have hCastSuccIdentity : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ) =
      algebraMap (PadicAlgCl p) F padicAlgCl_21 * (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F padicAlgCl_21 * ε * hContinuousEqBy_2 + D β / (1 + β)) := by
    rw [hCastSuccIdentity, hDr, map_mul]
    ring
  have hAlgebraMapDistinct_20 : H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) ≠ 0 := hv0Impl _ hClosedBallMembership
  have hAlgebraMapEqZeroLtIff : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21) := zero_lt_iff.2 (hv0Impl _ algebraMapInProof_174)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * ε * hContinuousEqBy_2) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hAlgebraMapEqZeroLtIff
    calc H.v 0 ρ ε * H.v 0 ρ hContinuousEqBy_2 ≤ H.v 0 ρ ε * H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left ecInProof_2 zero_le
      _ < 1 * H.v 0 ρ (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right hSubMemPow (zero_lt_iff.2 hAlgebraMapDistinct_20)
      _ = _ := one_mul _
  have hR2Impl : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, hAddIdentity_203, div_one, map_mul]
    have hlip := H.evalBoundInProof 0 ρ hρ β
    rw [map_mul, hAlgebraMapIdentity_163] at hlip
    have valuationInProof_90 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (hv0Impl _ (hι _ kInProof))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ valuationInProof_90
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (hMulBound_34.trans_le hXm) hAlgebraMapEqZeroLtIff
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * ε * hContinuousEqBy_2 + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 hR2Impl)
  have hdescInProof_2 : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F padicAlgCl_21 * (hContinuousEqBy_2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have hE0 : D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at hdescInProof_2
    exact mul_ne_zero (hv0Impl _ algebraMapInProof_174) hAlgebraMapDistinct_20 hdescInProof_2.symm
  refine ⟨hE0, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (padicAlgCl_21 * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ)) := by
    rw [hdescInProof_2, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le
  rw [iffWithZeroCoeLeCoe_4 (hv0Impl _ (hι _ (mul_ne_zero hValueNonneg_22 hSubNeNormPosIff))) (hv0Impl _ hE0) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem padicAlgClIdentity_8 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem denIffLog (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem numIffLog_2 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem xLtNorm_3 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlpImpl : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hlpImpl).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padicAlgClIdentity_8, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, denIffLog p q x hx]
    exact (div_lt_iff₀ hlpImpl).1 hq1Impl
  · rw [hnorm, numIffLog_2 p q y hy]
    exact (lt_div_iff₀ hlpImpl).1 hq2Impl

theorem powIdentity_723 (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem existsCoeffCondition_3 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → CoeffCondition_25 P r k) ∧
      (∀ r, s - ε < r → r < s → CoeffCondition_25 P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have hNeInProof : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' hNeInProof (fun n => f n s) with hM
  set PrimrecConstCondition := P.support.filter (fun n => f n s = M) with hAevalEqZero
  have hByIdentity_665 : PrimrecConstCondition.Nonempty := by
    obtain ⟨n, hn, hNLeAdd⟩ := Finset.exists_mem_eq_sup' hNeInProof (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hNLeAdd.symm⟩⟩
  set k := PrimrecConstCondition.max' hByIdentity_665 with hLogHeight_12
  set k₂ := PrimrecConstCondition.min' hByIdentity_665 with ratFunc_95
  have hMax'MemIdentity : k ∈ PrimrecConstCondition := Finset.max'_mem _ _
  have hMin'MemIdentity : k₂ ∈ PrimrecConstCondition := Finset.min'_mem _ _
  have hkS : k ∈ P.support := (Finset.mem_filter.mp hMax'MemIdentity).1
  have hSupportEqMemFilter : k₂ ∈ P.support := (Finset.mem_filter.mp hMin'MemIdentity).1
  have hKLtM : f k s = M := (Finset.mem_filter.mp hMax'MemIdentity).2
  have hMemFilterIdentity_32 : f k₂ s = M := (Finset.mem_filter.mp hMin'MemIdentity).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have hzeroImpl : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have hMPos : 0 < M := hKLtM ▸ hpos k hkS s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have logHeightLeFinrank : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [hKLtM]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [hMemFilterIdentity_32]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp logHeightLeFinrank
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 hr2Impl n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hNLeAdd : f n s = M
      · have hPowEqHk : n < k := lt_of_le_of_ne
          (Finset.le_max' PrimrecConstCondition n (Finset.mem_filter.mpr ⟨hn, hNLeAdd⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := powIdentity_723 ‖P.coeff n‖ r s hs0 n
        have e2 := powIdentity_723 ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, hNLeAdd, hKLtM]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 hPowEqHk) hMPos
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hNLeAdd
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [hzeroImpl n hn r]
      exact hpos k hkS r hr0
  · intro r hr1 hr2Impl n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hNLeAdd : f n s = M
      · have hPowEqHk : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le PrimrecConstCondition n (Finset.mem_filter.mpr ⟨hn, hNLeAdd⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr hr2Impl
        have e1 := powIdentity_723 ‖P.coeff n‖ r s hs0 n
        have e2 := powIdentity_723 ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, hNLeAdd, hMemFilterIdentity_32]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 hPowEqHk) hMPos
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hNLeAdd
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [hzeroImpl n hn r]
      exact hpos k₂ hSupportEqMemFilter r hr0

theorem mulEqAdd_144 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aevalDistinct_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 LatticeSubmoduleCondition : (PadicAlgCl p)[X])
    (hs : v (g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z LatticeSubmoduleCondition ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem aevalDistinct_29 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (hρ : IntegralIdentityLogCondition c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : CoeffCondition_25 P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ logLeNatAbs (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ kInProof)
  obtain ⟨hle, n, hn⟩ := algebraMapIdentity_383 H ρ hρ P
  have zMod_270 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hak)
  have hnk : n = k := by
    by_contra hNeInProof
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact zMod_270 (le_antisymm h1 zero_le)
    have submoduleZMod_125 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 han)
    rw [iffWithZeroCoeLeCoe_4 zMod_270 submoduleZMod_125 (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n hNeInProof) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => zMod_270 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 kInProof)), Real.log_pow]

theorem logIdentity_123 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (hρ : IntegralIdentityLogCondition c 0 ρ) (g : F) (P0 LatticeSubmoduleCondition : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : CoeffCondition_25 P0 ‖ρ‖ k) (hQ : CoeffCondition_25 LatticeSubmoduleCondition ‖ρ‖ k') :
    logLeNatAbs (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖LatticeSubmoduleCondition.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := aevalDistinct_29 H ρ hρ P0 k hP
  obtain ⟨hAevalGtElim, hQl⟩ := aevalDistinct_29 H ρ hρ LatticeSubmoduleCondition k' hQ
  have h1 : H.v 0 ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z LatticeSubmoduleCondition / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have mvPolynomialInProof_37 : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have hValuationLtOne_3 : H.v 0 ρ (aeval z LatticeSubmoduleCondition) ≠ 0 := (Valuation.ne_zero_iff _).2 hAevalGtElim
  rw [map_div₀, map_mul, div_eq_one_iff_eq mvPolynomialInProof_37] at h1
  have hValuationIdentity_4 : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mvPolynomialInProof_37 h1.symm
  have h3 := congrArg logLeNatAbs h1
  rw [mulEqAdd_144 hValuationIdentity_4 hValuationLtOne_3] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith
end polynomialGerm
end baseSubalgebra
end Arithmetic.PadicValuationGraphs
end
end
