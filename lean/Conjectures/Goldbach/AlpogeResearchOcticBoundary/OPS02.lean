import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPS01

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
namespace polynomialGerm
open Polynomial

theorem coeffConditionStrictBound {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 LatticeSubmoduleCondition : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : LatticeSubmoduleCondition ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      CoeffCondition_25 P0 ‖ρ‖ k ∧ CoeffCondition_25 LatticeSubmoduleCondition ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨hMulLeftCancelIdentity, he1, -, k1Impl, -, hk1Impl, -⟩ := existsCoeffCondition_3 P0 hP ‖c‖ hc0
    obtain ⟨hLeMulOfOneLeRightIdentity, he2Impl, -, k2Impl, -, hk2Impl, -⟩ := existsCoeffCondition_3 LatticeSubmoduleCondition hQ ‖c‖ hc0
    refine ⟨k1Impl, k2Impl, fun θ hθ => ?_⟩
    have hMaxEqLtMaxOfLtRight : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hMaxEqMaxLt_2 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have continuousInProof_100 : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ hMaxEqLtMaxOfLtRight]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + hMulLeftCancelIdentity) (‖c‖ + hLeMulOfOneLeRightIdentity)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 continuousInProof_100)
    obtain ⟨ρ, h1, h2⟩ := xLtNorm_3 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, h1Impl, hCBound_4⟩ := h2
    have kInProof : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 kInProof, h1Impl, ?_⟩, ?_, ?_, hk1Impl _ h1 ha, hk2Impl _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, ite_false, norm_div]
      rw [lt_div_iff₀ kInProof]
      rw [lt_div_iff₀ hMaxEqLtMaxOfLtRight] at hCBound_4
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, ite_false, norm_div]
      rw [div_lt_one kInProof]
      exact h1
  · obtain ⟨hMulLeftCancelIdentity, he1, hE1Bound, -, k1Impl, -, hk1Impl⟩ := existsCoeffCondition_3 P0 hP 1 one_pos
    obtain ⟨hLeMulOfOneLeRightIdentity, he2Impl, hExpEqBy, -, k2Impl, -, hk2Impl⟩ := existsCoeffCondition_3 LatticeSubmoduleCondition hQ 1 one_pos
    refine ⟨k1Impl, k2Impl, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - hMulLeftCancelIdentity) (1 - hLeMulOfOneLeRightIdentity)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - hMulLeftCancelIdentity) (1 - hLeMulOfOneLeRightIdentity)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := xLtNorm_3 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨hLe_99, hCBound_4⟩, ha, hb'⟩ := h1
    have kInProof : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt hCBound_4
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 kInProof, h2, ?_⟩, ?_, ?_,
      hk1Impl _ (by linarith) h2, hk2Impl _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact hCBound_4
    · simpa using hLe_99
    · simpa using h2

theorem xNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 LatticeSubmoduleCondition : (PadicAlgCl p)[X])
    (hs : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (g * aeval z LatticeSubmoduleCondition / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → ∀ k k' : ℕ, CoeffCondition_25 P0 ‖ρ‖ k → CoeffCondition_25 LatticeSubmoduleCondition ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ logLeNatAbs (H.v 0 ρ x))
    (hq : q (if b then primrecSucc (w g) else -primrecSucc (w g))) :
    x ≠ 0 ∧ L (if b then primrecSucc (w g) else -primrecSucc (w g)) ≤ logLeNatAbs (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨ackBound_4, kInProof⟩ : ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := xLtNorm_3 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨hAevalDistinct_23, hAevalDistinct_27⟩ := aevalDistinct_19 (H.v 0 ackBound_4) z g P0 LatticeSubmoduleCondition (hs ackBound_4 kInProof)
  have hP0 : P0 ≠ 0 := fun h => hAevalDistinct_23 (by rw [h, map_zero])
  have hAevalGtElim : LatticeSubmoduleCondition ≠ 0 := fun h => hAevalDistinct_27 (by rw [h, map_zero])
  obtain ⟨k, k', hradImpl⟩ := coeffConditionStrictBound c hc1 b hw.1 P0 LatticeSubmoduleCondition hP0 hAevalGtElim
  obtain ⟨r, hr1, hrgImpl⟩ := hw.2 g hg
  obtain ⟨realInProof_37, hA1, he1, hE1Bound, hP1, hQ1Impl⟩ := hradImpl r hr1
  obtain ⟨impCastHomEq, hA2, he2Impl, hExpEqBy, hP2, hQ2Impl⟩ := hradImpl _ hE1Bound
  have submonoidInProof := hrgImpl realInProof_37 hA1 he1
  have G2 := hrgImpl impCastHomEq hA2 (he1.trans he2Impl)
  have L1 := logIdentity_123 H.tosubmoduleInProof_22 realInProof_37 hA1 g P0 LatticeSubmoduleCondition (hs realInProof_37 hA1) k k' hP1 hQ1Impl
  have L2 := logIdentity_123 H.tosubmoduleInProof_22 impCastHomEq hA2 g P0 LatticeSubmoduleCondition (hs impCastHomEq hA2) k k' hP2 hQ2Impl
  have equationInProof : ((k : ℤ) - k') = (if b then primrecSucc (w g) else -primrecSucc (w g)) := by
    have hp1 : 0 < ‖realInProof_37‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖impCastHomEq‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, ite_false, norm_div] at submonoidInProof G2 he2Impl ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at submonoidInProof
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖impCastHomEq‖ < ‖realInProof_37‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at he2Impl
      have hl : Real.log ‖impCastHomEq‖ < Real.log ‖realInProof_37‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + primrecSucc (w g)) * (Real.log ‖realInProof_37‖ - Real.log ‖impCastHomEq‖) = 0 := by
        linear_combination (submonoidInProof - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(primrecSucc (w g) : ℝ))
      · linarith
    · simp only [ite_true] at submonoidInProof G2 he2Impl ⊢
      have hl : Real.log ‖realInProof_37‖ < Real.log ‖impCastHomEq‖ := Real.log_lt_log hp1 he2Impl
      have h0 : ((k : ℝ) - k' - primrecSucc (w g)) * (Real.log ‖realInProof_37‖ - Real.log ‖impCastHomEq‖) = 0 := by
        linear_combination (submonoidInProof - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (primrecSucc (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [equationInProof]; exact hq
  have hx0 : x ≠ 0 := (hL realInProof_37 hA1 k k' hP1 hQ1Impl hq').1
  refine ⟨hx0, ?_⟩
  rw [← equationInProof]
  obtain ⟨submatrixInProof, hSubmatrix_8, hSubmatrix_7⟩ := hw.2 x hx0
  by_contra hlt
  push Not at hlt
  set B : ℝ := (primrecSucc (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - logLeNatAbs (w x) with hδ
  have hValueNonneg : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hexpImpl : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, heImpl, hP, hQ⟩ := hradImpl (max submatrixInProof (Real.exp (-(δ / (|B| + 1)))))
    (max_lt hSubmatrix_8 hexpImpl)
  rw [max_lt_iff] at he
  have hEPos : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have hLogNonneg : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg hEPos heImpl
  have logInProof_152 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt hEPos).2 he.2
  have hEvalNeZero := hSubmatrix_7 ρ hA he.1
  have hOneLeLog := (hL ρ hA k k' hP hQ hq').2
  rw [hEvalNeZero] at hOneLeLog
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg hLogNonneg, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ logLeNatAbs (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact hOneLeLog
  linarith

theorem algebraMapEqLog_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have hNeInProof : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ hNeInProof
  have consValFinOne : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := xLtNorm_3 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 consValFinOne) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [ite_eq_left rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have hmpos : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 consValFinOne
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min consValFinOne (by rw [lt_div_iff₀ hmpos]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := xLtNorm_3 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hDominantModulusEqLtOfLeOfNe, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ hmpos] at h3
        rw [ite_eq_right (by decide), norm_div, lt_div_iff₀ hDominantModulusEqLtOfLeOfNe]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end polynomialGerm
theorem polynomialGerm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.polynomialInProof e).1 ≠ 0) : MeasureSubgroupEquivCondition (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.polynomialInProof e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨padicAlgCl_21, hValueNonneg_22, hst⟩ := A.dirInProof i
  have hst' : ∀ a ρ, IntegralIdentityLogCondition (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F padicAlgCl_21 * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [ite_eq_right hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      logLeNatAbs ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => polynomialGerm.algebraMapEqLog_4 (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ) ≠ 0 ∧
      Real.log (‖padicAlgCl_21‖ * max ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        logLeNatAbs ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, LatticeSubmoduleCondition, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then primrecSucc ((A.S e.1).w e.2 g) else -primrecSucc ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := polynomialGerm.xNePrimrecSucc (A.H i) b _ hW g hg P0 LatticeSubmoduleCondition (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (padicAlgCl_21 * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖padicAlgCl_21‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => polynomialGerm.algebraMapNeLog (A.H i).tosubmoduleInProof_22 padicAlgCl_21 hValueNonneg_22 hst' ρ hρ g hg
        P0 LatticeSubmoduleCondition (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨padicAlgCl_21, hValueNonneg_22, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : primrecSucc ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have hMinpolyIdentity : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hMinpolyIdentity
    obtain ⟨hNeInProof, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNeInProof hle
    have e1 : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hmkImpl : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    rw [e1, polynomialGerm.iffValuationNeZeroIff (A.S e.1) e.2
      ((octic_map_nonzero (algebraMap (PadicAlgCl p) F)).2 hmkImpl) hNeInProof, hconst _ hmkImpl, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hAlgebraMapNeRoot_2 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (octic_map_nonzero _).2 hκ'
    have hIsFractionRingIdentity : ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / padicAlgCl_21‖ := by
      by_contra hNeInProof
      obtain ⟨hx, hle⟩ := hbound g hg (κ / padicAlgCl_21) hNeInProof
      rw [mul_div_cancel₀ _ hValueNonneg_22] at hx hle
      have hle' : (A.S e.1).finsuppStrictBound (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).finsuppStrictBound (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [polynomialGerm.iffValuationNeZeroIff (A.S e.1) e.2 hAlgebraMapNeRoot_2 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖padicAlgCl_21‖ * ‖κ / padicAlgCl_21‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hMinpolyIdentity : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hIsFractionRingIdentity
      exact div_ne_zero hκ' hValueNonneg_22 hIsFractionRingIdentity
    have hmkImpl : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    have hnorm : ‖((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21‖ = ‖κ‖ := by
      rw [norm_mul, hIsFractionRingIdentity, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
    have e1 : ((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((primrecSucc ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * padicAlgCl_21)
        ≠ 0 := (octic_map_nonzero _).2 hmkImpl
    rw [e1]
    apply le_antisymm
    · rw [polynomialGerm.iffValuationNeZeroIff (A.S e.1) e.2 hm0 hAlgebraMapNeRoot_2, hconst _ hmkImpl, hconst _ hκ', hnorm]
    · rw [polynomialGerm.iffValuationNeZeroIff (A.S e.1) e.2 hAlgebraMapNeRoot_2 hm0, hconst _ hmkImpl, hconst _ hκ', hnorm]

theorem primrecSuccIdentity_159 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem primrecSuccNeg_2 (x : Γ) (h0 : logLeNatAbs x = 0) (h1 : 1 < x) : primrecSucc x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem subalgebraLtPrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hF : PairSpaceCondition D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, subalgebraInProof (A.c i) a ∧ 0 < primrecSucc ((A.H i).u a (g / h)) ∧
      (primrecSucc ((A.H i).u a g) ≠ 0 ∨ primrecSucc ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, PlaceImpl (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have subgroupZMod_3 : primrecSucc (u (h / g)) ≠ 0 := (primrecSuccNeg_2 _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, subgroupZMod_3⟩
  refine ⟨i, a, ha, ?_⟩
  have hvImpl := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := primrecSuccNeg_2 _ (hvImpl.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, primrecSuccIdentity_159 _ _ listHeightLog hg0] at hneg
  rw [map_div₀, primrecSuccIdentity_159 _ _ hg0 listHeightLog]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem subalgebraDistinct_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun submoduleInProof_41 : A.V × Bool =>
      (A.polynomialInProof ⟨submoduleInProof_41.1, (A.two submoduleInProof_41.1).choose submoduleInProof_41.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.gEqInl j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.polynomialInProof ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, subalgebraInProof (A.c i) a ∧ primrecSucc ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.mvPolynomialLeFinrank g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end
