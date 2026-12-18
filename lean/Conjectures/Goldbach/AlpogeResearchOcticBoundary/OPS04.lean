import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPS02
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPS03

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.Submodule2 -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra


theorem algebraMapEqOne_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine xEqOne_3 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem algebraMapNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a : PadicAlgCl p} (ha : subalgebraInProof c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      primrecSucc (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hplImpl, h1⟩ := H.place a ha
  have hNeInProof : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, primrecSuccIdentity_9.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNeInProof, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((primrecSuccIff_3 hNeInProof (hplImpl.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, primrecSuccIdentity_8.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      algebraMapEqOne_66 hplImpl (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, ite_eq_right hb]
    exact ⟨one_ne_zero, primrecSuccIdentity_8.2⟩


section LogCondition_3
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
theorem SubmoduleMvPolynomialCondition.subIff_2 {c σ : (PadicAlgCl p)} (h : SubmoduleMvPolynomialCondition c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : IntegralIdentityLogCondition c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [ite_eq_left rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem NumberFieldCloseLogHeightSetupData.subInProof_8 (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (tendstoGtAtTop : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (hvImpl : ∀ τ : (PadicAlgCl p), min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → IntegralIdentityLogCondition (A.c j) a τ ∧ logLeNatAbs ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    logLeNatAbs (w g) = x + n * Real.log ‖ρ‖ ∧ primrecSucc (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at hvImpl
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : (PadicAlgCl p), max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (tendstoGtAtTop.trans t1.1) t2
      have l2Impl := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
      rw [← (hvImpl τ t1.1 t2).2, hs τ (hvImpl τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := xLtNorm p _ _ (lt_max_of_lt_left tendstoGtAtTop) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left tendstoGtAtTop).trans t1
    obtain ⟨τ', t3Impl, univPiFinset⟩ := xLtNorm p _ _ t0 t2
    have k1Impl := key τ t1 t2
    have k2Impl := key τ' (t1.trans t3Impl) univPiFinset
    have expLeNorm := Real.log_lt_log t0 t3Impl
    have : (primrecSucc (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 expLeNorm).ne' (by linarith)
    exact ⟨by rw [this] at k1Impl; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at hvImpl
    have key : ∀ τ : (PadicAlgCl p), ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have l2Impl := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
      rw [← (hvImpl τ t1 t2.1).2, hs τ (hvImpl τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := xLtNorm p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', t3Impl, univPiFinset⟩ := xLtNorm p _ _ p0 t1
    have k1Impl := key τ t1 t2
    have k2Impl := key τ' t3Impl (univPiFinset.trans t2)
    have expLeNorm := Real.log_lt_log (p0.trans t3Impl) univPiFinset
    have : (primrecSucc (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 expLeNorm).ne' (by linarith)
    exact ⟨by rw [this] at k1Impl; linarith, by rw [ite_eq_left rfl]; exact_mod_cast this⟩
end LogCondition_3

theorem mvPolynomialGtBit (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section IoiCondition_2
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
theorem pNeNatDegree (q : (PadicAlgCl p) × ℤ) : ∃ r : (PadicAlgCl p), q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have tendstoGtAtTop : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (tendstoGtAtTop hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨tendstoGtAtTop hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem finitePlaceEqFinrank {R : Set (PadicAlgCl p)} (hR : R.Finite) {y0Impl : ℝ} (h : 0 < y0Impl) : ∃ y > 0, y ≤ y0Impl ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨y0Impl, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases tendstoGtAtTop : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (tendstoGtAtTop ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 tendstoGtAtTop), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def submoduleInProof_12 {z : F} {c : (PadicAlgCl p)} (H : EtaleCoordinates l D z c) (a : (PadicAlgCl p)) (g : F) : Prop := ∃ (R : Set (PadicAlgCl p)) (S : Set ((PadicAlgCl p) × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → subalgebraInProof c a → primrecSucc (H.u a g) = q.2) ∧ ∀ τ, IntegralIdentityLogCondition c a τ → x < ‖τ‖ → ‖τ‖ < y →
      logLeNatAbs (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem finrankEqSubmodule {z : F} {c : (PadicAlgCl p)} (H : EtaleCoordinates l D z c) {a ρ : (PadicAlgCl p)} (h : IntegralIdentityLogCondition c a ρ) (g : F) (hg : g ≠ 0) : submoduleInProof_12 H a g := by
  have m1 : ∀ t : (PadicAlgCl p), t ≠ 0 → submoduleInProof_12 H a ((algebraMap (PadicAlgCl p) F) t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have prodEqMul : ∀ α : (PadicAlgCl p), submoduleInProof_12 H a (z - (algebraMap (PadicAlgCl p) F) α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [valuationLtOne_29 H s, ite_eq_left (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(algebraMapNePrimrecSucc H.tosubmoduleInProof_22 hi α).2, ite_eq_right (sub_ne_zero.1 h0)]
      · rw [valuationLtOne_29 H s, ite_eq_right fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have modelInProof : ∀ x y, x ≠ 0 → y ≠ 0 → submoduleInProof_12 H a x → submoduleInProof_12 H a y → submoduleInProof_12 H a (x * y) := by
    rintro f g pairIdentity g0Impl ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a4Impl⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 b1Impl, mul_ne_zero a2 b2Impl, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ pairIdentity) (valueNeZero_175 _ g0Impl)).2, a3 e hi, b3Impl e hi]
    · rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ pairIdentity) (valueNeZero_175 _ g0Impl)).1, a4Impl τ s t t', b4Impl τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 b2Impl)]
      push_cast; ring
  have sizeInProof : ∀ x, x ≠ 0 → submoduleInProof_12 H a x → submoduleInProof_12 H a x⁻¹ := by
    rintro f pairIdentity ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a4Impl⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(mulBoundInvNeZeroEq _ pairIdentity).2, a3 e hi]
    · rw [(mulBoundInvNeZeroEq _ pairIdentity).1, a4Impl τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset (PadicAlgCl p), (s.map fun α => z - (algebraMap (PadicAlgCl p) F) α).prod ≠ 0 ∧ submoduleInProof_12 H a (s.map fun α => z - (algebraMap (PadicAlgCl p) F) α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (algebraMapDistinct_4 H h α) ih.1, modelInProof _ _ (algebraMapDistinct_4 H h α) ih.1 (prodEqMul α) ih.2⟩
  have mp : ∀ P : Polynomial (PadicAlgCl p), Polynomial.aeval z P ≠ 0 → submoduleInProof_12 H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [polynomialEqAlgebraMap_2]
    exact modelInProof _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have maxLeMaxRightMap : submoduleInProof_12 H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [oneIdentity_102 _ (h1 a τ s), primrecSuccIdentity_8.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := algebraMapEqOne_66 (H.place a hi).1 t0
    rw [sub_sub, ← map_one (algebraMap (PadicAlgCl p) F), ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, primrecSuccIdentity_8.2]
  have := modelInProof _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (modelInProof _ _ hx hP maxLeMaxRightMap (mp P hP)) (sizeInProof _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem existsSubalgebra_5 (A : GenIndexLocRedData l D) (j : A.I) (a : (PadicAlgCl p)) (T : Set F) (hT : T.Finite) : ∃ R : Set (PadicAlgCl p), R.Finite ∧
    ∀ σ w', SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → (∀ ρ w, SubmoduleMvPolynomialCondition (A.c j) a ρ true → NumberFieldCloseLogHeightSetupData A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → SrcSubMembershipConstSrcData T w w') ∧
    (subalgebraInProof (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.PlacePrimrecSuccCondition_2 T (j, a) w') := by
  by_cases ha : subalgebraInProof (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨ackBound_4, q1Impl, q2Impl⟩ := xLtNorm p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at q1Impl
  choose! R S hR hS hP using finrankEqSubmodule (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans q1Impl.2), q2Impl, lt_max_of_lt_right q1Impl.1⟩
  choose rtImpl hrtImpl using pNeNatDegree (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ rtImpl '' S g, (hT.sdiff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [ite_eq_right Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have instNoIndexOfNat := Real.log_lt_log tendstoGtAtTop hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 instNoIndexOfNat, fun g hg => ?_⟩
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.1, primrecSuccIdentity_9.2]
    obtain ⟨q, a1, a2, -, a4Impl⟩ := hP g g0Impl ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inl h))
    have hvImpl : ∀ τ : (PadicAlgCl p), ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → IntegralIdentityLogCondition (A.c j) a τ ∧ logLeNatAbs ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.subIff_2 t (t'.trans_le s1), a4Impl τ (d'.subIff_2 t (t'.trans_le s1)) t t'⟩
    obtain ⟨b1Impl, b2Impl⟩ := s'.subInProof_8 d'.2.1 g0Impl s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.subInProof_8 d.2.1 g0Impl tendstoGtAtTop hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [ite_eq_left rfl] at b2Impl
    rw [ite_eq_right Bool.false_ne_true] at c2
    rw [primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, b1Impl, b2Impl, c1, c2, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, mvPolynomialGtBit _ instNoIndexOfNat fun n0 => ⟨_, (hrtImpl q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (hrtImpl q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases g0Impl : g = 0
  · refine ⟨by simp [g0Impl], by simp [g0Impl], fun t t0 h => ?_⟩
    rw [g0Impl, zero_sub, Valuation.map_neg, algebraMapEqOne_66 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : (PadicAlgCl p), 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → IntegralIdentityLogCondition (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have fractionRingAlgebraMap : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, IntegralIdentityLogCondition (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      logLeNatAbs ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → logLeNatAbs (w' f) = x + n * Real.log ‖σ‖ ∧ primrecSucc (w' f) = n :=
    fun f x n pairIdentity hf => s.subInProof_8 d.2.1 pairIdentity (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, a4Impl⟩ := hP g g0Impl 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := fractionRingAlgebraMap g _ _ g0Impl a4Impl
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [primrecSuccIff_3 (valueNeZero_175 _ g0Impl) (pl.1 g), a3 rfl hi]
    rw [primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, c1, c2, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := hrtImpl q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = (algebraMap (PadicAlgCl p) F) t
  · rw [gt]
  have t1 : (algebraMap (PadicAlgCl p) F) t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := algebraMapEqOne_66 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, primrecSuccIdentity_8.2]
  have pairIdentity : g / (algebraMap (PadicAlgCl p) F) t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := finitePlaceEqFinrank ((hR _ pairIdentity).union ((hS _ pairIdentity).image rtImpl)) s0
  obtain ⟨q', b1Impl, b2Impl, b3Impl, b4Impl⟩ := hP _ pairIdentity 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / (algebraMap (PadicAlgCl p) F) t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← b3Impl rfl hi]
    exact lt_of_le_of_ne ((primrecSuccIff_3 (valueNeZero_175 _ pairIdentity) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (xEqOne_3 (valueNeZero_175 _ pairIdentity) (pl.1 _) e.symm)
  obtain ⟨τ, t2, t3Impl⟩ := xLtNorm p _ _ (half_pos y0Impl) (half_lt_self y0Impl)
  have univPiFinset := (half_pos y0Impl).trans t2
  have ltOfLeOfNeSubAddCancel := ad τ univPiFinset (t3Impl.trans_le y1Impl)
  obtain ⟨e0, e⟩ := hrtImpl q' b2Impl n1.ne'
  have l1 := Real.log_lt_log univPiFinset (t3Impl.trans_le (y2 _ (Or.inr ⟨q', b1Impl, rfl⟩) e0))
  have n2Impl : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / (algebraMap (PadicAlgCl p) F) t) = 1 := oneIdentity_102 _ (by
    rw [← map_one ((A.H j).v a τ), eqOrNeMapZeroLt _ pairIdentity one_ne_zero, map_one, primrecSuccIdentity_8.1, b4Impl τ ltOfLeOfNeSubAddCancel univPiFinset t3Impl]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (valueNeZero_175 _ t1)] at v1
  have x1 := a4Impl τ ltOfLeOfNeSubAddCancel univPiFinset (t3Impl.trans_le y1Impl)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := fractionRingAlgebraMap ((algebraMap (PadicAlgCl p) F) t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [xEqMultiplicative _ (valueNeZero_175 w' g0Impl), xEqMultiplicative _ (valueNeZero_175 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end IoiCondition_2

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.BaseSubalgebraTermK -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section padicAlgCl_25
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
theorem SubmoduleMvPolynomialCondition.isOpenMemTarget {c : (PadicAlgCl p)} (h : SubmoduleMvPolynomialCondition c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : (PadicAlgCl p), min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → IntegralIdentityLogCondition c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [ite_eq_right Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [ite_eq_left rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.subIff_2 t t'.2, t, t'.1⟩

variable (A j) in
theorem ifNegNormPosIff (hc : A.c j ≠ 0) (h : IntegralIdentityLogCondition (A.c j) 0 ρ) (S : DualNumberInProof p (PadicAlgCl p) F D) (d : S.Dir)
    (h0 : S.finsuppStrictBound = (A.H j).v 0 ρ) (hw : NumberFieldCloseLogHeightSetupData A j 0 ρ o (S.w d)) : MeasureSubgroupEquivCondition S d := by
  obtain ⟨padicAlgCl_21, hValueNonneg_22, hst⟩ := A.dirInProof j
  simp only [ite_eq_right hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : SubmoduleMvPolynomialCondition (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : (PadicAlgCl p), t ≠ 0 → logLeNatAbs (S.w d ((algebraMap (PadicAlgCl p) F) t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : (PadicAlgCl p), ‖((primrecSucc (S.w d g) : ℤ) : (PadicAlgCl p))‖ ≠ ‖τ‖ → D g / g - (algebraMap (PadicAlgCl p) F) (padicAlgCl_21 * τ) ≠ 0 ∧
      Real.log (‖padicAlgCl_21‖ * max ‖((primrecSucc (S.w d g) : ℤ) : (PadicAlgCl p))‖ ‖τ‖) ≤ logLeNatAbs (S.w d (D g / g - (algebraMap (PadicAlgCl p) F) (padicAlgCl_21 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, n2Impl⟩ := polynomialGerm.aevalDistinct_19 _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, k1Impl, k2Impl, a1, a2⟩ := polynomialGerm.existsCoeffCondition_3 P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', matrixIdentity_41, b1Impl, b2Impl⟩ := polynomialGerm.existsCoeffCondition_3 Q (fun e => n2Impl (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        polynomialGerm.CoeffCondition_25 P t k ∧ polynomialGerm.CoeffCondition_25 Q t k' := by
      have l1 := min_le_left ε ε'
      have l2Impl := min_le_right ε ε'
      cases o
      · exact ⟨k2Impl, matrixIdentity_41, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, b2Impl t (by linarith) t2⟩⟩
      · exact ⟨k1Impl, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), b1Impl t t1 (by linarith)⟩⟩
    obtain ⟨r, tendstoGtAtTop, -, -, r1, r2⟩ := hd.isOpenMemTarget (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.subInProof_8 h.2.1 hg (n := (k : ℤ) - k') tendstoGtAtTop r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (polynomialGerm.logIdentity_123 (A.H j).tosubmoduleInProof_22 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((primrecSucc (S.w d g) : ℤ) : (PadicAlgCl p))‖ = ‖(((k : ℤ) - k' : ℤ) : (PadicAlgCl p))‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : subringInProof_10 (A.c j) 0 ρ o fun σ => D g / g - (algebraMap (PadicAlgCl p) F) (padicAlgCl_21 * τ) ≠ 0 ∧
        Real.log (‖padicAlgCl_21‖ * max ‖(((k : ℤ) - k' : ℤ) : (PadicAlgCl p))‖ ‖τ‖) ≤ logLeNatAbs ((A.H j).v 0 σ (D g / g - (algebraMap (PadicAlgCl p) F) (padicAlgCl_21 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos tendstoGtAtTop p0 e] at r1
        split at r1 <;> exact (lt_irrefl _ r1)
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log tendstoGtAtTop r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff tendstoGtAtTop s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 tendstoGtAtTop).1 (by linarith [t2.2]))⟩
      have zilberPinkConjectureEqToL := dom _ (r2 σ this.1 this.2).2
      exact polynomialGerm.algebraMapNeLog (A.H j).tosubmoduleInProof_22 padicAlgCl_21 hValueNonneg_22 hst σ s g hg P Q (hs 0 σ s) k k' zilberPinkConjectureEqToL.1 zilberPinkConjectureEqToL.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.denumerableIdentity h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - (algebraMap (PadicAlgCl p) F) (padicAlgCl_21 * τ) = x at *
    generalize Real.log (‖padicAlgCl_21‖ * max ‖(((k : ℤ) - k' : ℤ) : (PadicAlgCl p))‖ ‖τ‖) = L at *
    have smImpl : subringInProof_10 (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - logLeNatAbs (S.w d x)) / (|(primrecSucc (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, c3Impl⟩ := ((ev.depGt smImpl).depGt (hw x x0)).denumerableIdentity h
    have ofNatCond := (lt_div_iff₀ (by positivity)).1 c2
    have ofNatCond_2 := c1.2
    rw [c3Impl] at ofNatCond_2
    nlinarith [neg_abs_le (primrecSucc (S.w d x) : ℝ)]
  refine ⟨padicAlgCl_21, hValueNonneg_22, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : primrecSucc (S.w d g) = 0
    · rw [hm]
      simp
    have hMinpolyIdentity : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hMinpolyIdentity
    obtain ⟨hNeInProof, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNeInProof hle
    have e1 : ((primrecSucc (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hmkImpl : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    rw [e1, polynomialGerm.iffValuationNeZeroIff S d
      ((octic_map_nonzero (algebraMap (PadicAlgCl p) F)).2 hmkImpl) hNeInProof, hconst _ hmkImpl, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hAlgebraMapNeRoot_2 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (octic_map_nonzero _).2 hκ'
    have hIsFractionRingIdentity : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / padicAlgCl_21‖ := by
      by_contra hNeInProof
      obtain ⟨hx, hle⟩ := hbound g hg (κ / padicAlgCl_21) hNeInProof
      rw [mul_div_cancel₀ _ hValueNonneg_22] at hx hle
      have hle' : S.finsuppStrictBound (algebraMap (PadicAlgCl p) F κ) ≤
          S.finsuppStrictBound (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [polynomialGerm.iffValuationNeZeroIff S d hAlgebraMapNeRoot_2 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖padicAlgCl_21‖ * ‖κ / padicAlgCl_21‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hMinpolyIdentity : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hIsFractionRingIdentity
      exact div_ne_zero hκ' hValueNonneg_22 hIsFractionRingIdentity
    have hmkImpl : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    have hnorm : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21‖ = ‖κ‖ := by
      rw [norm_mul, hIsFractionRingIdentity, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
    have e1 : ((primrecSucc (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21)
        ≠ 0 := (octic_map_nonzero _).2 hmkImpl
    rw [e1]
    apply le_antisymm
    · rw [polynomialGerm.iffValuationNeZeroIff S d hm0 hAlgebraMapNeRoot_2, hconst _ hmkImpl, hconst _ hκ', hnorm]
    · rw [polynomialGerm.iffValuationNeZeroIff S d hAlgebraMapNeRoot_2 hm0, hconst _ hmkImpl, hconst _ hκ', hnorm]
end padicAlgCl_25

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.FalseNeTrueSide -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section CharZeroIsAlgClosedCondition_9
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  (Q : TendstoFinsetSumCondition (A.c j))
def hubImpl (x : Q.V) : DualNumberDirTopPortData A j x.1.1 x.1.2 (comapEqValuation Q.Z x.1.2) :=
  (starAddBound A j x.2.2.2.1 _ (Q.normLtSubalgebra x) fun _ _ h => by rw [comapEqValuation, comapEqValuation, triTransLtEq h]).some
abbrev MvPolynomialIsHomogeneousCondition_2 : Type := Σ x : Q.V, (hubImpl Q x).S.Dir
def mvPolynomialInProof_6 (e e' : MvPolynomialIsHomogeneousCondition_2 Q) : Prop := e.2 = (hubImpl Q e.1).top ∧ Q.IdealSpanCardCondition e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (hubImpl Q e'.1).totalDegreeIffEval e.1.1.1

theorem topInProof_53 (x : Q.V) : SubmoduleMvPolynomialCondition (A.c j) x.1.1 x.1.2 true ∧
    NumberFieldCloseLogHeightSetupData A j x.1.1 x.1.2 true ((hubImpl Q x).S.w (hubImpl Q x).top) := by
  have h := ((hubImpl Q x).side (hubImpl Q x).top).1
  rw [(hubImpl Q x).hTopEqA] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem allSideEq (x : Q.V) (d : (hubImpl Q x).S.Dir) (hd : d ≠ (hubImpl Q x).top) :
    comapEqValuation Q.Z x.1.2 ((hubImpl Q x).isMaximalIffAlgebraMap d) = (hubImpl Q x).isMaximalIffAlgebraMap d ∧ SubmoduleMvPolynomialCondition (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2 false ∧
    NumberFieldCloseLogHeightSetupData A j ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2 false ((hubImpl Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (hubImpl Q x).all d hd
  have e := ((hubImpl Q x).hTopDistinct _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.normLtSubalgebra x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((hubImpl Q x).side d).1⟩
  rw [ite_eq_right Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem topDistinct_8 {e e' : MvPolynomialIsHomogeneousCondition_2 Q} (h : mvPolynomialInProof_6 Q e e') : e'.2 ≠ (hubImpl Q e'.1).top ∧ (hubImpl Q e'.1).isMaximalIffAlgebraMap e'.2 = e.1.1.1 := by
  have := (hubImpl Q e'.1).hTopDistinct _ h.2.2.1
  rw [Q.unfoldIdealInclusionEq e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem topDistinct_10 (x : Q.V) (h : x.1.1 = 0) :
    (hubImpl Q x).totalDegreeIffEval 0 ≠ (hubImpl Q x).top ∧ (hubImpl Q x).isMaximalIffAlgebraMap ((hubImpl Q x).totalDegreeIffEval 0) = 0 := by
  have hm : (0 : (PadicAlgCl p)) ∈ Q.Z ∩ rangeLeStar 0 x.1.2 := ⟨Q.zero, bMembership_7 x.2.2.2.1.2.1⟩
  have := (hubImpl Q x).hTopDistinct 0 (by simp [h])
  rwa [comapEqValuation, ite_eq_left ⟨0, hm⟩, selEqZero hm] at this

theorem tendstoGtAtTop_3 (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (hubImpl Q x).S.Dir) (hd : (hubImpl Q x).isMaximalIffAlgebraMap d = 0) :
    MeasureSubgroupEquivCondition (hubImpl Q x).S d ∧ A.drop (j, (hubImpl Q x).isMaximalIffAlgebraMap d) ((hubImpl Q x).S.w d) ≤ 0 := by
  refine ⟨ifNegNormPosIff A j hc (h ▸ x.2.2.2.1) _ d (by rw [(hubImpl Q x).finsuppStrictBound, h]) (hd ▸ ((hubImpl Q x).side d).1), ?_⟩
  by_cases e : d = (hubImpl Q x).top
  · subst e
    rw [(hubImpl Q x).hTopEqA]
    exact (dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2).2.2.2 rfl
  · exact (dropBound_2 A j (allSideEq Q x d e).2.1 (allSideEq Q x d e).2.2).2.2.1 hc hd

theorem existsMvPolynomialTop (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', mvPolynomialInProof_6 Q ⟨x, (hubImpl Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 _ h
  obtain ⟨y, e, hy⟩ := Q.normIdentity_37 x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (hubImpl Q y).totalDegreeIffEval x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem addBound_34 (base : Set F) (T : A.I × (PadicAlgCl p) → Set F) (T' : (PadicAlgCl p) → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (hZImpl : ∀ a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → SubmoduleMvPolynomialCondition (A.c j) a ρ true →
      NumberFieldCloseLogHeightSetupData A j a ρ true w → Q.IdealSpanCardCondition ρ σ → SrcSubMembershipConstSrcData (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → subalgebraInProof (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.PlacePrimrecSuccCondition_2 (T' a) (j, a) w') : Nonempty (cardCharZero A base T j) := by
  obtain ⟨matrixInProof_30, t0, matrixInProof_26, submoduleInProof_36⟩ := Q.top
  obtain ⟨xl, analyticAtInProof, ln, lieSubalgebraLieSpan⟩ := Q.low
  have mono : ∀ {a w w'}, SrcSubMembershipConstSrcData (T' a) w w' → SrcSubMembershipConstSrcData (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have hFalseNeTrue : ∀ {a w}, A.PlacePrimrecSuccCondition_2 (T' a) (j, a) w → A.PlacePrimrecSuccCondition_2 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have depInProof_51 : ∀ e e', mvPolynomialInProof_6 Q e e' → (hubImpl Q e.1).isMaximalIffAlgebraMap e.2 = (hubImpl Q e'.1).isMaximalIffAlgebraMap e'.2 ∧
      SrcSubMembershipConstSrcData (T (j, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2)) ((hubImpl Q e.1).S.w e.2) ((hubImpl Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (hubImpl Q x).top := h.1
    obtain ⟨h1, h2⟩ := topDistinct_8 Q h
    have h3 := (allSideEq Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(hubImpl Q x).hTopEqA]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (topInProof_53 Q x).1 (topInProof_53 Q x).2 h.2.1)⟩
  have zModMatrix_6 : ∀ e e', mvPolynomialInProof_6 Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.mvPolynomialEqZero_3 _ (by simpa [h0] using h.2.2.1)
  have logLeLogHeight : ∀ a ∈ Q.Z, subalgebraInProof (A.c j) a → ∃ e : MvPolynomialIsHomogeneousCondition_2 Q, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2 = a ∧
      A.PlacePrimrecSuccCondition_2 (T' a) (j, a) ((hubImpl Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨g0Impl, h0, -⟩ := Q.factorialBound
    obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 0 ⟨g0Impl, h0, by simpa using (Q.idealMembership g0Impl h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.normIdentity_37 ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (hubImpl Q x).hTopDistinct a hx
    have hm : a ∈ Q.Z ∩ cbImpl a 0 := ⟨ha, bMembership_9 _ _⟩
    have h3 : comapEqValuation Q.Z x.1.2 a = a := by
      rw [comapEqValuation, Q.idealInclusion ha hn, ite_eq_left ⟨a, hm⟩]
      simpa [cbImpl, sub_eq_zero] using (selMemS ⟨a, hm⟩).2
    have h4 := (allSideEq Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (hubImpl Q x).totalDegreeIffEval a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.idealMembership g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.adjoinIntegralClosure
    S := fun x => (hubImpl Q x).S
    src := fun e => (j, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2)
    mvPolynomialEqLam := ?_
    Edge := fun e e' => mvPolynomialInProof_6 Q e e' ∨ mvPolynomialInProof_6 Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨matrixInProof_30, (hubImpl Q matrixInProof_30).top⟩
      | false => ⟨xl, (hubImpl Q xl).totalDegreeIffEval 0⟩
    hSrcIdentity := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (hubImpl Q x).top
    toFunInvFun := fun x b => if b then (hubImpl Q x).top else (hubImpl Q x).totalDegreeIffEval 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    hNeInProof_4 := ?_
    subCard := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (hubImpl Q x).top
    · subst e
      have h := dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2
      refine ⟨?_, ((hubImpl Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(hubImpl Q x).hTopEqA]
      exacts [h.1, h.2.1]
    · have h := dropBound_2 A j (allSideEq Q x d e).2.1 (allSideEq Q x d e).2.2
      exact ⟨h.1, ((hubImpl Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (depInProof_51 e e' h).1, (depInProof_51 e e' h).2⟩
    · exact ⟨Prod.ext rfl (depInProof_51 e' e h).1.symm, (depInProof_51 e' e h).1 ▸ lenInProof_7 (depInProof_51 e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (topDistinct_10 Q xl analyticAtInProof).2
    · exact Prod.ext rfl ((hubImpl Q matrixInProof_30).hTopEqA.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (allSideEq Q xl _ (topDistinct_10 Q xl analyticAtInProof).1).2
      rw [(topDistinct_10 Q xl analyticAtInProof).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (maxLtOfLtOfLe_2 A j hw) ln)
    · have h := topInProof_53 Q matrixInProof_30
      exact lenInProof_7 (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (maxLtOfLtOfLe_2 A j hw) (t0 ▸ h.1) (t0 ▸ h.2) matrixInProof_26))
  · rintro ⟨x, d⟩
    by_cases e : d = (hubImpl Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := existsMvPolynomialTop Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := submoduleInProof_36 x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, s3Impl⟩ := allSideEq Q x d e
    obtain ⟨a1, a2⟩ := (hubImpl Q x).all d e
    by_cases hNeInProof : (Q.Z ∩ rangeLeStar ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (baseInProof_18 A j base s2 s3Impl fun a ha => ?_)))
      have hi := subalgebraInProof_157 x.2.2.2.1 a1 (fun h => hNeInProof ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => hNeInProof ⟨a, hZImpl a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [comapEqValuation, ite_eq_left hNeInProof] at s1
    have hz : (hubImpl Q x).isMaximalIffAlgebraMap d ∈ Q.Z := s1 ▸ (selMemS hNeInProof).1
    have inner : ¬ subalgebraInProof (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : MvPolynomialIsHomogeneousCondition_2 Q) = ⟨xl, (hubImpl Q xl).totalDegreeIffEval 0⟩ := by
      intro hi hg
      have b0Impl : (hubImpl Q x).isMaximalIffAlgebraMap d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.mvPolynomialEqZero_3 x (by simpa [b0Impl] using a1)
      obtain rfl := lieSubalgebraLieSpan x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [b0Impl] at a2
      exact ⟨fun h => hi ⟨by simp [b0Impl], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.finitePlaceEqFinrank _ hb
      by_cases hc : ‖A.c j‖ < max ‖(hubImpl Q x).isMaximalIffAlgebraMap d‖ ‖g‖
      · rw [Q.idealInclusion hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.idealMembership g hg).1, (Q.idealMembership g hg).2, hc⟩, s1⟩, (hubImpl Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.idealMembership g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : subalgebraInProof (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d)
      · exact Or.inr (Or.inr (Or.inr (hFalseNeTrue (hE _ hz _ _ s2 s3Impl hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := existsMvPolynomialTop Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := submoduleInProof_36 x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := tendstoGtAtTop_3 Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (hubImpl Q e.1).hTopEqA, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, zModMatrix_6 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := tendstoGtAtTop_3 Q hc.1 e.1 (zModMatrix_6 e' e h hc.2) e.2 ((topDistinct_8 Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, zModMatrix_6 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := tendstoGtAtTop_3 Q (hb rfl) xl analyticAtInProof _ (topDistinct_10 Q xl analyticAtInProof).2
      rw [(topDistinct_10 Q xl analyticAtInProof).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, analyticAtInProof⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := tendstoGtAtTop_3 Q hc matrixInProof_30 t0 _ ((hubImpl Q matrixInProof_30).hTopEqA.trans t0)
        rw [(hubImpl Q matrixInProof_30).hTopEqA.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(hubImpl Q x).hTopEqA]
    exact (dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := primrecSuccBound_3 _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := logLeLogHeight a (hZImpl a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := logLeLogHeight a (hZImpl a hi h) hi
    exact ⟨e, Prod.ext rfl h1, hFalseNeTrue h2⟩

theorem baseInProof_13 (A : GenIndexLocRedData l D) (base : Set F) (T : A.I × (PadicAlgCl p) → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (cardCharZero A base T j) := by
  choose R hR hR' using fun a => existsSubalgebra_5 A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have hZImpl := (subalgebraDistinct_4 A j base hb).insert 0
  obtain ⟨G, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := normIdentity_44 (A.c j) (A.H j).thin _
    ((hZImpl.biUnion fun a _ => hR a).union (hZImpl.image2 (· - ·) hZImpl))
  have ok : ∀ z ∈ insert 0 {a | subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}, subalgebraInProof (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine addBound_34 ⟨_, G, hZImpl, Set.mem_insert _ _, ok, g1, g2, continuousLinearMapInProof, fun z hz z' hz' hNeInProof => subgroupInProof_2 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 hNeInProof) ((triImpl z 0 z').trans_lt (max_lt
      (by simpa using valuationLtOne_8 (ok z hz)) (by simpa using valuationLtOne_8 (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [ite_eq_right Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := subgroupInProof_2 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [ite_eq_right Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := subgroupInProof_2 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end CharZeroIsAlgClosedCondition_9

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.InlInr -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

theorem baseInProof_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (_hF : PairSpaceCondition D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (cardCharZero A base T j) :=
  baseInProof_13 A base T hb hT j

section MaxCandidateOrderCondition
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev IsRelPrimeEncardCondition (P : ∀ j : J, cardCharZero A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def submoduleInProof_152 (P : ∀ j : J, cardCharZero A base T j) : IsRelPrimeEncardCondition P → DualNumberInProof p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev etaleCoordinates_4 (P : ∀ j : J, cardCharZero A base T j) : Type := Σ v : IsRelPrimeEncardCondition P, (submoduleInProof_152 P v).Dir

def varAtlas (P : ∀ j : J, cardCharZero A base T j) (e : Σ x, (A.S x).Dir) : etaleCoordinates_4 P := ⟨Sum.inl e.1, e.2⟩

def supIdentity (P : ∀ j : J, cardCharZero A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : etaleCoordinates_4 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def etaleCoordinatesPadicAlgCl (P : ∀ j : J, cardCharZero A base T j) : etaleCoordinates_4 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.polynomialInProof ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def EdgeSupIdentityCondition (P : ∀ j : J, cardCharZero A base T j) (e e' : etaleCoordinates_4 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = supIdentity P j a ∧ e' = supIdentity P j b) ∨
  ∃ j x b, A.polynomialInProof x = (j.1, b) ∧ ((e = varAtlas P x ∧ e' = supIdentity P j ((P j).port b)) ∨
    (e = supIdentity P j ((P j).port b) ∧ e' = varAtlas P x))

def inlInr_111 (P : ∀ j : J, cardCharZero A base T j) : IsRelPrimeEncardCondition P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def submoduleDir (P : ∀ j : J, cardCharZero A base T j) : ∀ v : IsRelPrimeEncardCondition P, Bool → (submoduleInProof_152 P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).toFunInvFun y.2 b

def elimBound_12 (P : ∀ j : J, cardCharZero A base T j) : ∀ v : IsRelPrimeEncardCondition P, (submoduleInProof_152 P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def inlInr_144 (P : ∀ j : J, cardCharZero A base T j) (N : ℕ) : IsRelPrimeEncardCondition P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem linearIndependentIdentity (P : ∀ j : J, cardCharZero A base T j) (hJImpl : J.Finite)
    (logInProof_154 : ∀ e : Σ x, (A.S x).Dir, A.SubmoduleMatrixCondition_3 ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.polynomialInProof e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.polynomialInProof e).1 ≠ 0 → MeasureSubgroupEquivCondition (A.S e.1) e.2)
    (transcendentalAlgebraMap_9 : ∀ e : Σ x, (A.S x).Dir, (A.polynomialInProof e).1 ∉ J →
      A.HyperbolicNumberFieldCondition base ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2))
    (hLamEqZero : ∀ j, A.c j ≠ 0 → j ∈ J)
    (hmarkImpl : ∀ j a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) → j ∈ J)
    (hzeroImpl : ∀ g h, D (g / h) ≠ 0 → ∃ i a, subalgebraInProof (A.c i) a ∧ 0 < primrecSucc ((A.H i).u a (g / h)) ∧
      (primrecSucc ((A.H i).u a g) ≠ 0 ∨ primrecSucc ((A.H i).u a h) ≠ 0)) :
    Nonempty (InjInjectiveCatData A base T) := by
  classical
  have := A.finite
  have : Finite J := hJImpl.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', EdgeSupIdentityCondition P e e' → EdgeSupIdentityCondition P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : IsRelPrimeEncardCondition P → IsRelPrimeEncardCondition P → Prop := fun y z => ∃ d d', EdgeSupIdentityCondition P ⟨y, d⟩ ⟨z, d'⟩
  have hPort : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hPort _ _ hbc)).trans ih
  have hpiece : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : IsRelPrimeEncardCondition P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have hDirIdentity : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.polynomialInProof x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hEvalIdentity_14 : ∀ e : Σ x, (A.S x).Dir, A.c (A.polynomialInProof e).1 = 0 → (A.polynomialInProof e).2 = true := by
    intro e he
    by_contra hNeInProof
    exact (A.germ e).1.1 (by simpa using hNeInProof) he
  have hRelationEqBy : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : IsRelPrimeEncardCondition P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', hdd⟩
    by_cases hi : (A.polynomialInProof ⟨y, d⟩).1 ∈ J
    · have h1 := hDirIdentity ⟨y, d⟩ ⟨_, hi⟩ (A.polynomialInProof ⟨y, d⟩).2 rfl
      have h2 := hDirIdentity ⟨y', d'⟩ ⟨_, hi⟩ (A.polynomialInProof ⟨y', d'⟩).2 (Prod.ext hdd.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((hpiece _ _ _).trans (Relation.ReflTransGen.single (hPort _ _ h2)))
    · have hc : A.c (A.polynomialInProof ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (hLamEqZero _ h)
      have hc' : A.c (A.polynomialInProof ⟨y', d'⟩).1 = 0 := by rw [← hdd]; exact hc
      have he : A.polynomialInProof ⟨y, d⟩ = A.polynomialInProof ⟨y', d'⟩ := Prod.ext hdd (by rw [hEvalIdentity_14 _ hc, hEvalIdentity_14 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : IsRelPrimeEncardCondition P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact hRelationEqBy x
    · obtain ⟨e, he⟩ := A.gEqInl j.1 true (fun h => by cases h)
      exact (hRelationEqBy e.1).trans ((Relation.ReflTransGen.single (hDirIdentity e j true he)).trans (hpiece _ _ _))
  refine ⟨{
    V := IsRelPrimeEncardCondition P
    finite := inferInstance
    root := Sum.inl A.root
    S := submoduleInProof_152 P
    src := etaleCoordinatesPadicAlgCl P
    mvPolynomialEqLam := ?mvPolynomialEqLam
    Edge := EdgeSupIdentityCondition P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := inlInr_111 P
    up := elimBound_12 P
    toFunInvFun := submoduleDir P
    height := inlInr_144 P N
    side := ?side
    subCard := ?subCard
    full := ?full
    marks := ?marks }⟩
  case mvPolynomialEqLam =>
    rintro ⟨x | y, d⟩
    · exact ⟨(logInProof_154 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (logInProof_154 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).mvPolynomialEqLam ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.polynomialInProof ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨supIdentity P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.polynomialInProof ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.polynomialInProof ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (transcendentalAlgebraMap_9 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', heImpl⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨supIdentity P j e', Or.inl ⟨j, ⟨y, d⟩, e', heImpl, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.gEqInl j.1 b hb
        refine Or.inl ⟨varAtlas P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show supIdentity P j ⟨y, d⟩ = supIdentity P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : etaleCoordinatesPadicAlgCl P (varAtlas P x) = (j.1, 0) := by
        show ((A.polynomialInProof x).1, 0) = _
        rw [hx]
      have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : etaleCoordinatesPadicAlgCl P (varAtlas P x) = (j.1, 0) := by
        show ((A.polynomialInProof x).1, 0) = _
        rw [hx]
      have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact lenInProof_7 ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).hNeInProof_4 b hg.1 with ⟨hnc, hupImpl⟩ | ⟨hc, hcoImpl, -, -, -⟩
      · exact Or.inl ⟨hnc, hupImpl, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.polynomialInProof x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (logInProof_154 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, hcoImpl, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).hNeInProof_4 b hg.1 with ⟨hnc, hupImpl⟩ | ⟨-, hcoImpl, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, hupImpl⟩)
      · have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
        refine Or.inr (Or.inr ⟨hcoImpl, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case subCard =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).subCard y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, aMemB⟩ := hzeroImpl g h hD
    have hi : i ∈ J := hmarkImpl i a ha (aMemB.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := hmarkImpl i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨supIdentity P ⟨i, hi⟩ e, hs, hE⟩

end MaxCandidateOrderCondition

theorem baseSubalgebra_2 : OverBaseCondition := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (cardCharZero A base T j) := fun j => baseInProof_19 A hF base T hb hT j
  refine linearIndependentIdentity (J := J) (fun j => Classical.choice (hP j)) (subalgebraDistinct_5 A base hb)
    (fun e => dropIdentity A _ _ _ (A.germ e).1) (fun e hc => polynomialGerm A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => subalgebraLtPrimrecSucc A hF g h hD)
  intro e he
  have hc : A.c (A.polynomialInProof e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, subalgebraInProof (A.c (A.polynomialInProof e).1) a → ∀ g ∈ base, primrecSucc ((A.H (A.polynomialInProof e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.polynomialInProof e).2 = true := by
    by_contra hNeInProof
    exact hg.1 (by simpa using hNeInProof) hc
  rw [hb'] at hg
  exact baseInProof_17 A base _ hc hz _ hg

end baseSubalgebra

theorem baseSubalgebra : OverBaseCondition := by
  exact baseSubalgebra.baseSubalgebra_2

end Arithmetic.PadicValuationGraphs
end
end
