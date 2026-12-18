import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR04

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicResidueFields.PadicAlgClBase -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
namespace padicAlgCl_5

theorem valueNonneg_374 {γ : Γ} (h : 1 < γ) : 0 ≤ logLeNatAbs γ := by
  have h0 : γ ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 := not_le.2 h
  rw [multiplicativeIdentity γ h0, ackMembershipEqExp, iffWithZeroCoeLeCoe] at h1
  push Not at h1
  exact h1.1

theorem oneBound_322 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DualNumberInProof 2 (PadicAlgCl 2) F D) (d : S.Dir) {g : F}
    (h : S.finsuppStrictBound g ≤ 1) (ho : primrecSucc (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases g0Impl : g = 0
  · simp [g0Impl]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  have hx0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  rw [multiplicativeIff hx0 one_ne_zero] at h
  rw [multiplicativeIff hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.hPrimrecSuccEqZero g] at h'⟩

theorem ltTrichotomyInlLe {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DualNumberInProof 2 (PadicAlgCl 2) F D) {t : F}
    (hspImpl : ¬ ArithmeticActionCondition S t) : (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.finsuppStrictBound t) 1 with h | h | h
  · exact Or.inl fun d => (oneStrictBound_2 S d h).le
  · have hc : ∃ c : PadicAlgCl 2, S.finsuppStrictBound (t - algebraMap (PadicAlgCl 2) F c) < 1 := by
      by_contra hn
      push Not at hn
      exact hspImpl ⟨h, fun c => not_lt.2 (hn c)⟩
    obtain ⟨c, hc⟩ := hc
    left
    intro d
    have hc1 : S.finsuppStrictBound (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.finsuppStrictBound.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (oneStrictBound_2 S d hc).le (oneBound_322 S d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using ltOfNotGeNotGeLt S d (show S.finsuppStrictBound 1 < S.finsuppStrictBound t by simpa using h)

theorem primrecSuccIdentity_63 {F : Type} [Field F] (w : Valuation F Γ) {s t : F} (hs : s ≠ 0)
    (ht : t ≠ 0) (k : ℕ) : primrecSucc (w (s * t ^ (-(k : ℤ)))) = primrecSucc (w s) - k * primrecSucc (w t) := by
  have e1 := multiplicativeIdentity (w s) ((Valuation.ne_zero_iff w).2 hs)
  have e2 := multiplicativeIdentity (w t) ((Valuation.ne_zero_iff w).2 ht)
  rw [map_mul, map_zpow₀, e1, e2, powEqMul_98, mulEqAdd_5]
  simp only [primrecSuccIdentity_3]
  ring

theorem valueEqZero_1321 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (hnn : ∀ d, 0 ≤ f d) (d : α) : f d = 0 :=
  le_antisymm (hsum ▸ single_le_finsum d hfin hnn) (hnn d)

theorem primrecSuccBound_19 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {u : Valuation F Γ}
    (hu : PlaceImpl (PadicAlgCl 2) u) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) {k : ℕ}
    (h : u s ≤ u t ^ k) : k * primrecSucc (u t) ≤ primrecSucc (u s) := by
  rw [multiplicativeIdentity (u s) ((Valuation.ne_zero_iff _).2 hs), multiplicativeIdentity (u t) ((Valuation.ne_zero_iff _).2 ht),
    hu.1, hu.1, ← zpow_natCast, powEqMul_98, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨-, h⟩
  · simp at h
  · exact h

theorem lenEqLam {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : (N.S x).w d t ≤ 1) :
    ∃ len : ℝ, 0 < len ∧
      lam (N.S e'.1) s t k = lam (N.S x) s t k - len * primrecSucc ((N.S x).w d s) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, hs2Impl, -⟩ := hg s (hT _).1
  obtain ⟨-, -, addBound_7⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have ex : logLeNatAbs ((N.S x).finsuppStrictBound t) ≤ 0 := by rw [← (N.S x).size d t]; exact valueNonpos_15 h1
  have eyImpl : logLeNatAbs ((N.S e'.1).finsuppStrictBound t) ≤ 0 := by
    rw [← (N.S e'.1).size e'.2 t]; exact valueNonpos_15 (addBound_7.1 h1)
  have mvPolynomialSubring : logLeNatAbs ((N.S e'.1).finsuppStrictBound s) = logLeNatAbs ((N.S x).finsuppStrictBound s) - len * primrecSucc ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact hs2Impl
  unfold lam
  rw [max_eq_left ex, max_eq_left eyImpl, mvPolynomialSubring]
  ring

theorem lenEqLam_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : 1 < (N.S x).w d t) :
    ∃ len : ℝ, 0 < len ∧ lam (N.S e'.1) s t k =
      lam (N.S x) s t k - len * (primrecSucc ((N.S x).w d s) - k * primrecSucc ((N.S x).w d t)) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, hs2Impl, -⟩ := hg s (hT _).1
  obtain ⟨-, ht2Impl, addBound_7⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have h1Impl : 1 < (N.S e'.1).w e'.2 t := lt_of_not_ge fun h => not_le.2 h1 (addBound_7.2 h)
  have ex : 0 ≤ logLeNatAbs ((N.S x).finsuppStrictBound t) := by
    rw [← (N.S x).size d t]; exact valueNonneg_374 h1
  have eyImpl : 0 ≤ logLeNatAbs ((N.S e'.1).finsuppStrictBound t) := by
    rw [← (N.S e'.1).size e'.2 t]; exact valueNonneg_374 h1Impl
  have mvPolynomialSubring : logLeNatAbs ((N.S e'.1).finsuppStrictBound s) = logLeNatAbs ((N.S x).finsuppStrictBound s) - len * primrecSucc ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact hs2Impl
  have etaleLam : logLeNatAbs ((N.S e'.1).finsuppStrictBound t) = logLeNatAbs ((N.S x).finsuppStrictBound t) - len * primrecSucc ((N.S x).w d t) := by
    rw [← (N.S e'.1).size e'.2 t, ← (N.S x).size d t]; exact ht2Impl
  unfold lam
  rw [max_eq_right ex, max_eq_right eyImpl, mvPolynomialSubring, etaleLam]
  ring

theorem lamIdentity_120 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) (s t : F) (k : ℕ)
    (hs0 : s ≠ 0) (ht0Impl : t ≠ 0) (hsbImpl : s ∈ base) (htbImpl : t ∈ base)
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) (hSMemPadicAlgCl : s ∈ placeMax (PadicAlgCl 2) t k) (x : N.V)
    (hmax : ∀ y, lam (N.S y) s t k ≤ lam (N.S x) s t k) (hspImpl : ¬ ArithmeticActionCondition (N.S x) t) :
    ∀ d y d', N.Edge ⟨x, d⟩ ⟨y, d'⟩ → lam (N.S y) s t k = lam (N.S x) s t k := by
  intro d y d' he
  have hplImpl : ∀ (i : A.I) (a : PadicAlgCl 2), subalgebraInProof (A.c i) a → PlaceImpl (PadicAlgCl 2) ((A.H i).u a) :=
    fun i a h => ((A.H i).place a h).1
  rcases ltTrichotomyInlLe (N.S x) hspImpl with h1 | h1
  · have hnn : ∀ d0, 0 ≤ primrecSucc ((N.S x).w d0 s) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', heImpl⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · obtain ⟨len, hlen, hl⟩ := lenEqLam N hT heImpl (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push Not at hneg
        have hFderivEqBy : ((primrecSucc ((N.S x).w d0 s) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
        linarith [mul_neg_of_pos_of_neg hlen hFderivEqBy]
      · exact hw s fun b hb => (dEqOne (hplImpl _ b (hP b hb).1) hs0 ((hP b hb).2 s hsbImpl)).le
      · have hu := hplImpl _ _ hIn
        obtain ⟨heightOneSpectrum_6, -, -⟩ := hT' s (hT _).1
        obtain ⟨-, hut, -⟩ := hT' t (hT _).2.1
        have hus := hSMemPadicAlgCl _ hu
        rw [max_eq_left (hut (h1 d0)), one_pow] at hus
        have hPrimrecSuccIdentity_46 : primrecSucc ((N.S x).w d0 s) = _ := heightOneSpectrum_6
        rw [hPrimrecSuccIdentity_46]
        exact (maximalIdealIff_4 _ (hu.1 s)).1 hus
    have h0 := valueEqZero_1321 _ ((N.S x).fin s) ((N.S x).sum s) hnn d
    obtain ⟨len, -, hl⟩ := lenEqLam N hT he (h1 d)
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at hl
    exact hl
  · have hf : ∀ w : Valuation F Γ, primrecSucc (w (s * t ^ (-(k : ℤ)))) = primrecSucc (w s) - k * primrecSucc (w t) :=
      fun w => primrecSuccIdentity_63 w hs0 ht0Impl k
    have hnn : ∀ d0, 0 ≤ primrecSucc ((N.S x).w d0 (s * t ^ (-(k : ℤ)))) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', heImpl⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · rw [hf]
        obtain ⟨len, hlen, hl⟩ := lenEqLam_2 N hT heImpl (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push Not at hneg
        have hFderivEqBy : ((primrecSucc ((N.S x).w d0 s) - k * primrecSucc ((N.S x).w d0 t) : ℤ) : ℝ) < 0 := by
          exact_mod_cast hneg
        push_cast at hFderivEqBy
        linarith [mul_neg_of_pos_of_neg hlen hFderivEqBy]
      · refine hw _ fun b hb => ?_
        have hu := hplImpl _ b (hP b hb).1
        rw [map_mul, map_zpow₀, dEqOne hu hs0 ((hP b hb).2 s hsbImpl),
          dEqOne hu ht0Impl ((hP b hb).2 t htbImpl)]
        simp
      · have hu := hplImpl _ _ hIn
        obtain ⟨heightOneSpectrum_6, -, -⟩ := hT' s (hT _).1
        obtain ⟨hSubmoduleGtSubmoduleCard, -, -⟩ := hT' t (hT _).2.1
        obtain ⟨hPrimrecSuccIdentity, -, -⟩ := hT' (t - 1) (hT _).2.2
        have hPrimrecSuccIdentity_46 : primrecSucc ((N.S x).w d0 s) = _ := heightOneSpectrum_6
        have hPrimrecSuccIdentity_52 : primrecSucc ((N.S x).w d0 t) = _ := hSubmoduleGtSubmoduleCard
        have hInlLogIdentity : primrecSucc ((N.S x).w d0 (t - 1)) = _ := hPrimrecSuccIdentity
        have ht1Impl : 1 ≤ (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 t := by
          by_contra hlt
          push Not at hlt
          have e1 : (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 (t - 1) = 1 := by
            rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
          have e2 : (N.S x).w d0 (t - 1) = (N.S x).w d0 t :=
            Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact h1 d0)
          refine hlt.ne (dEqOne hu ht0Impl ?_)
          rw [← hPrimrecSuccIdentity_52, ← e2, hInlLogIdentity, e1, ackMembershipEqExp, primrecSuccIdentity_3]
        rw [hf, hPrimrecSuccIdentity_46, hPrimrecSuccIdentity_52]
        have hus := hSMemPadicAlgCl _ hu
        rw [max_eq_right ht1Impl] at hus
        linarith [primrecSuccBound_19 hu hs0 ht0Impl hus]
    have h0 := valueEqZero_1321 _ ((N.S x).fin _) ((N.S x).sum _) hnn d
    rw [hf] at h0
    obtain ⟨len, -, hl⟩ := lenEqLam_2 N hT he (h1 d)
    have h0Impl : ((primrecSucc ((N.S x).w d s) : ℝ) - k * primrecSucc ((N.S x).w d t)) = 0 := by exact_mod_cast h0
    rw [h0Impl, mul_zero, sub_zero] at hl
    exact hl

theorem relationReflTransGen_6 {V : Type} (R : V → V → Prop) (hsymm : ∀ x y, R x y → R y x)
    {a b : V} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih

theorem existsHaveIOfFinite {V : Type} [Finite V] (R : V → V → Prop) (root : V)
    (hsymm : ∀ x y, R x y → R y x) (hconn : ∀ x, Relation.ReflTransGen R root x) (f : V → ℝ)
    (G : V → Prop) (hG : ∃ x, G x)
    (hstepImpl : ∀ x, (∀ y, f y ≤ f x) → ¬ G x → ∀ y, R x y → f y = f x) :
    ∃ x, G x ∧ ∀ y, f y ≤ f x := by
  classical
  obtain ⟨x0, hx0⟩ := hG
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, f y ≤ f m := by
    let := Fintype.ofFinite V
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ f ⟨x0, Finset.mem_univ _⟩
    exact ⟨m, fun y => hm y (Finset.mem_univ _)⟩
  by_contra hno
  have key : ∀ x, (∀ y, f y ≤ f x) → ¬ G x := fun x hx hg => hno ⟨x, hg, hx⟩
  have hTendstoEqProdMkNhds : Relation.ReflTransGen R m x0 :=
    (relationReflTransGen_6 R hsymm (hconn m)).trans (hconn x0)
  have hallImpl : ∀ z, Relation.ReflTransGen R m z → ∀ y, f y ≤ f z := by
    intro z hz
    induction hz with
    | refl => exact hm
    | tail _ hbc ih =>
      intro y
      rw [hstepImpl _ ih (key _ ih) _ hbc]
      exact ih y
  exact key x0 (hallImpl x0 hTendstoEqProdMkNhds) hx0

theorem padicAlgClIdentity_11 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
  have h := PadicAlgCl.norm_extends (p := 2) ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  rw [show (2 : PadicAlgCl 2) = ((2 : ℕ) : PadicAlgCl 2) by norm_num, h]
  norm_num

end padicAlgCl_5

namespace padicAlgCl_5

theorem baseAlgebraMap (hSp : ForAllDataTranscendentalCondition) (hN : OverBaseCondition) (hSqImpl : LevelSeven.SubmoduleConditionDetCondition) {F : Type} [Field F]
    [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F}
    (A : GenIndexLocRedData l D) (hA : A.AtTopMeasureCondition) (hF : PairSpaceCondition D) (hC : IsCurveFunctionField (PadicAlgCl 2) F) : SubringOrderExponentTestData D := by
  classical
  intro base algebraMapIff hb ht
  let ι := algebraMap (PadicAlgCl 2) F
  let Q : Set F := (fun q : F × F => q.1 / q.2) '' (base ×ˢ base)
  have hQ : Q.Finite := (hb.prod hb).image _
  let E : F → Finset (ℕ × F) := fun t =>
    if h : Transcendental (PadicAlgCl 2) t then (existsValuationPadicAlgCl hC t h).choose else ∅
  let padicAlgCl_24 : F → F → PadicAlgCl 2 := fun t s =>
    if h : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), PlaceImpl (PadicAlgCl 2) u ∧
      u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (s - ι c) < 1 ∧ 1 ≤ ‖c‖ then h.choose else 0
  let X : Set F := ⋃ t ∈ Q, ⋃ q ∈ (E t : Set (ℕ × F)), ({t, q.2, t - ι (padicAlgCl_24 t q.2), t - 1} : Set F)
  have hX : X.Finite := hQ.biUnion fun t _ => (E t).finite_toSet.biUnion fun q _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _
  let base' : Set F := insert 1 (base ∪ X)
  have hb' : base'.Finite := (hb.union hX).insert _
  have hsub : base ⊆ base' := fun g hg => Set.mem_insert_of_mem _ (Or.inl hg)
  let cand : A.I × PadicAlgCl 2 → F → Finset (PadicAlgCl 2) := fun σ g =>
    (algebraMapStrictBound_18 A hA σ g).choose
  let T : A.I × PadicAlgCl 2 → Set F := fun σ => algebraMapIff ((A.H σ.1).δ σ.2) ∪ X ∪
    ⋃ g ∈ algebraMapIff ((A.H σ.1).δ σ.2), (fun c => g - ι c) '' (cand σ g : Set (PadicAlgCl 2))
  have hT : ∀ σ, (T σ).Finite := fun σ => ((ht _).union hX).union ((ht _).biUnion fun g _ =>
    (cand σ g).finite_toSet.image _)
  have hsubTImpl : ∀ σ, algebraMapIff ((A.H σ.1).δ σ.2) ⊆ T σ := fun σ g hg => Or.inl (Or.inl hg)
  have hNormLeT : ∀ σ, X ⊆ T σ := fun σ g hg => Or.inl (Or.inr hg)
  obtain ⟨N⟩ := hN 2 F D l A hF base' T hb' hT
  have hn : ∀ x, InfDetFinDimData (PadicAlgCl 2) (N.S x).finsuppStrictBound := fun x => padicAlgCl_10 N x
  have finsuppSingle_53 : ∀ (x : N.V) (d : (N.S x).Dir) (c : PadicAlgCl 2), ‖c‖ < 1 → (N.S x).w d (ι c) < 1 := by
    intro x d c hc
    refine oneStrictBound_2 (N.S x) d ?_
    have : ¬ (N.S x).finsuppStrictBound (ι 1) ≤ (N.S x).finsuppStrictBound (ι c) := fun h => (not_le.2 hc) (by simpa using (hn x 1 c).1 h)
    simpa [ι] using lt_of_not_ge this
  refine ⟨ofRealIdentity hF hsub hsubTImpl N, ⟨sMemEval hF hsub hsubTImpl N⟩,
    fun x => ⟨levelSeven_4 hSqImpl A hA hF N x, hn x⟩, ?_, ?_⟩
  · intro g hg h hh w hw
    have hQMembership : g / h ∈ Q := ⟨(g, h), ⟨hg, hh⟩, rfl⟩
    by_cases htrImpl : Transcendental (PadicAlgCl 2) (g / h)
    swap
    · obtain ⟨c, hc⟩ := hC.2 (g / h) (not_not.1 htrImpl)
      rw [← hc] at hw
      exact (polynomialSupport hw).elim
    set t := g / h with adicAbvAddLeMax_2
    obtain ⟨q, hCoeffEqPolynomial, hq1Impl, hq2Impl, hq3, hq4⟩ := (existsValuationPadicAlgCl hC t htrImpl).choose_spec w hw
    have hDifPosIdentity_4 : q ∈ E t := by simp only [E, dite_eq_left htrImpl]; exact hCoeffEqPolynomial
    have h2 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := padicAlgClIdentity_11
    have hspec : Spec (PadicAlgCl 2) t := by
      have := hSp (PadicAlgCl 2) F D ![t, t, t, t] 0 h2 hC (by simpa using htrImpl)
      simpa using this
    have hnlt : ¬ LtImpl (PadicAlgCl 2) t q.2 1 := by
      rintro ⟨r, hr, hle⟩
      obtain ⟨c, hc1, hc2Impl⟩ := unitMapOne h2 hr
      have h3 := hle w hw c hc1
      rw [hq3] at h3
      have h4 : ¬ w (ι 1) ≤ w (ι c) := fun h' => (not_le.2 hc2Impl) (by simpa using (hw.1 1 c).1 h')
      exact h4 (by simpa [ι] using h3)
    obtain ⟨u0, b0Impl, c0, hu0, hut, hb0Impl, hus, hc0⟩ := hspec.comapIdentity_2 q.1 q.2 hq1Impl hnlt
    have hPadicAlgClValuation : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), PlaceImpl (PadicAlgCl 2) u ∧
        u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (q.2 - ι c) < 1 ∧ 1 ≤ ‖c‖ :=
      ⟨b0Impl, u0, c0, hu0, hut, hb0Impl, hus, hc0⟩
    have hDifPosIdentity : padicAlgCl_24 t q.2 = hPadicAlgClValuation.choose := by simp only [padicAlgCl_24, dite_eq_left hPadicAlgClValuation]
    obtain ⟨u1, c1, hu1, hPadicAlgCl_23, hb1, hPadicAlgCl_26, hc1⟩ := hPadicAlgClValuation.choose_spec
    rw [← hDifPosIdentity] at hPadicAlgCl_23 hb1
    have hXm : ∀ y ∈ ({t, q.2, t - ι (padicAlgCl_24 t q.2), t - 1} : Set F), y ∈ X := fun y hy =>
      Set.mem_iUnion₂.2 ⟨t, hQMembership, Set.mem_iUnion₂.2 ⟨q, hDifPosIdentity_4, hy⟩⟩
    have algebraicClosureInProof_18 : t ∈ X := hXm _ (by simp)
    have hXs : q.2 ∈ X := hXm _ (by simp)
    have eqnsInProof_3 : t - ι (padicAlgCl_24 t q.2) ∈ X := hXm _ (by simp)
    have hX1 : t - 1 ∈ X := hXm _ (by simp)
    have hB : ∀ y ∈ X, y ∈ base' := fun y hy => Set.mem_insert_of_mem _ (Or.inr hy)
    have hTm : ∀ σ, q.2 ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ := fun σ =>
      ⟨hNormLeT σ hXs, hNormLeT σ algebraicClosureInProof_18, hNormLeT σ hX1⟩
    have ht0Impl : t ≠ 0 := fun h0 => htrImpl (by rw [h0]; exact isAlgebraic_zero)
    have hTranscendentalDistinct_2 : t - ι (padicAlgCl_24 t q.2) ≠ 0 := fun h0 => htrImpl (by
      rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
    have hs0 : q.2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hq3; exact zero_ne_one hq3
    obtain ⟨x1, hx1⟩ := lamNonneg_11 N hn q.2 t q.1 (padicAlgCl_24 t q.2) c1 u1 hu1 hb1 hc1 hPadicAlgCl_23 hPadicAlgCl_26
      (hB _ eqnsInProof_3) hTranscendentalDistinct_2 hTm
    have := N.finite
    obtain ⟨x, hxs, hExistsMaxImage_3⟩ := existsHaveIOfFinite (fun y z => ∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) N.root
      (fun y z ⟨d, d', he⟩ => ⟨d', d, N.symm _ _ he⟩) N.conn (fun y => lam (N.S y) q.2 t q.1)
      (fun y => ArithmeticActionCondition (N.S y) t)
      (existsKerIsAlgebraicAlgebraMap N hF t htrImpl (Set.mem_insert _ _) (hB _ algebraicClosureInProof_18) fun σ => hNormLeT σ algebraicClosureInProof_18)
      (fun y hy hny z ⟨d, d', he⟩ => lamIdentity_120 N q.2 t q.1 hs0 ht0Impl (hB _ hXs) (hB _ algebraicClosureInProof_18) hTm hq1Impl
        y hy hny d z d' he)
    have hgx : (N.S x).finsuppStrictBound ∈ valuationInProof (PadicAlgCl 2) t := valuationInProof_8 _ (hn x) hxs.1 hxs.2
    have hlam : lam (N.S x) q.2 t q.1 = logLeNatAbs ((N.S x).finsuppStrictBound q.2) := by
      simp [lam, hxs.1, ackMembershipEqExp, multiplicativeEqR]
    have hle1 : (N.S x).finsuppStrictBound q.2 ≤ 1 := by
      have := hq2Impl _ hgx 1 (by simp)
      simpa using this
    have hlg : logLeNatAbs ((N.S x).finsuppStrictBound q.2) = 0 :=
      le_antisymm (valueNonpos_15 hle1) (by have := hExistsMaxImage_3 x1; linarith)
    have h1Impl : (N.S x).finsuppStrictBound q.2 = 1 :=
      oneIdentity_267 ((Valuation.ne_zero_iff _).2 hs0) hlg ((N.S x).hPrimrecSuccEqZero _)
    exact ⟨x, hq4 _ hgx h1Impl⟩
  · intro e e' hE g hg c hle hlt
    obtain ⟨hs, len, hlen, hl⟩ := N.edge e e' hE
    have hδ : (N.S e.1).δ e.2 = (A.H (N.src e).1).δ (N.src e).2 := (N.mvPolynomialEqLam e).2.1
    have hg' : g ∈ algebraMapIff ((A.H (N.src e).1).δ (N.src e).2) := by rw [← hδ]; exact hg
    obtain ⟨c', hByIdentity_74, hcc, hWDistinct⟩ := (algebraMapStrictBound_18 A hA (N.src e) g).choose_spec ((N.S e.1).w e.2)
      (N.mvPolynomialEqLam e).1 ((N.S e.1).const e.2) (finsuppSingle_53 e.1 e.2) ((N.S e.1).value e.2) hle c hlt
    have hmem : g - ι c' ∈ T (N.src e) :=
      Or.inr (Set.mem_iUnion₂.2 ⟨g, hg', ⟨c', hByIdentity_74, rfl⟩⟩)
    have hlt' : (N.S e'.1).w e'.2 (g - ι c') < 1 := by
      by_cases h0 : g - ι c' = 0
      · rw [h0, map_zero]; exact zero_lt_one
      obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := hl _ hmem
      exact oneStrictBound_102 len ((Valuation.ne_zero_iff _).2 h0) oneMemPow powBoundInProof oneBound hWDistinct
    have hcs : (N.S e'.1).w e'.2 (ι (c' - c)) < 1 := finsuppSingle_53 e'.1 e'.2 _ (by rwa [norm_sub_rev])
    have he : g - ι c = (g - ι c') + ι (c' - c) := by rw [map_sub]; ring
    show (N.S e'.1).w e'.2 (g - ι c) < 1
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt' hcs)

end padicAlgCl_5

theorem padicAlgCl_5 : LevelSevenModelCondition := by
  intro hSp hN hSqImpl p _ F _ _ D hp l A hA hF hC
  subst hp
  exact padicAlgCl_5.baseAlgebraMap hSp hN hSqImpl A hA hF hC

end Arithmetic.TwoAdicEighthPowers
end
end
