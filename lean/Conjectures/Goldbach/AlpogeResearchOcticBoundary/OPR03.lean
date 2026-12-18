import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR02

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module WronskianRatioBounds.Term3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem oneIdentity_91 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem hcInProof_2 {V : Type} (S : V → DualNumberInProof 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound) (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g ≤ (S x).finsuppStrictBound ((algebraMap K F) c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).finsuppStrictBound ((algebraMap K F) c) ≤ (S x).finsuppStrictBound ((algebraMap K F) c') := ((hN x) c c').2 hc'
  exact (hx g ((algebraMap K F) c')).1 (h1.trans h2)

theorem scaleIsEmptyOrNonempty {V : Type} [Finite V] (S : V → DualNumberInProof 2 K F D) {t g : F}
    (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound) (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g < 1) :
    LtImpl K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have h6Impl := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at h6Impl
          exact absurd h1 (not_lt.2 h6Impl)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, ite_eq_left hG] at h7
        exact h7.trans hc'
      have h4 : (S x).finsuppStrictBound g ≤ (S x).finsuppStrictBound ((algebraMap K F) c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g ((algebraMap K F) c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem leSupMemUnivLe_2 (i : Fin 4) : v (a i) ≤ maxCoordinateValuation v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem existsExistsMemEqSupUniv : ∃ i, v (a i) = maxCoordinateValuation v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem leAntisymmFinCasesEq : maxCoordinateValuation v (existsFrameFlat a) = maxCoordinateValuation v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v (existsFrameFlat a)
    rw [← hi]
    fin_cases i <;> simp [existsFrameFlat] <;> exact leSupMemUnivLe_2 v a _
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, existsFrameFlat a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact leSupMemUnivLe_2 v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem leMaxLeftLeMaxRightEq {x y : F} {M : Γ} (_hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have hAevalEqRange : v x = M := h.symm.trans hmax
    have toExtInProof_19 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨hAevalEqRange, e⟩)
    have h8Impl : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, hAevalEqRange]; exact pow_lt_pow_left₀ toExtInProof_19 zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, hAevalEqRange] at hs
    exact lt_irrefl _ hs
  · have toExtInProof_19 : v y = M := h.symm.trans hmax
    have hAevalEqRange : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, toExtInProof_19⟩)
    have h8Impl : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, toExtInProof_19]; exact pow_lt_pow_left₀ hAevalEqRange zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, toExtInProof_19] at hs
    exact lt_irrefl _ hs

theorem powStrictBound_30 {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem mStrictBound {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem powStrictBound_21 {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (hNeInProof : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots s a)) :
    (∀ i, v (a i) = maxCoordinateValuation v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 := by
  have hle := leSupMemUnivLe_2 v a
  have hM : maxCoordinateValuation v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (hNeInProof 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, hi0Impl⟩ := existsExistsMemEqSupUniv v a
  have hMaxEqBy_33 : ¬ max (v (a 0)) (v (a 1)) < maxCoordinateValuation v a := by
    intro h
    have h0 : v (a 0) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < maxCoordinateValuation v a := h13 ▸ h1
    have h2 : v (a 2) < maxCoordinateValuation v a := mStrictBound v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact powStrictBound_30 v h0 h3 h1)
    fin_cases i0 <;> simp at hi0Impl <;> simp_all
  have hMaxEqBy_49 : ¬ max (v (a 2)) (v (a 3)) < maxCoordinateValuation v a := by
    intro h
    have h2 : v (a 2) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < maxCoordinateValuation v a := h13 ▸ h3
    have h0 : v (a 0) < maxCoordinateValuation v a := mStrictBound v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact powStrictBound_30 v h1 h2 h3)
    fin_cases i0 <;> simp at hi0Impl <;> simp_all
  have hMaxEqLeAntisymm : max (v (a 0)) (v (a 1)) = maxCoordinateValuation v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 hMaxEqBy_33)
  have hMaxEqLeAntisymm_2 : max (v (a 2)) (v (a 3)) = maxCoordinateValuation v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 hMaxEqBy_49)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 → (∀ i, v (a i) = maxCoordinateValuation v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := leMaxLeftLeMaxRightEq v hM hMaxEqLeAntisymm h3
    obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hM hMaxEqLeAntisymm_2 (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < maxCoordinateValuation v a := zero_lt_iff.2 hM
  have hSubalgebraEqMulNonneg_3 : 0 < maxCoordinateValuation v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : FourTermEighthPowers.resultantIffRoots false a = a := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)) hMaxEqBy_33
    · apply fin
      have := hR.2.1
      simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference] at this
      exact (div_lt_one₀ hSubalgebraEqMulNonneg_3).1 this
  · have hs : FourTermEighthPowers.resultantIffRoots true a = existsFrameFlat a := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    have hA := leAntisymmFinCasesEq v a
    split_ifs at hR with hem
    · simp only [FourTermEighthPowers.firstPairValuationRatio, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [existsFrameFlat] using hem)) hMaxEqBy_49
    · apply fin
      have := hR.2.1
      simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference, hA] at this
      rw [← e2]
      exact (div_lt_one₀ hSubalgebraEqMulNonneg_3).1 (by simpa [existsFrameFlat] using this)

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.FieldIdentity -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.elimInProof_16
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
theorem vMemValuation {t : F} {w v : Valuation F Γ} (hw : w ∈ valuationInProof K t) (h : v.IsEquiv w) : v ∈ valuationInProof K t := by
  refine ⟨fun c c' => (h _ _).trans (hw.1 c c'), fun P => ?_⟩
  have hle : ∀ n ∈ P.support, v ((algebraMap K F) (P.coeff n)) ≤ v (Polynomial.aeval t P) := fun n hn =>
    (h _ _).2 ((hw.2 P).symm ▸ Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n))) hn)
  refine le_antisymm ?_ (Finset.sup_le hle)
  rcases P.support.eq_empty_or_nonempty with e | ne
  · rw [Polynomial.support_eq_empty.1 e]; simp
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ ne fun n => w ((algebraMap K F) (P.coeff n))
    have : v (Polynomial.aeval t P) = v ((algebraMap K F) (P.coeff n)) := by
      have e' : w (Polynomial.aeval t P) = w ((algebraMap K F) (P.coeff n)) := (hw.2 P).trans e
      exact le_antisymm ((h _ _).2 e'.le) ((h _ _).2 e'.ge)
    rw [this]; exact Finset.le_sup (f := fun n => v ((algebraMap K F) (P.coeff n))) hn

variable {D : Derivation K F F} {base : Set F} {algebraMapIff : (F → F) → Set F}

def ValuationCondition_21 (C : Complex 2 K F D base algebraMapIff) (t : F) (x : C.V) : Prop := (C.S x).finsuppStrictBound ∈ valuationInProof K t

inductive MatrixTranslateIsSymmPhaseCases (C : Complex 2 K F D base algebraMapIff) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → MatrixTranslateIsSymmPhaseCases C t e e'
  | toFunInvFun {z : C.V} (d d' : (C.S z).Dir) : ¬ ValuationCondition_21 C t z → MatrixTranslateIsSymmPhaseCases C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base algebraMapIff) (t : F)

def RelationTransGenCondition (e e' : Σ x : {x // ValuationCondition_21 C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem relationGtEdge_2 {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem relationGtEdge (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (relationGtEdge_2 C (C.conn x)).trans (C.conn y)

theorem relationGt (x0 : {x // ValuationCondition_21 C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : ValuationCondition_21 C t z, Relation.ReflTransGen (fun y z => ∃ d d', RelationTransGenCondition C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ ValuationCondition_21 C t z ∧ ∃ v : {x // ValuationCondition_21 C t x}, Relation.ReflTransGen (fun y z => ∃ d d', RelationTransGenCondition C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ natDegreeBound, ∀ d, Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) ⟨v.1, natDegreeBound⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, natDegreeBound, p⟩
    · by_cases hz : ValuationCondition_21 C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (MatrixTranslateIsSymmPhaseCases.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (MatrixTranslateIsSymmPhaseCases.edge he)).tail (MatrixTranslateIsSymmPhaseCases.toFunInvFun e2 d hz)⟩
    · by_cases hz : ValuationCondition_21 C t z
      · exact Or.inl ⟨hz, r.tail ⟨natDegreeBound, e2, (p e1).tail (MatrixTranslateIsSymmPhaseCases.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, natDegreeBound, fun d => ((p e1).tail (MatrixTranslateIsSymmPhaseCases.edge he)).tail (MatrixTranslateIsSymmPhaseCases.toFunInvFun e2 d hz)⟩

variable {C t}
def fieldIdentity (hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅) (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (C.S x).finsuppStrictBound.IsEquiv w)
    (x0 : {x // ValuationCondition_21 C t x}) : Frame D t where
  V := {x // ValuationCondition_21 C t x}
  finite := by have := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  algebraicIndependentIdentity x := x.2
  gEqInl w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, vMemValuation hw hx⟩, hx⟩
  levelSeven x := hc x.1
  Adj := RelationTransGenCondition C t
  conn x := by
    rcases relationGt C t x0 x.1 (relationGtEdge C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section algebraicIndependentIdentity
variable [IsUltrametricDist K] [IsAlgClosed K]

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem normedFieldEqNorm (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem polynomialEqMax (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, ite_eq_right one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, normedFieldEqNorm, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, normedFieldEqNorm, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, normedFieldEqNorm, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, normedFieldEqNorm, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, normedFieldEqNorm, norm_neg, pow_zero, mul_one] at this

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem normEqMax (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - (algebraMap K F) r) = w ((algebraMap K F) m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push Not at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w ((algebraMap K F) r) ≤ w ((algebraMap K F) 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem normEqGaussNorm (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w ((algebraMap K F) m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have hprodImpl : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w ((algebraMap K F) m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, normedFieldEqNorm]
    | cons r s ih =>
      obtain ⟨m, hm1, hm2Impl⟩ := ih
      obtain ⟨m', hAStrictBound, hMulLeMulOfNonnegLeftIdentity_9⟩ := normEqMax w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, polynomialEqMax, norm_mul, hAStrictBound, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [hm2Impl, hMulLeMulOfNonnegLeftIdentity_9]
  obtain ⟨m, h1Impl, h2'⟩ := hprodImpl P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, normedFieldEqNorm, norm_mul, h1Impl]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem valuationInProof_8 (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1) : w ∈ valuationInProof K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := normEqGaussNorm w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [normedFieldEqNorm, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [normedFieldEqNorm, one_pow, mul_one] at this
    rw [hm]; exact this
end algebraicIndependentIdentity

theorem oneBound_237 {S : DualNumberInProof 2 K F D} (d : S.Dir) {g : F} (h : S.finsuppStrictBound g ≤ 1) (ho : primrecSucc (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases g0Impl : g = 0
  · simp [g0Impl]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  have hx0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  rw [multiplicativeIff hx0 one_ne_zero] at h
  rw [multiplicativeIff hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.hPrimrecSuccEqZero g] at h'⟩

theorem iccBound (S : DualNumberInProof 2 K F D) {t : F} (hspImpl : ¬ (S.finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ S.finsuppStrictBound (t - (algebraMap K F) c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.finsuppStrictBound t) 1 with h | h | h
  · exact Or.inl fun d => (oneStrictBound_2 (S := S) d h).le
  · push Not at hspImpl
    obtain ⟨c, hc⟩ := hspImpl h
    left; intro d
    have hc1 : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by
      have := S.finsuppStrictBound.map_sub t (t - (algebraMap K F) c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - (algebraMap K F) c) ((algebraMap K F) c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (oneStrictBound_2 (S := S) d hc).le (oneBound_237 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using ltOfNotGeNotGeLt (S := S) d (show S.finsuppStrictBound 1 < S.finsuppStrictBound t by simpa using h)

theorem formallySmoothIsLocalRing (C : Complex 2 K F D base algebraMapIff) (core : Core C) {t : F} (h1 : (1 : F) ∈ base) (htbImpl : t ∈ base)
    (hT : ∀ δ, t ∈ algebraMapIff δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S x).finsuppStrictBound (t - (algebraMap K F) c) < 1 := by
  by_contra hno
  push Not at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    iccBound (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t htbImpl 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t htbImpl (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have key : ∀ z, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x z →
      ∀ d, (C.S z).w d t ≤ 1 := by
    intro z hz
    induction hz with
    | refl => exact (sg x).resolve_right fun h => lt_asymm hx (h d)
    | @tail y z _ hyz ih =>
      obtain ⟨e1, e2, he⟩ := hyz
      obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
      have := (hl t (hT _)).2.2
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (this.1 (ih e1))
  exact not_lt.2 (key x' (relationGtEdge C _ _) d') hx'

theorem existsValuationCondition_2 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base algebraMapIff) (core : Core C)
    (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t : F} (h1 : (1 : F) ∈ base) (htbImpl : t ∈ base) (hT : ∀ δ, t ∈ algebraMapIff δ)
    (hD : D t ≠ 0) : ∃ x, ValuationCondition_21 C t x := by
  obtain ⟨x, a, b⟩ := formallySmoothIsLocalRing C core h1 htbImpl hT hD
  exact ⟨x, valuationInProof_8 _ (hN x) a b⟩

end Arithmetic.TwoAdicEighthPowers.elimInProof_16
end
end

/- Source module WronskianRatioBounds.SubStrictBound -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem oneBound_403 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem subLtOne_11 {y : F} (h2 : v 2 < 1) (hy : v y ≤ 1) (h8Impl : v (y ^ 8 - 1) < 1) : v (y - 1) < 1 := by
  have hQ : v (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y - (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) ≤ 1 := by
    have hp : ∀ (n k : ℕ), v ((n : F) * y ^ k) ≤ 1 := fun n k => by
      rw [map_mul, map_pow]; exact mul_le_one' (oneBound_403 v n) (pow_le_one₀ zero_le hy)
    have e1 : (4 : F) * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y =
        ((4 : ℕ) : F) * y ^ 7 + ((28 : ℕ) : F) * y ^ 5 + ((28 : ℕ) : F) * y ^ 3 + ((4 : ℕ) : F) * y ^ 1 := by
      push_cast; ring
    have e2 : (14 : F) * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1 =
        ((14 : ℕ) : F) * y ^ 6 + ((35 : ℕ) : F) * y ^ 4 + ((14 : ℕ) : F) * y ^ 2 + ((1 : ℕ) : F) * y ^ 0 := by
      push_cast; ring
    rw [e1, e2]
    refine (v.map_sub _ _).trans (max_le ?_ ?_) <;>
      exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ((v.map_add _ _).trans
        (max_le (hp _ _) (hp _ _))) (hp _ _))) (hp _ _))
  have e : (y - 1) ^ 8 = (y ^ 8 - 1) - 2 * (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y -
      (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) := by ring
  have h : v ((y - 1) ^ 8) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt h8Impl ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ) h2
  have := mStrictBound v (M := 1) (by simpa using h)
  exact this

theorem subStrictBound_6 {a : Fin 4 → F} (h2 : v 2 < 1) (hNeInProof : ∀ i, a i ≠ 0)
    (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hallImpl : ∀ i, v (a i) = maxCoordinateValuation v a)
    (hbe : v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8) :
    v (a 2 / a 3 - 1) < 1 ∧ v (a 0 / a 3 - a 1 / a 3) < 1 := by
  have h3 : v (a 3) ≠ 0 := (Valuation.ne_zero_iff v).2 (hNeInProof 3)
  have h1 : v (a 1) ≠ 0 := (Valuation.ne_zero_iff v).2 (hNeInProof 1)
  have hn : maxCoordinateValuation v a ≠ 0 := hallImpl 3 ▸ h3
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  constructor
  · apply subLtOne_11 v h2
    · rw [map_div₀, hallImpl 2, hallImpl 3, div_self hn]
    · have : (a 2 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 3 ^ 8 := by
        rw [← e2]; field_simp [hNeInProof 3]
      rw [this, map_div₀, map_pow, hallImpl 3]
      exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
  · have hr : v (a 0 / a 1 - 1) < 1 := by
      apply subLtOne_11 v h2
      · rw [map_div₀, hallImpl 0, hallImpl 1, div_self hn]
      · have : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp [hNeInProof 1]
        rw [this, map_div₀, map_pow, hallImpl 1]
        exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
    have : a 0 / a 3 - a 1 / a 3 = (a 0 / a 1 - 1) * (a 1 / a 3) := by field_simp [hNeInProof 1, hNeInProof 3]
    rw [this, map_mul, map_div₀ v (a 1), hallImpl 1, hallImpl 3, div_self hn, mul_one]
    exact hr

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.AdjMemPair -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [ValuationTacticClass K t]
def sumIffAeval : subringInProof_32 K t := ⟨t, oneBound_82⟩
variable {K t} in
def addSubgroupLam (g : subringInProof_32 K t) : Prop := ∃ c : K, (g : F) = (algebraMap K F) c

structure KillingFormToSubmoduleCondition where
  V : Type
  root : V
  κ : V → Type
  detIdentity_2 : ∀ x, Field (κ x)
  G : ∀ x, submoduleCompletion (κ x)
  ρ : ∀ x, subringInProof_32 K t →+* κ x
  ker : ∀ g : subringInProof_32 K t, isUnitIffEval K t g < 1 ↔ ∀ x, ρ x g = 0
  hOneStrictBound : ∀ g : subringInProof_32 K t, addSubgroupLam g → ∀ x, ρ x g = 0 → isUnitIffEval K t g < 1
  algebraMapMemO : ∀ x z, z ∈ (G x).C ↔ ∃ g, addSubgroupLam g ∧ z = ρ x g
  submoduleMembership_4 : ∀ x, ρ x (sumIffAeval K t) ∉ (G x).C
  Adj : subringInProof_32 K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (sumIffAeval K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
instance {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
    {t : F} [ValuationTacticClass K t] (R : KillingFormToSubmoduleCondition K t)
    (x : R.V) : Field (R.κ x) := R.detIdentity_2 x

variable {K t}
theorem addSubgroupLam.add {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem addSubgroupLam.intermediateFieldGt {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem addSubgroupLam.mul {f g : subringInProof_32 K t} (a : addSubgroupLam f) (b : addSubgroupLam g) : addSubgroupLam (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem addSubgroupLam.pow {f : subringInProof_32 K t} (a : addSubgroupLam f) (n : ℕ) : addSubgroupLam (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem addSubgroupLam.ackMembership : addSubgroupLam (1 : subringInProof_32 K t) := ⟨1, by simp⟩

namespace KillingFormToSubmoduleCondition
variable (R : KillingFormToSubmoduleCondition K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (sumIffAeval K t)
def ValuationCondition (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, addSubgroupLam g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem comapIdentity {g : subringInProof_32 K t} (a : addSubgroupLam g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.algebraMapMemO x _).2 ⟨g, a, rfl⟩
theorem cardBound {g : subringInProof_32 K t} (a : addSubgroupLam g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.hOneStrictBound g a x h) x'
theorem ValuationCondition.distBound_5 {g : subringInProof_32 K t} (a : addSubgroupLam g) : R.ValuationCondition 0 fun x => R.ρ x g :=
  ⟨fun x => submoduleCompletion.H.comapIdentity (comapIdentity a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem ValuationCondition.congr (a : R.ValuationCondition k y) (h : ∀ x, z x = y x) : R.ValuationCondition k z := by rwa [funext h]
theorem ValuationCondition.add (a : R.ValuationCondition k y) (b : R.ValuationCondition k z) : R.ValuationCondition k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem ValuationCondition.mul (a : R.ValuationCondition j y) (b : R.ValuationCondition k z) : R.ValuationCondition (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (comapIdentity hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (comapIdentity hg' f.1))
  have c3Impl := mul_lt_one_of_lt_of_le (a f hf) c2
  have ofNatCond := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at c3Impl ofNatCond
  convert Valuation.map_add_lt _ c3Impl ofNatCond using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem ValuationCondition.pow (a : R.ValuationCondition j y) (n : ℕ) : R.ValuationCondition (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem ValuationCondition.up (o : R.ValuationCondition 1 fun _ => 1) (a : R.ValuationCondition j y) (h : j ≤ k) : R.ValuationCondition k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem ValuationCondition.add' (o : R.ValuationCondition 1 fun _ => 1) (a : R.ValuationCondition j y) (b : R.ValuationCondition k z) :
    R.ValuationCondition (max j k) fun x => y x + z x := (ValuationCondition.up o a (le_max_left _ _)).add (ValuationCondition.up o b (le_max_right _ _))
theorem coeffEqF {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (submoduleCompletion.mvPolynomialIdentity hc h0 d)
theorem valuationBound_3 {κ : Type} [Field κ] (G : submoduleCompletion κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.xEqY_15 h)
theorem linearIndependentIdentity {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.ValuationCondition k y ∧ R.ValuationCondition k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.algebraMapMemO _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine coeffEqF (sub_mem (mul_mem b (comapIdentity hg _)) (comapIdentity hg' _)) (d := f.2) ?_
      have c3Impl := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at c3Impl
      convert Valuation.map_sub_lt _ (a2 f hf) c3Impl using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [cardBound hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have k1Impl := key ⟨x, d⟩ (by simp)
    have k2Impl := key ⟨x', d'⟩ (by simp)
    simp only at k1Impl k2Impl
    have k3 := cardBound (((ha.pow (2 ^ n)).mul hg).intermediateFieldGt hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, k1Impl]) x'
    rw [map_sub, map_mul, map_pow] at k3
    exact valuationBound_3 (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination k2Impl - k3))
variable (o : R.ValuationCondition 1 fun _ => 1) (addBoundMinpolyIdentity : R.ValuationCondition 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o addBoundMinpolyIdentity hc
theorem existsLeTotalMulOne (m n : ℕ) (a : R.ValuationCondition j fun x => c x ^ 2 ^ m) (b : R.ValuationCondition k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := linearIndependentIdentity hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using addBoundMinpolyIdentity.pow k, b, by simp [max_eq_right h]⟩
theorem existsLtOrGeValuation (m n : ℕ) (hy : R.ValuationCondition j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.ValuationCondition j fun x => c x ^ 2 ^ m * y x) (b : R.ValuationCondition k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, addSubgroupLam g ∧ ∀ x, c x = R.ρ x g := linearIndependentIdentity hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add addBoundMinpolyIdentity).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end KillingFormToSubmoduleCondition

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : subringInProof_32 K t) : (Φ.S x).finsuppStrictBound g ≤ 1 := valuationIff_46.1 g.2 _ (Φ.algebraicIndependentIdentity x)
omit [ValuationTacticClass K t] in
theorem Frame.signIdentity (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).finsuppStrictBound (t - (algebraMap K F) c) := by
  have := (Φ.algebraicIndependentIdentity x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.linearIndependentIff (x : Φ.V) : (Φ.S x).finsuppStrictBound t = 1 := le_antisymm (Φ.le x (sumIffAeval K t)) (by simpa using Φ.signIdentity x 0)
theorem Frame.matrixEqOne_4 (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).finsuppStrictBound m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.linearIndependentIff x
def Frame.polynomialIdentity (o : Φ.ValuationCondition 1 fun _ => 1) : KillingFormToSubmoduleCondition K t where
  V := Φ.V
  root := Φ.root
  κ x := ZetaCarrier (Φ.S x)
  detIdentity_2 _ := inferInstance
  G x := tosubmoduleCompletion (Φ.levelSeven x)
  ρ x := { toFun g := submoduleInProof_2 (Φ.S x) g
           map_one' := submoduleEqW
           map_mul' a b := submoduleIdentity_6 (Φ.le x a) (Φ.le x b)
           map_zero' := submoduleEqZero_8 (by simp)
           map_add' a b := submoduleIdentity_15 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => submoduleEqZero_8 (valuationIff_32.1 h _ (Φ.algebraicIndependentIdentity x)), fun h => valuationIff_32.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.gEqInl w hw
    exact hx.lt_one_iff_lt_one.1 ((submoduleEqZero (Φ.le x g)).1 (h x))⟩
  hOneStrictBound := by
    rintro g ⟨c, hc⟩ x h
    have := (submoduleEqZero (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [ofRealEqComapIdentity]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.algebraicIndependentIdentity x).1 1 c).2 (by simpa using b))
  algebraMapMemO x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨(algebraMap K F) c, (ofRealEqComapIdentity c).le.trans (by simpa using ((Φ.algebraicIndependentIdentity x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  submoduleMembership_4 x := fun ⟨c, h, e⟩ => (Φ.signIdentity x c).not_gt ((submoduleIffToR (Φ.linearIndependentIff x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show morGt f.2 (submoduleInProof_2 _ m) = max 1 (morGt f.2 (submoduleInProof_2 _ t))
    refine (morGtIdentity_2 (S := Φ.S f.1) f.2 (Φ.matrixEqOne_4 f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (morGtIdentity_2 (S := Φ.S f.1) f.2 (Φ.linearIndependentIff f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨sumIffAeval K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.ValuationCondition.le {k : ℕ} {Y : Φ.V → F} (a : Φ.ValuationCondition k Y) (x : Φ.V) : (Φ.S x).finsuppStrictBound (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using lamLeB (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.linearIndependentIff] using lamLeB (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.signIdentity x c).not_gt hc).elim
theorem Frame.ValuationCondition.polynomialIdentity (o : Φ.ValuationCondition 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.ValuationCondition k Y) :
    (Φ.polynomialIdentity o).ValuationCondition k fun x => submoduleInProof_2 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((morGtBound_2 (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (morGtIdentity_2 (S := Φ.S x) d (Φ.linearIndependentIff x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).finsuppStrictBound (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.matrixEqOne_4 x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by
      have b := (lamLeB (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).finsuppStrictBound (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : subringInProof_32 K t := ⟨(algebraMap K F) c, (ofRealEqComapIdentity c).le.trans (by simpa using ((Φ.algebraicIndependentIdentity e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.matrixEqOne_4 f.1 h.2.1
    have m1 : (Φ.polynomialIdentity o).ρ f.1 m ≠ 0 := fun z => ((submoduleEqZero (Φ.le f.1 m)).1 z).ne (Φ.matrixEqOne_4 f.1 h.2.1)
    have e0 : submoduleInProof_2 (Φ.S f.1) ((m : F) ^ k) = submoduleInProof_2 (Φ.S f.1) m ^ k := map_pow ((Φ.polynomialIdentity o).ρ f.1) m k
    have e1 : submoduleInProof_2 (Φ.S f.1) (Y f.1) / submoduleInProof_2 (Φ.S f.1) m ^ k - submoduleInProof_2 (Φ.S f.1) ((algebraMap K F) c) =
        submoduleInProof_2 (Φ.S f.1) (Y f.1 / (m : F) ^ k - (algebraMap K F) c) := by
      have prodEqMul : submoduleInProof_2 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).finsuppStrictBound ((algebraMap K F) c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).finsuppStrictBound ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [submoduleIdentity_22 (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ prodEqMul), ← e0, ← submoduleIdentity_6 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (morGt (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (morGtBound_2 (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.DirLen -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.StdElimCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16

def idealIdentity (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem idealIdentityIdentity_2 (x y : ℝ) (k j : ℤ) : idealIdentity x k * idealIdentity y j = idealIdentity (x + y) (k + j) := by
  unfold idealIdentity; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem idealIdentityIdentity (x : ℝ) (k : ℤ) : (idealIdentity x k)⁻¹ = idealIdentity (-x) (-k) := by
  unfold idealIdentity; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem idealIdentityEqX (x : ℝ) (k : ℤ) : logLeNatAbs (idealIdentity x k) = x := by simp [logLeNatAbs, idealIdentity]
theorem primrecSuccIdentity_114 (x : ℝ) (k : ℤ) : primrecSucc (idealIdentity x k) = -k := by simp [primrecSucc, idealIdentity]
theorem idealIdentityIdentity_11 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = idealIdentity x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [idealIdentity]⟩
theorem idealIdentityIdentity_14 : (1 : Γ) = idealIdentity 0 0 := rfl
theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by rw [idealIdentityIdentity_14, idealIdentityEqX]
theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by rw [idealIdentityIdentity_14, primrecSuccIdentity_114]; rfl
theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; obtain ⟨y, j, rfl⟩ := idealIdentityIdentity_11 b hb
  rw [idealIdentityIdentity_2, idealIdentityEqX, idealIdentityEqX, idealIdentityEqX]
theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; obtain ⟨y, j, rfl⟩ := idealIdentityIdentity_11 b hb
  rw [idealIdentityIdentity_2, primrecSuccIdentity_114, primrecSuccIdentity_114, primrecSuccIdentity_114]; ring
theorem logInvEq {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; rw [idealIdentityIdentity, idealIdentityEqX, idealIdentityEqX]
theorem primrecSuccIdentity_4 {a : Γ} (ha : a ≠ 0) : primrecSucc a⁻¹ = -primrecSucc a := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; rw [idealIdentityIdentity, primrecSuccIdentity_114, primrecSuccIdentity_114]
theorem subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem primrecSuccIdentity_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem mvPolynomialEqAeval_8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b) (h2 : primrecSucc a = primrecSucc b) : a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((multiplicativeIff hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem valueNonpos_10 {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : logLeNatAbs a ≤ 0 := by
  rcases (multiplicativeIff ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [valueEqZero_15] at h; exact h.le
  · rw [valueEqZero_15] at h; exact h.le
theorem zLtOne {a : Γ} (ha : a ≠ 0) (h : logLeNatAbs a < 0) : a < 1 :=
  lt_of_le_of_ne ((multiplicativeIff ha one_ne_zero).2 (Or.inl (by rwa [valueEqZero_15])))
    fun e => by rw [e, valueEqZero_15] at h; exact lt_irrefl _ h
theorem oneLtA {a : Γ} (ha : a ≠ 0) (h : 0 < logLeNatAbs a) : 1 < a :=
  lt_of_le_of_ne ((multiplicativeIff one_ne_zero ha).2 (Or.inl (by rwa [valueEqZero_15])))
    fun e => by rw [← e, valueEqZero_15] at h; exact lt_irrefl _ h
theorem aLeOne {a : Γ} (ha : a ≠ 0) (h1 : logLeNatAbs a ≤ 0) (h2 : 0 ≤ primrecSucc a) : a ≤ 1 := by
  refine (multiplicativeIff ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [valueEqZero_15])
  · exact Or.inr ⟨by rw [h, valueEqZero_15], by rw [normRightCongrRight]; exact h2⟩
theorem primrecSuccNonneg_6 {a : Γ} (ha : a ≠ 0) (h0 : logLeNatAbs a = 0) (h : a ≤ 1) : 0 ≤ primrecSucc a := by
  rcases (multiplicativeIff ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [valueEqZero_15, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [normRightCongrRight] at h
theorem oneLeA {a : Γ} (ha : a ≠ 0) (h0 : logLeNatAbs a = 0) (h : primrecSucc a ≤ 0) : 1 ≤ a :=
  (multiplicativeIff one_ne_zero ha).2 (Or.inr ⟨by rw [valueEqZero_15, h0], by rwa [normRightCongrRight]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem oneIdentity_83 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def existsMatrixTrace (S : DualNumberInProof 2 K F D) (g t : F) (k : ℕ) : ℝ := logLeNatAbs (S.finsuppStrictBound g) - k * max 0 (logLeNatAbs (S.finsuppStrictBound t))
def lamToNNReal (S : DualNumberInProof 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  primrecSucc (S.w d g) - k * (if 0 < logLeNatAbs (S.finsuppStrictBound t) then primrecSucc (S.w d t) else 0)

theorem flat (S : DualNumberInProof 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ S.finsuppStrictBound (t - (algebraMap K F) c) < 1))
    (h0 : logLeNatAbs (S.finsuppStrictBound t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.finsuppStrictBound t = 1 := mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, valueEqZero_15])
    (by rw [S.hPrimrecSuccEqZero, normRightCongrRight])
  push Not at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.finsuppStrictBound ((algebraMap K F) c) = 1 := by
    have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := t) (y := t - (algebraMap K F) c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : (algebraMap K F) c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have hd1Impl : S.w d ((algebraMap K F) c) = 1 := mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, valueEqZero_15]) (by rw [S.const, normRightCongrRight])
  have := (S.w d).map_add_eq_of_lt_right (x := t - (algebraMap K F) c) (y := (algebraMap K F) c) (by rw [hd1Impl]; exact oneStrictBound_2 (S := S) d hc)
  rwa [sub_add_cancel, hd1Impl] at this

variable {base : Set F} {algebraMapIff : (F → F) → Set F}

theorem lenIdentity (C : Complex 2 K F D base algebraMapIff) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (_hg0 : g ≠ 0) (ht0Impl : t ≠ 0)
    (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d) ∧ t⁻¹ ∈ algebraMapIff ((C.S z).δ d))
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ existsMatrixTrace (C.S z') g t k = existsMatrixTrace (C.S z) g t k - len * lamToNNReal (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have etaleLam := (hl t hT.2.1).2.1
  have condInr := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg etaleLam condInr
  rw [(C.S z').size, (C.S z).size] at eg etaleLam
  have t0 : ∀ (S : DualNumberInProof 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 ht0Impl
  refine ⟨len, hlen, ?_⟩
  unfold existsMatrixTrace lamToNNReal
  rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (zLtOne (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := valueNonpos_10 (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, ite_eq_right (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : logLeNatAbs ((C.S z').finsuppStrictBound t) = 0 := by rw [etaleLam, h, hflatImpl h d]; simp
    rw [h, h2, ite_eq_right (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := valueNonpos_10 ((Valuation.ne_zero_iff _).2 (inv_ne_zero ht0Impl)) (condInr.1 h1)
    rw [map_inv₀, logInvEq (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), ite_eq_left h, eg, etaleLam]; push_cast; ring

theorem relativeInequalityAt_15 (C : Complex 2 K F D base algebraMapIff) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (ht0Impl : t ≠ 0)
    (hmax : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hz : ¬ ValuationCondition_21 C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hgl : g ∈ placeMax K t k) : ∀ d, lamToNNReal (C.S z) g t k d = 0 := by
  have genIdentity : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have matrixInProof_26 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  have nonneg : ∀ d, 0 ≤ lamToNNReal (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := lenIdentity C he k hg0 ht0Impl (hT _) (hflatImpl z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ lamToNNReal (C.S z) g t k d := by
        by_contra h; push Not at h; nlinarith
      exact_mod_cast this
    · have rationalPointAlgebraicNumbersMem := (hR' g (hR g hb.1).1).2.2
      have addBoundMinpolyIdentity := (hR' t (hR t hb.2).1).2.2
      have sumMemMulCommMem := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 d)] at sumMemMulCommMem
      have : primrecSucc ((C.S z).w d t) = 0 := by omega
      unfold lamToNNReal; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact rationalPointAlgebraicNumbersMem
    · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
      have inlInrSubmodule := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨etaleLam, ht1Impl⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold lamToNNReal; rw [eg]
      rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
      · rw [ite_eq_right (not_lt.2 h.le)]
        have := ht1Impl (zLtOne (matrixInProof_26 d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · rw [ite_eq_right (by rw [h]; exact lt_irrefl _)]
        have := ht1Impl (aLeOne (matrixInProof_26 d) (by rw [(C.S z).size, h]) (by rw [hflatImpl z hz h d]))
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · rw [ite_eq_left h, etaleLam]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (matrixInProof_26 d) (by rw [(C.S z).size]; exact h))).le
        have := primrecSuccNonneg_6 (un _ (inv_ne_zero ht0Impl)) (hu1 _) (hi1 h1)
        rw [map_inv₀, primrecSuccIdentity_4 (un t ht0Impl)] at this
        have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) (by omega)
        rw [max_eq_right hDir_2] at inlInrSubmodule
        rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
        · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; omega
  have fg := (C.S z).fin g
  have finiteTypeEqSpec := (C.S z).fin t
  have fin : (Function.support fun d => lamToNNReal (C.S z) g t k d).Finite := by
    refine (fg.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hd (by simp [lamToNNReal, h.1, h.2])
  have sum : ∑ᶠ d, lamToNNReal (C.S z) g t k d = 0 := by
    unfold lamToNNReal
    by_cases h : 0 < logLeNatAbs ((C.S z).finsuppStrictBound t)
    · simp only [ite_eq_left h]
      rw [finsum_sub_distrib fg (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => primrecSucc ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [ite_eq_right h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem isLocallyConstantInProof [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base algebraMapIff) (core : Core C)
    (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k)
    (hle : ∀ x, ValuationCondition_21 C t x → logLeNatAbs ((C.S x).finsuppStrictBound g) ≤ 0) : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0 := by
  have ht0Impl : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) ht0Impl (fun ⟨a, b⟩ => hz (valuationInProof_8 _ (hN z) a b)) h0 d, normRightCongrRight]
  have hV : ∀ x, ValuationCondition_21 C t x → existsMatrixTrace (C.S x) g t k ≤ 0 := fun x hx => by
    unfold existsMatrixTrace; rw [oneIdentity_83 hx, valueEqZero_15, max_self, mul_zero, sub_zero]; exact hle x hx
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => existsMatrixTrace (C.S z) g t k
  suffices existsMatrixTrace (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push Not at hpos
  obtain ⟨x, hx⟩ := existsValuationCondition_2 C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      existsMatrixTrace (C.S y) g t k = existsMatrixTrace (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ hyyImpl ih =>
      obtain ⟨d, d', he⟩ := hyyImpl
      have ny : ¬ ValuationCondition_21 C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := lenIdentity C he k hg0 ht0Impl (hT _) (hflatImpl y ny)
      rw [e, relativeInequalityAt_15 C k hg0 ht0Impl hmax hflatImpl ny hb hT hgl d, ih]; simp
  have := key x (relationGtEdge C _ _)
  have := hV x hx
  linarith

end Arithmetic.TwoAdicEighthPowers.StdElimCondition
end
end

/- Source module WronskianRatioBounds.BinaryPolynomial2 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := coordinateWronskian D a i j / (a i * a j)

def AlgebraMapMvPolynomialCondition (D : Derivation K F F) (a : Fin 4 → F) (mvPolynomialInProof : K) (polynomialMvPolynomial : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) = maxCoordinateValuation w a →
    w (la D a i j / algebraMap K F mvPolynomialInProof - algebraMap K F (polynomialMvPolynomial j - polynomialMvPolynomial i)) < 1
end

def binaryPolynomialBinaryPolynomial_4.subgroupEquiv_4 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → FourTermEighthPowers.SubMatrixRelEqCases D b → FourTermEighthPowers.firstPairValuationRatio w b < 1 →
  (FourTermEighthPowers.firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 ≤ X → FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b ≤ X → FourTermEighthPowers.univSup_4 D w δ b < X →
  FourTermEighthPowers.scaledMinorValuationRatio D w δ b 2 ^ 2 < X ∧ FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b < X

def binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a →
  FourTermEighthPowers.PostCarrier D w δ a ζ X → (∀ q, ¬ FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1) ∧ maxWronskianRatio D w a ^ 2 ≤ X

def binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a →
  FourTermEighthPowers.PostCarrier D w δ a ζ X → (∀ i, w (a i) = maxCoordinateValuation w a) →
  FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a ∧ maxWronskianRatio D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def binaryPolynomialBinaryPolynomial_4.ValuationCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, primrecSucc (S.w d g) = 0

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_3 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (mvPolynomialInProof : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a → InfDetFinDimData K S.finsuppStrictBound → Nonempty S.Dir →
  (∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) ^ 2 = X →
  ∃ polynomialMvPolynomial : Fin 4 → K, polynomialMvPolynomial 3 = 0 ∧ polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 ∧ (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) ∧
    AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial S.finsuppStrictBound ∧ ∀ d, AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial (S.w d)

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_4 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (mvPolynomialInProof : K)
  (polynomialMvPolynomial : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a → InfDetFinDimData K S.finsuppStrictBound →
  Nonempty S.Dir → (∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) ^ 2 = X → polynomialMvPolynomial 3 = 0 → polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 → (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) →
  AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial S.finsuppStrictBound → (∀ d, AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial (S.w d)) →
  (∃ w ∈ valuationInProof K (a 1 / a 3), S.finsuppStrictBound.IsEquiv w) →
  ‖polynomialMvPolynomial 1‖ = 1 ∧ (∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) ∧
  (∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j / a 3 ^ 2) ≤ S.finsuppStrictBound (algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1))) ∧
  S.finsuppStrictBound (coordinateWronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = polynomialMvPolynomial 2 / polynomialMvPolynomial 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.finsuppStrictBound (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.finsuppStrictBound (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.UnivSup -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem mulEqAdd_64 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * coordinateWronskian D c k l = c k * coordinateWronskian D c m l + c l * coordinateWronskian D c k m := by
  simp only [coordinateWronskian]; ring

theorem valuationMapNegEq (c : Fin 4 → F) (k l : Fin 4) : v (coordinateWronskian D c k l) = v (coordinateWronskian D c l k) := by
  have : coordinateWronskian D c k l = -coordinateWronskian D c l k := by simp only [coordinateWronskian]; ring
  rw [this, Valuation.map_neg]

theorem powIdentity_185 [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * coordinateWronskian D c 2 3 = c 0 ^ 7 * coordinateWronskian D c 0 3 - c 1 ^ 7 * coordinateWronskian D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination hD
  simp only [coordinateWronskian]
  linear_combination -(D (c 3)) * e + c 3 * h'

def univSup_11 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)

theorem univSupBound (c : Fin 4 → F) (k l : Fin 4) : v (coordinateWronskian D c k l) ≤ univSup_11 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem univSupIdentity_3 (c : Fin 4 → F) : ∃ k l, v (coordinateWronskian D c k l) = univSup_11 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem univSupIdentity_5 (c : Fin 4 → F) : maxWronskianRatio D v c = univSup_11 D v c / maxCoordinateValuation v c ^ 2 := rfl

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.DirEdge -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem powLePowLeftSuccLeSuccLe {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  rcases (multiplicativeIff ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem bLtA {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ logLeNatAbs b < logLeNatAbs a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((multiplicativeIff hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem mvPolynomialEqAdjoin (S : DualNumberInProof 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.finsuppStrictBound h = 0 ∨ logLeNatAbs (S.finsuppStrictBound h) < logLeNatAbs (S.finsuppStrictBound g)) :
    S.finsuppStrictBound (g + h) = S.finsuppStrictBound g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := bLtA ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.finsuppStrictBound.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (ltOfNotGeNotGeLt (S := S) d l)⟩

variable {base : Set F} {algebraMapIff : (F → F) → Set F}

theorem lenIdentity_3 (C : Complex 2 K F D base algebraMapIff) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (_hg0 : g ≠ 0) (_ht0Impl : t ≠ 0)
    (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d)) (h0 : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0) :
    ∃ len : ℝ, 0 < len ∧ existsMatrixTrace (C.S z') g t k =
      existsMatrixTrace (C.S z) g t k - len * (primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have etaleLam := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg etaleLam
  refine ⟨len, hlen, ?_⟩
  unfold existsMatrixTrace
  rw [eg, etaleLam, h0, max_self]
  rcases le_total 0 (primrecSucc ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ primrecSucc ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (primrecSucc ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem valueNonneg_416 (C : Complex 2 K F D base algebraMapIff) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d) ∧ t⁻¹ ∈ algebraMapIff ((C.S z).δ d))
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, PlaceImpl K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ lamToNNReal (C.S z) g t k d := by
  have matrixInProof_26 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lenIdentity C he k hg0 ht0Impl hT hflatImpl
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ lamToNNReal (C.S z) g t k d := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  · have rationalPointAlgebraicNumbersMem := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have addBoundMinpolyIdentity := (hR' t (hR t htbImpl).1).2.2
    have sumMemMulCommMem := (hR' t⁻¹ (hR t htbImpl).2).2.2
    rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 d)] at sumMemMulCommMem
    have : primrecSucc ((C.S z).w d t) = 0 := by omega
    unfold lamToNNReal; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact rationalPointAlgebraicNumbersMem
  · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
    have inlInrSubmodule := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨etaleLam, ht1Impl⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold lamToNNReal; rw [eg]
    rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
    · rw [ite_eq_right (not_lt.2 h.le)]
      have := ht1Impl (zLtOne (matrixInProof_26 d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at inlInrSubmodule
      simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [ite_eq_right (by rw [h]; exact lt_irrefl _)]
      have := ht1Impl (aLeOne (matrixInProof_26 d) (by rw [(C.S z).size, h]) (by rw [hflatImpl h d]))
      rw [max_eq_left this, one_pow] at inlInrSubmodule
      simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [ite_eq_left h, etaleLam]
      have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (matrixInProof_26 d) (by rw [(C.S z).size]; exact h))).le
      have := primrecSuccNonneg_6 (un _ (inv_ne_zero ht0Impl)) (hu1 _) (hi1 h1)
      rw [map_inv₀, primrecSuccIdentity_4 (un t ht0Impl)] at this
      have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) (by omega)
      rw [max_eq_right hDir_2] at inlInrSubmodule
      rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
      · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; omega

theorem minLePrimrecSucc_2 (C : Complex 2 K F D base algebraMapIff) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d))
    (h0 : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, PlaceImpl K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (primrecSucc ((C.S z).w d t)) ≤ primrecSucc ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lenIdentity_3 C he k hg0 ht0Impl hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push Not at h; nlinarith
    have h2 : 0 ≤ primrecSucc ((C.S z).w d g) - k * min 0 (primrecSucc ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have rationalPointAlgebraicNumbersMem := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have addBoundMinpolyIdentity := (hR' t (hR t htbImpl).1).2.2
    have : min 0 (primrecSucc ((C.S z).w d t)) = 0 := min_eq_left addBoundMinpolyIdentity
    rw [this, mul_zero]; exact rationalPointAlgebraicNumbersMem
  · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
    have inlInrSubmodule := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨etaleLam, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, etaleLam]
    rcases le_total 0 (primrecSucc (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (aLeOne (un t ht0Impl) (by rw [hu1]) h), one_pow] at inlInrSubmodule
      exact primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
    · rw [min_eq_right h]
      rw [max_eq_right (oneLeA (un t ht0Impl) (hu1 t) h)] at inlInrSubmodule
      rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
      · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; exact h'

theorem valueEqZero_910 (S : DualNumberInProof 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ lamToNNReal S g t k d) : ∀ d, lamToNNReal S g t k d = 0 := by
  have fg := S.fin g
  have finiteTypeEqSpec := S.fin t
  have fin : (Function.support fun d => lamToNNReal S g t k d).Finite := by
    refine (fg.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hd (by simp [lamToNNReal, h.1, h.2])
  have sum : ∑ᶠ d, lamToNNReal S g t k d = 0 := by
    unfold lamToNNReal
    by_cases h : 0 < logLeNatAbs (S.finsuppStrictBound t)
    · simp only [ite_eq_left h]
      rw [finsum_sub_distrib fg (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => primrecSucc (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [ite_eq_right h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section evalEqZero_3
variable (C : Complex 2 K F D base algebraMapIff) (submoduleInProof_94 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def submoduleInProof_415 (z : C.V) : ℝ := if submoduleInProof_94 (C.S z).δ0 = 0 then θ else existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k

structure FamImpl : Prop where
  tm : ∀ δ, submoduleInProof_94 δ ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ
  coeffIffRange : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → submoduleInProof_94 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) → u (submoduleInProof_94 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) = 0 ∨
    logLeNatAbs ((C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)) ≤ θ + k * max 0 (logLeNatAbs ((C.S z).finsuppStrictBound t))
end evalEqZero_3

variable {C : Complex 2 K F D base algebraMapIff} {submoduleInProof_94 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem submoduleIdentity_270 (hF : FamImpl C submoduleInProof_94 t k θ) {z : C.V} (h0 : submoduleInProof_94 (C.S z).δ0 ≠ 0)
    (hM : θ < existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d)) = (C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (submoduleInProof_94 ((C.S z).δ d)) = (C.S z).w d' (submoduleInProof_94 (C.S z).δ0) := by
  have := mvPolynomialEqAdjoin (C.S z) h0 (h := submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold existsMatrixTrace at hM; linarith)
  rwa [add_sub_cancel] at this

theorem submoduleLeMax_2 (hF : FamImpl C submoduleInProof_94 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : submoduleInProof_94 ((C.S z).δ d) ≠ 0) :
    existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k ≤ max (submoduleInProof_415 C submoduleInProof_94 t k θ z) θ := by
  have e : submoduleInProof_94 ((C.S z).δ d) = submoduleInProof_94 (C.S z).δ0 + (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) := by ring
  have nd : (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have filterEqOne := (C.S z).finsuppStrictBound.map_add (submoduleInProof_94 (C.S z).δ0) (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)
  rw [← e] at filterEqOne
  unfold submoduleInProof_415 existsMatrixTrace
  rcases max_cases ((C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0)) ((C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at filterEqOne
    by_cases h0 : submoduleInProof_94 (C.S z).δ0 = 0
    · rw [h0, map_zero] at filterEqOne; exact absurd (le_antisymm filterEqOne zero_le) nd
    · rw [ite_eq_right h0]
      have := powLePowLeftSuccLeSuccLe nd ((Valuation.ne_zero_iff _).2 h0) filterEqOne
      exact le_max_of_le_left (by linarith)
  · rw [hm] at filterEqOne
    have aEqZero_2 : (C.S z).finsuppStrictBound (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at filterEqOne; exact nd (le_antisymm filterEqOne zero_le)
    have l1 := powLePowLeftSuccLeSuccLe nd aEqZero_2 filterEqOne
    rcases hF.cl z d with h | h
    · exact absurd h aEqZero_2
    · exact le_max_of_le_right (by linarith)

theorem submoduleIdentity_130 (hF : FamImpl C submoduleInProof_94 t k θ) {z : C.V} (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hM : θ < submoduleInProof_415 C submoduleInProof_94 t k θ z) (hmax : ∀ z', submoduleInProof_415 C submoduleInProof_94 t k θ z' ≤ submoduleInProof_415 C submoduleInProof_94 t k θ z) :
    (∀ d, lamToNNReal (C.S z) (submoduleInProof_94 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → submoduleInProof_415 C submoduleInProof_94 t k θ z' = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
  have h0 : submoduleInProof_94 (C.S z).δ0 ≠ 0 := fun h => by unfold submoduleInProof_415 at hM; rw [ite_eq_left h] at hM; exact lt_irrefl _ hM
  have mulBoundInProof_3 : submoduleInProof_415 C submoduleInProof_94 t k θ z = existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k := by unfold submoduleInProof_415; rw [ite_eq_right h0]
  rw [mulBoundInProof_3] at hM hmax
  have cd := submoduleIdentity_270 hF h0 hM
  have nd : ∀ d, submoduleInProof_94 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k = existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k := fun d => by
    unfold existsMatrixTrace; rw [(cd d).1]
  have signIdentity : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → existsMatrixTrace (C.S z') (submoduleInProof_94 ((C.S z).δ d)) t k ≤ existsMatrixTrace (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have hPowEqDivDiv : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, hPowEqDivDiv]
    refine (submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ lamToNNReal (C.S z) (submoduleInProof_94 (C.S z).δ0) t k d := fun d => by
    have := valueNonneg_416 C d k (nd d) ht0Impl htbImpl (hF.tm _) hflatImpl (signIdentity d)
      (fun R hR hR' => hF.coeffIffRange R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold lamToNNReal at this ⊢; rwa [(cd d).2 d] at this
  have zero := valueEqZero_910 (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (mulBoundInProof_3 ▸ hmax z') ?_⟩
  have hPowEqDivDiv : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := lenIdentity C he k (nd d) ht0Impl (hF.tm _) hflatImpl
  have hz0Impl : lamToNNReal (C.S z) (submoduleInProof_94 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold lamToNNReal at this ⊢; rwa [(cd d).2 d]
  rw [hz0Impl, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd d)
  rw [← hPowEqDivDiv, e] at this
  rw [mulBoundInProof_3]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem valuationConditionEqSubmodule (hF : FamImpl C submoduleInProof_94 t k θ) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < submoduleInProof_415 C submoduleInProof_94 t k θ z) (hmax : ∀ z', submoduleInProof_415 C submoduleInProof_94 t k θ z' ≤ submoduleInProof_415 C submoduleInProof_94 t k θ z) {x0 : C.V} (hx0 : ValuationCondition_21 C t x0) :
    ∃ x, ValuationCondition_21 C t x ∧ submoduleInProof_415 C submoduleInProof_94 t k θ x = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, ValuationCondition_21 C t x ∧ submoduleInProof_415 C submoduleInProof_94 t k θ x = submoduleInProof_415 C submoduleInProof_94 t k θ z) ∨ submoduleInProof_415 C submoduleInProof_94 t k θ y = submoduleInProof_415 C submoduleInProof_94 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ hyyImpl ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hvImpl : ValuationCondition_21 C t y
        · exact Or.inl ⟨y, hvImpl, h⟩
        · obtain ⟨d, d', he⟩ := hyyImpl
          right
          have := (submoduleIdentity_130 hF ht0Impl htbImpl (hflatImpl y hvImpl) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (relationGtEdge C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem oneLeSub_2 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (c : K) : 1 ≤ w (t - (algebraMap K F) c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      ite_eq_right one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w ((algebraMap K F) ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, ite_eq_right one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : DualNumberInProof 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (phiInProof_4 : logLeNatAbs (S.finsuppStrictBound A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ logLeNatAbs (S.finsuppStrictBound B) ≤ M) (hs : S.finsuppStrictBound (A + B) ≤ 1) : B ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound B) = M := by
  have maxCoordinateValuation : S.finsuppStrictBound A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.finsuppStrictBound B = 0 ∨ logLeNatAbs (S.finsuppStrictBound B) < logLeNatAbs (S.finsuppStrictBound A) := by
    by_cases b0Impl : B = 0
    · exact Or.inl (by rw [b0Impl, map_zero])
    · right; rcases hB with h | h
      · exact absurd h b0Impl
      · rw [phiInProof_4]; exact lt_of_le_of_ne h fun e => hc ⟨b0Impl, e⟩
  have := (mvPolynomialEqAdjoin S hA lt).1
  rw [this] at hs
  have := valueNonpos_10 maxCoordinateValuation hs
  linarith

theorem analyticAtMatrix {hMap_316 : (F → F) → F} (hF : FamImpl C submoduleInProof_94 t 3 θ) (hF' : FamImpl C hMap_316 t 3 θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    (htbImpl : t ∈ base) {x : C.V} (hx : ValuationCondition_21 C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, submoduleInProof_415 C submoduleInProof_94 t 3 θ z ≤ M) (hY' : ∀ z, submoduleInProof_415 C hMap_316 t 3 θ z ≤ M)
    (hat : submoduleInProof_415 C submoduleInProof_94 t 3 θ x = M ∨ submoduleInProof_415 C hMap_316 t 3 θ x = M)
    (hs : (C.S x).finsuppStrictBound (t ^ 7 * submoduleInProof_94 (C.S x).δ0 + hMap_316 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.finsuppStrictBound t = 1 := oneIdentity_83 hx
  have analyticAtInProof : logLeNatAbs (S.finsuppStrictBound t) = 0 := by rw [t1, valueEqZero_15]
  have matrixInProof_26 : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  have hUnfoldIdentity_30 : ∀ g : F, existsMatrixTrace S g t 3 = logLeNatAbs (S.finsuppStrictBound g) := fun g => by unfold existsMatrixTrace; rw [analyticAtInProof, max_self, mul_zero, sub_zero]
  have submoduleZMod : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → submoduleInProof_415 C G t 3 θ x = logLeNatAbs (S.finsuppStrictBound (G S.δ0)) := fun G h => by
    unfold submoduleInProof_415; rw [ite_eq_right h, hUnfoldIdentity_30]
  have pairIdentity : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ logLeNatAbs (S.finsuppStrictBound (G S.δ0)) ≤ submoduleInProof_415 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (submoduleZMod G h).ge
  have submoduleIffSubalgebra : ∀ g : F, S.finsuppStrictBound (t ^ 7 * g) = S.finsuppStrictBound g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨ContainsSpecialLinearPtsCondition, FactorsThroughIffModuleFiniteTheory, hSubmodule_29, hSubmodule_33⟩ : submoduleInProof_94 S.δ0 ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound (submoduleInProof_94 S.δ0)) = M ∧ hMap_316 S.δ0 ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound (hMap_316 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : submoduleInProof_94 S.δ0 ≠ 0 := fun e => by unfold submoduleInProof_415 at h; rw [ite_eq_left e] at h; linarith
      have hm : logLeNatAbs (S.finsuppStrictBound (submoduleInProof_94 S.δ0)) = M := by rw [← submoduleZMod _ h0]; exact h
      have := both S (A := t ^ 7 * submoduleInProof_94 S.δ0) (B := hMap_316 S.δ0) (mul_ne_zero (pow_ne_zero _ ht0Impl) h0) (by rw [submoduleIffSubalgebra, hm]) hM
        (by rcases pairIdentity hMap_316 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : hMap_316 S.δ0 ≠ 0 := fun e => by unfold submoduleInProof_415 at h; rw [ite_eq_left e] at h; linarith
      have hm : logLeNatAbs (S.finsuppStrictBound (hMap_316 S.δ0)) = M := by rw [← submoduleZMod _ h0]; exact h
      have := both S (A := hMap_316 S.δ0) (B := t ^ 7 * submoduleInProof_94 S.δ0) h0 hm hM
        (by rcases pairIdentity submoduleInProof_94 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [submoduleIffSubalgebra]; exact e.trans (hY x))) (by rwa [add_comm])
      have ContainsSpecialLinearPtsCondition : submoduleInProof_94 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨ContainsSpecialLinearPtsCondition, by rw [← submoduleIffSubalgebra]; exact this.2, h0, hm⟩
  have updateBound : ∀ (G : (F → F) → F), FamImpl C G t 3 θ → G S.δ0 ≠ 0 → logLeNatAbs (S.finsuppStrictBound (G S.δ0)) = M →
      (∀ z, submoduleInProof_415 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (primrecSucc (S.w d t)) ≤ primrecSucc (S.w d (G S.δ0)) := by
    intro G hG g0Impl intermediateFieldInProof_7 hGLeMul d
    have hM' : θ < existsMatrixTrace S (G S.δ0) t 3 := by rw [hUnfoldIdentity_30, intermediateFieldInProof_7]; linarith
    have cd := submoduleIdentity_270 hG g0Impl hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact g0Impl ((Valuation.zero_iff _).1 this.symm)
    have := minLePrimrecSucc_2 C d 3 nd ht0Impl htbImpl ⟨(hG.tm _).1, (hG.tm _).2.1⟩ analyticAtInProof (fun z' d' he => by
        have hPowEqDivDiv : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [hPowEqDivDiv]
        refine (submoduleLeMax_2 hG z' d' (hPowEqDivDiv ▸ nd)).trans (max_le (hGLeMul z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← hPowEqDivDiv, hUnfoldIdentity_30, (cd d).1, intermediateFieldInProof_7])
      (fun R hR hR' => hG.coeffIffRange R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have hRatFuncIdentity := updateBound submoduleInProof_94 hF ContainsSpecialLinearPtsCondition FactorsThroughIffModuleFiniteTheory hY
  have hUpdateBoundIdentity := updateBound hMap_316 hF' hSubmodule_29 hSubmodule_33 hY'
  have ackGt : ∀ d, primrecSucc (S.w d (hMap_316 S.δ0)) = 7 * primrecSucc (S.w d t) + primrecSucc (S.w d (submoduleInProof_94 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * submoduleInProof_94 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ ht0Impl) ContainsSpecialLinearPtsCondition)
    have b0Impl : S.w d (hMap_316 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 hSubmodule_29
    have elimSubmodule : primrecSucc (S.w d (t ^ 7 * submoduleInProof_94 S.δ0)) = 7 * primrecSucc (S.w d t) + primrecSucc (S.w d (submoduleInProof_94 S.δ0)) := by
      rw [map_mul, map_pow, primrecSuccIdentity (pow_ne_zero _ (matrixInProof_26 d)) ((Valuation.ne_zero_iff _).2 ContainsSpecialLinearPtsCondition), primrecSuccIdentity_2 (matrixInProof_26 d)]; push_cast; ring
    rw [← elimSubmodule]
    by_contra hNeInProof
    have la : logLeNatAbs (S.w d (t ^ 7 * submoduleInProof_94 S.δ0)) = M := by rw [S.size, submoduleIffSubalgebra, FactorsThroughIffModuleFiniteTheory]
    have lb : logLeNatAbs (S.w d (hMap_316 S.δ0)) = M := by rw [S.size, hSubmodule_33]
    have hsdImpl : logLeNatAbs (S.w d (t ^ 7 * submoduleInProof_94 S.δ0 + hMap_316 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * submoduleInProof_94 S.δ0 + hMap_316 S.δ0 = 0
      · rw [z0, map_zero]; simp [logLeNatAbs]
      · exact valueNonpos_10 ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * submoduleInProof_94 S.δ0) ≠ S.w d (hMap_316 S.δ0) from fun e => hNeInProof (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at hsdImpl; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at hsdImpl; linarith
  have some : ∃ d, primrecSucc (S.w d t) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := S.regular t fun d => aLeOne (matrixInProof_26 d) (by rw [S.size, analyticAtInProof]) (by rw [h d])
    exact not_lt.2 (oneLeSub_2 hx c) hc
  have nonneg : ∀ d, 0 ≤ primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t) := fun d => by
    have := hRatFuncIdentity d; have := hUpdateBoundIdentity d; have := ackGt d
    rcases le_total 0 (primrecSucc (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have submoduleZMod_11 := S.fin (hMap_316 S.δ0)
  have finiteTypeEqSpec := S.fin t
  have fin : (Function.support fun d => primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t)).Finite := by
    refine (submoduleZMod_11.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (primrecSucc (S.w d (hMap_316 S.δ0)) - 5 * primrecSucc (S.w d t)) = 0 := by
    rw [finsum_sub_distrib submoduleZMod_11 (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => primrecSucc (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := hRatFuncIdentity d; have := hUpdateBoundIdentity d; have := ackGt d
  rcases le_total 0 (primrecSucc (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem submoduleBound_50 {hMap_316 : (F → F) → F} (hF : FamImpl C submoduleInProof_94 t 3 θ) (hF' : FamImpl C hMap_316 t 3 θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    (htbImpl : t ∈ base) (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : ValuationCondition_21 C t x0)
    (hs : ∀ x, ValuationCondition_21 C t x → (C.S x).finsuppStrictBound (t ^ 7 * submoduleInProof_94 (C.S x).δ0 + hMap_316 (C.S x).δ0) ≤ 1) :
    ∀ z, submoduleInProof_415 C submoduleInProof_94 t 3 θ z ≤ 0 ∧ submoduleInProof_415 C hMap_316 t 3 θ z ≤ 0 := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z)
  have hY : ∀ z', submoduleInProof_415 C submoduleInProof_94 t 3 θ z' ≤ max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', submoduleInProof_415 C hMap_316 t 3 θ z' ≤ max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push Not at hM
  rcases max_choice (submoduleInProof_415 C submoduleInProof_94 t 3 θ z) (submoduleInProof_415 C hMap_316 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := valuationConditionEqSubmodule hF ht0Impl htbImpl hflatImpl (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact analyticAtMatrix hF hF' hθ ht0Impl htbImpl hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := valuationConditionEqSubmodule hF' ht0Impl htbImpl hflatImpl (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact analyticAtMatrix hF hF' hθ ht0Impl htbImpl hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (wIdentity_5 : logLeNatAbs (w g) = 0) (tendstoGtAtTop_10 : logLeNatAbs (w t) = 0)
    (ho : k * min 0 (primrecSucc (w t)) ≤ primrecSucc (w g)) : w g ≤ max 1 (w t) ^ k := by
  have genIdentity : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have matrixInProof_26 : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (primrecSucc (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (aLeOne matrixInProof_26 tendstoGtAtTop_10.le h), one_pow]
    exact aLeOne genIdentity wIdentity_5.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (oneLeA matrixInProof_26 tendstoGtAtTop_10 h)]
    refine (multiplicativeIff genIdentity (pow_ne_zero _ matrixInProof_26)).2 (Or.inr ⟨by rw [subEqCard_2 matrixInProof_26, tendstoGtAtTop_10, wIdentity_5, mul_zero], ?_⟩)
    rw [primrecSuccIdentity_2 matrixInProof_26]; exact ho

theorem submoduleLeMax (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    {x : C.V} (hx : ValuationCondition_21 C t x) (d : (C.S x).Dir) :
    (C.S x).w d (submoduleInProof_94 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).finsuppStrictBound t = 1 := oneIdentity_83 hx
  have analyticAtInProof : logLeNatAbs ((C.S x).finsuppStrictBound t) = 0 := by rw [t1, valueEqZero_15]
  have hUnfoldIdentity_30 : ∀ g : F, existsMatrixTrace (C.S x) g t k = logLeNatAbs ((C.S x).finsuppStrictBound g) := fun g => by unfold existsMatrixTrace; rw [analyticAtInProof, max_self, mul_zero, sub_zero]
  by_cases g0Impl : submoduleInProof_94 (C.S x).δ0 = 0
  · rw [g0Impl, map_zero]; exact zero_le
  have hl : logLeNatAbs ((C.S x).finsuppStrictBound (submoduleInProof_94 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold submoduleInProof_415 at this; rw [ite_eq_right g0Impl, hUnfoldIdentity_30] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (oneStrictBound_2 (S := C.S x) d (zLtOne ((Valuation.ne_zero_iff _).2 g0Impl) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < existsMatrixTrace (C.S x) (submoduleInProof_94 (C.S x).δ0) t k := by rw [hUnfoldIdentity_30, h]; exact hθ
    have cd := submoduleIdentity_270 hF g0Impl hM'
    have nd : submoduleInProof_94 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact g0Impl    ((Valuation.zero_iff _).1 this.symm)
    have := minLePrimrecSucc_2 C d k nd ht0Impl htbImpl ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ analyticAtInProof (fun z' d' he => by
        have hPowEqDivDiv : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [hPowEqDivDiv]
        refine (submoduleLeMax_2 hF z' d' (hPowEqDivDiv ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← hPowEqDivDiv, hUnfoldIdentity_30, (cd d).1, h])
      (fun R hR hR' => hF.coeffIffRange R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv g0Impl ht0Impl (by rw [(C.S x).size, h]) (by rw [(C.S x).size, analyticAtInProof]) this

end Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition
end
end

/- Source module TwoAdicOcticApproximation.PairedWronskianRatio -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
def pairedWronskianRatio (g : (subringInProof_32 K t)) : ℝ := isUnitIffEval K t g
def subgroupEquiv (k : ℕ) (g : (subringInProof_32 K t)) : Prop := (g : F) ∈ placeMax K t k
def toSubringInProof (c : K) (h : ‖c‖ ≤ 1) : (subringInProof_32 K t) := ⟨(algebraMap K F) c, (ofRealEqComapIdentity c).le.trans h⟩
variable {f g c : subringInProof_32 K t} {r s : ℝ} {j k : ℕ}
theorem toSubringInProof_4 (c : K) (h : ‖c‖ ≤ 1) : addSubgroupLam (toSubringInProof c h : (subringInProof_32 K t)) := ⟨c, rfl⟩
theorem nonnegativeEqNorm (c : K) (h : ‖c‖ ≤ 1) : pairedWronskianRatio (toSubringInProof c h : (subringInProof_32 K t)) = ‖c‖ := ofRealEqComapIdentity c
theorem isOfFinOrderLeSpan (g : (subringInProof_32 K t)) : 0 ≤ pairedWronskianRatio g := valueNonneg_64 _
theorem succGt (g : (subringInProof_32 K t)) : pairedWronskianRatio g ≤ 1 := g.2
theorem nonnegativeEqOne : pairedWronskianRatio (1 : (subringInProof_32 K t)) = 1 := ackMembershipIdentity_3
theorem evalEqZero_25 : pairedWronskianRatio (0 : (subringInProof_32 K t)) = 0 := integralIdentityEq
theorem nonnegativeIdentity (g : (subringInProof_32 K t)) : pairedWronskianRatio (-g) = pairedWronskianRatio g := normIdentityLeAntisymmEq _
theorem primrecSuccNonneg_2 (g : (subringInProof_32 K t)) (n : ℕ) : pairedWronskianRatio (g ^ n) = pairedWronskianRatio g ^ n := powIdentity_100 _ n
theorem nonnegativePos (h : g ≠ 0) : 0 < pairedWronskianRatio g := lt_of_not_ge fun a => h (Subtype.ext (gEqZero_8 a))
theorem nonnegativeNeZero (h : 0 < pairedWronskianRatio g) : g ≠ 0 := by rintro rfl; exact h.ne' evalEqZero_25
theorem primrecSuccNonneg_3 (f g : (subringInProof_32 K t)) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio f * pairedWronskianRatio g := mulMemNonunits_2 _ _
theorem nonnegativeBound (f g : (subringInProof_32 K t)) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio f := (primrecSuccNonneg_3 f g).trans (mul_le_of_le_one_right (isOfFinOrderLeSpan f) (succGt g))
theorem nonnegativeBound_3 (f g : (subringInProof_32 K t)) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio g := mul_comm g f ▸ nonnegativeBound g f
theorem addGt_3 (a : pairedWronskianRatio f ≤ r) (b : pairedWronskianRatio g ≤ r) : pairedWronskianRatio (f + g) ≤ r := ad a b
theorem nonnegativeLtR (a : pairedWronskianRatio f < r) (b : pairedWronskianRatio g < r) : pairedWronskianRatio (f + g) < r := addLtR a b
theorem nonnegativeLeR (a : pairedWronskianRatio f ≤ r) (b : pairedWronskianRatio g ≤ r) : pairedWronskianRatio (f - g) ≤ r := constantCoeffEqAdd a b
theorem nonnegativeLtR_2 (a : pairedWronskianRatio f < r) (b : pairedWronskianRatio g < r) : pairedWronskianRatio (f - g) < r := subLtR a b
theorem nonnegativeIdentity_2 (a : pairedWronskianRatio (f - g) < pairedWronskianRatio g) : pairedWronskianRatio f = pairedWronskianRatio g := by
  refine le_antisymm (by simpa using addGt_3 a.le (le_refl (pairedWronskianRatio g))) (le_of_not_gt fun b => ?_)
  simpa using nonnegativeLtR_2 b a
theorem addSubgroupLam.primrecSuccNonneg_3 (h : addSubgroupLam c) (g : (subringInProof_32 K t)) : pairedWronskianRatio (c * g) = pairedWronskianRatio c * pairedWronskianRatio g := by
  obtain ⟨k, e⟩ := h
  show isUnitIffEval K t (c * g) = isUnitIffEval K t c * isUnitIffEval K t g
  rw [e, placeEq, ofRealEqComapIdentity]
theorem addSubgroupLam.valuationStrictBound_2 (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio g < 1) : pairedWronskianRatio (c * g) < pairedWronskianRatio c := by
  rw [h.primrecSuccNonneg_3]; exact mul_lt_of_lt_one_right (nonnegativePos h0) a
theorem addSubgroupLam.nonnegativeLtOne (h : addSubgroupLam c) (a : pairedWronskianRatio (c * g) < pairedWronskianRatio c) : pairedWronskianRatio g < 1 := by
  rw [h.primrecSuccNonneg_3] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (isOfFinOrderLeSpan c) b)
theorem addSubgroupLam.existsCharZeroIsAlgClosed (a : addSubgroupLam f) : addSubgroupLam (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem addSubgroupLam.aevalIff : addSubgroupLam (0 : (subringInProof_32 K t)) := ⟨0, by simp⟩
theorem addSubgroupLam.contDiffAtEqFderiv_2 (n : ℕ) [n.AtLeastTwo] : addSubgroupLam (OfNat.ofNat n : (subringInProof_32 K t)) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (subringInProof_32 K t).subtype n⟩
theorem nonnegativeEqNorm_2 : pairedWronskianRatio (2 : (subringInProof_32 K t)) = ‖(2 : K)‖ := by
  rw [← normIdentity_66 (t := t)]; exact congrArg _ (map_ofNat (subringInProof_32 K t).subtype 2)
theorem nonnegativeIdentity_4 (g : (subringInProof_32 K t)) : ∃ c : (subringInProof_32 K t), addSubgroupLam c ∧ pairedWronskianRatio c = pairedWronskianRatio g := by
  obtain ⟨c, e⟩ := normIdentity_40 (K := K) (t := t) g
  exact ⟨toSubringInProof c (e ▸ g.2), toSubringInProof_4 _ _, (nonnegativeEqNorm _ _).trans e.symm⟩
theorem primrecSuccNonneg_4 (f g : (subringInProof_32 K t)) : ∃ c : (subringInProof_32 K t), addSubgroupLam c ∧ pairedWronskianRatio c = max (pairedWronskianRatio f) (pairedWronskianRatio g) := by
  rcases max_choice (pairedWronskianRatio f) (pairedWronskianRatio g) with a | a <;> rw [a] <;> exact nonnegativeIdentity_4 _
theorem addSubgroupLam.mulIdentity_10 (h : addSubgroupLam c) (a : pairedWronskianRatio g ≤ pairedWronskianRatio c) : ∃ r, g = c * r ∧ (addSubgroupLam g → addSubgroupLam r) ∧ ∀ k, subgroupEquiv k g → subgroupEquiv k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (gEqZero_8 (a.trans evalEqZero_25.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := nonnegativePos h0
  obtain ⟨k, e⟩ := h
  have e' : pairedWronskianRatio c = ‖k‖ := by rw [pairedWronskianRatio, e, ofRealEqComapIdentity]
  have mvPolynomialInProof : (algebraMap K F) k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / (algebraMap K F) k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => placeMax.evalLePow h k⟩
  · show isUnitIffEval K t _ ≤ 1
    rw [prodIdentity_29, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / (algebraMap K F) k)
    rw [e, mul_div_cancel₀ _ mvPolynomialInProof]
  · show (g : F) / (algebraMap K F) k = _
    rw [hb, map_div₀]
theorem addSubgroupLam.pNeNatDegree [IsAlgClosed K] (h : addSubgroupLam c) {n : ℕ} (hn : 0 < n) : ∃ r : (subringInProof_32 K t), addSubgroupLam r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← ofRealEqComapIdentity (t := t), ← e]; exact c.2
  refine ⟨toSubringInProof b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), toSubringInProof_4 _ _, Subtype.ext ?_⟩
  show ((algebraMap K F) b) ^ n = c
  rw [← map_pow, hb, e]
theorem subgroupEquiv.distBound_5 (h : addSubgroupLam c) : subgroupEquiv 0 c := by obtain ⟨k, e⟩ := h; rw [subgroupEquiv, e]; exact placeMax.c k
theorem subgroupEquiv.sumIffAeval : subgroupEquiv 1 (sumIffAeval K t) := placeMax.sumIffAeval
theorem subgroupEquiv.mono (a : subgroupEquiv j g) (e : j ≤ k) : subgroupEquiv k g := placeMax.mono a e
theorem subgroupEquiv.add (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (max j k) (f + g) := placeMax.add a b
theorem subgroupEquiv.intermediateFieldGt (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (max j k) (f - g) := placeMax.intermediateFieldGt a b
theorem subgroupEquiv.existsCharZeroIsAlgClosed (a : subgroupEquiv j f) : subgroupEquiv j (-f) := placeMax.existsCharZeroIsAlgClosed a
theorem subgroupEquiv.mul (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (j + k) (f * g) := placeMax.mul a b
theorem subgroupEquiv.pow (a : subgroupEquiv j f) (n : ℕ) : subgroupEquiv (j * n) (f ^ n) := placeMax.pow a n
theorem KillingFormToSubmoduleCondition.z (R : KillingFormToSubmoduleCondition K t) (a : pairedWronskianRatio g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem KillingFormToSubmoduleCondition.nz (R : KillingFormToSubmoduleCondition K t) (h : addSubgroupLam c) (a : pairedWronskianRatio c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.hOneStrictBound c h x z).ne a
theorem tailGt (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : (subringInProof_32 K t) →+* B), ∀ g, φ g = 0 ↔ pairedWronskianRatio g < r :=
  ⟨(subringInProof_32 K t) ⧸ idealInProof_4 K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

/-- The subtype map of the bounded subring respects finite sums. -/
private theorem boundedSum {n : ℕ} (a : Fin n → subringInProof_32 K t) :
    ((∑ i, a i : subringInProof_32 K t) : F) = ∑ i, (a i : F) :=
  map_sum (subringInProof_32 K t).subtype a Finset.univ

theorem aevalEqZero_4 (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → (subringInProof_32 K t)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ isUnitIffEval K t (∑ i, (algebraMap K F) (c i) * f i) := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (valueNonneg_64 _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : pairedWronskianRatio (∑ i, toSubringInProof _ (q i) * f i) < 1 := by
    have : ((∑ i, toSubringInProof _ (q i) * f i : (subringInProof_32 K t)) : F) = (∑ i, (algebraMap K F) (c i) * f i) / (algebraMap K F) (c m) := by
      rw [boundedSum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show (algebraMap K F) (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [pairedWronskianRatio, this, prodIdentity_29, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (toSubringInProof_4 _ (q m)) ?_ x (h _ (fun i => KillingFormToSubmoduleCondition.comapIdentity (toSubringInProof_4 _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [nonnegativeEqNorm, div_self (norm_pos_iff.1 p), norm_one]
theorem nonnegativeBound_9 (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → (subringInProof_32 K t)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → (subringInProof_32 K t)) (hc : ∀ i, addSubgroupLam (c i)) (i : Fin n) : pairedWronskianRatio (c i) ≤ pairedWronskianRatio (∑ i, c i * f i) := by
  choose k hk using hc
  have := aevalEqZero_4 R f x h k i
  rw [pairedWronskianRatio, pairedWronskianRatio, hk, ofRealEqComapIdentity, boundedSum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → (subringInProof_32 K t))
    (hf : ∀ i, subgroupEquiv k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : subgroupEquiv k g) :
    ∃ c : Fin n → (subringInProof_32 K t), (∀ i, addSubgroupLam (c i) ∧ pairedWronskianRatio (c i) ≤ pairedWronskianRatio g) ∧ ∀ (π s : (subringInProof_32 K t)) (c' : Fin n → (subringInProof_32 K t)), addSubgroupLam π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, addSubgroupLam (c' i)) → pairedWronskianRatio (s - ∑ i, c' i * f i) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, sqrtBoundLeRfl (f i).2⟩)
    fun c a i => (aevalEqZero_4 R f x h c i).trans_lt (a.isUnitIffEval h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ pairedWronskianRatio g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (isOfFinOrderLeSpan g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (leRflSqrtBound (by
      have : ((g : F) - ∑ j, (algebraMap K F) (c j) * f j) / (algebraMap K F) (c i) - ∑ j, (algebraMap K F) (-c j / c i) * f j = g / (algebraMap K F) (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, prodIdentity_29, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => toSubringInProof (c i) ((b i).trans (succGt g)), fun i => ⟨toSubringInProof_4 _ _, (nonnegativeEqNorm _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : (algebraMap K F) p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, (algebraMap K F) (c j) * f j = (algebraMap K F) p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, boundedSum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (leRflSqrtBound (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [pairedWronskianRatio, AddSubgroupClass.coe_sub, boundedSum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : pairedWronskianRatio (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [pairedWronskianRatio, hk, ofRealEqComapIdentity]; exact this i), zero_mul]
  simpa using nonnegativeLtR a z

end Arithmetic.TwoAdicEighthPowers
end
end
