import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.EpsDetFinThree -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace submoduleInProof_372


theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem eqOrNeZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.finsuppStrictBound y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := withZeroNeZeroIffExistsLt hx0 hy0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact xLtY hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem eRealLeDeg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * maxCoordinateValuation (S.w d) a ^ k ≤ e d ∧ S.finsuppStrictBound (g - H) < S.finsuppStrictBound g) :
    ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := eqOrNeZeroLtIffLt S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem univEqMax_6 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem oneIdentity_198 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem finCasesMaxCommEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation v (equivPermLam k c) = maxCoordinateValuation v c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_6, max_comm, max_left_comm]

theorem oneIdentityMaxIdentityEq {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, maxCoordinateValuation, univEqMax_6, hζ, max_comm, max_left_comm]

def equivPerm_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = maxCoordinateValuation v c then equivPerm_6 D δ c else if v (c 2) = maxCoordinateValuation v c then equivPerm_8 D δ c
  else equivPerm_8 D δ ![c 0, c 2, c 1, c 3]

theorem derivativeEqEquivPerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : derivativeInProof_2 D v δ c = maxCoordinateValuation v c * v (equivPerm_51 D v δ c) := by
  unfold derivativeInProof_2 equivPerm_51; split_ifs <;> rfl

theorem univSupEqDerivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, univSup_4 D v δ c = derivativeInProof_2 D v δ (equivPermLam k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => derivativeInProof_2 D v δ (equivPermLam k c))
  exact ⟨k, hk⟩


theorem primrecSuccBound_7 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (h : x ≤ y) :
    primrecSucc y ≤ primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem xEqY_72 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem leSupMemUnivLe_10 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ maxCoordinateValuation v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem powIdentity_673 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (primesInProof_23 : E < S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hle : ∀ d, e d ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hform : ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) :
    S.w d (a i) = maxCoordinateValuation (S.w d) a ∧ e d = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by
  have inlInr : S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le primesInProof_23)
  have hg : g ≠ 0 := by
    rintro rfl
    exact inlInr (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.finsuppStrictBound (g * a i ^ k) = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by rw [map_mul, map_pow, hi]
  have hPrimrecSuccIdentity_6 : primrecSucc (S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k) = 0 := by rw [← hw0]; exact S.hPrimrecSuccEqZero _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * maxCoordinateValuation (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (leSupMemUnivLe_10 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := fun d =>
    le_trans (hM d) (le_trans (hform d) (max_le (hle d) primesInProof_23.le))
  have hpos : ∀ d, 0 ≤ primrecSucc (S.w d (g * a i ^ k)) := by
    intro d
    have h := primrecSuccBound_7 ((Valuation.ne_zero_iff _).mpr hgi) inlInr
      (by rw [S.size, hw0]) (hP d)
    rwa [hPrimrecSuccIdentity_6] at h
  have hzeroImpl : ∀ d, primrecSucc (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra hNeInProof
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using hNeInProof
    exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k :=
    xEqY_72 ((Valuation.ne_zero_iff _).mpr hgi) inlInr (by rw [S.size, hw0])
      (by rw [hzeroImpl, hPrimrecSuccIdentity_6])
  have hMN : S.w d g * maxCoordinateValuation (S.w d) a ^ k = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k :=
    le_antisymm (le_trans (hform d) (max_le (hle d) primesInProof_23.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (leSupMemUnivLe_10 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * maxCoordinateValuation (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := hform d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr primesInProof_23)

theorem powIdentity_530 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (_hE : primrecSucc E = 0) (primesInProof_23 : E < S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hle : ∀ d, e d ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hform : ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (e d) E) :
    ¬ MatrixAlgCondition S a ∧ ∀ d, e d = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (powIdentity_673 S a ha e E g k hk primesInProof_23 hle hform i hi d).1]
      exact div_le_one_of_le₀ (leSupMemUnivLe_10 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    exact (powIdentity_673 S a ha e E g k hk primesInProof_23 hle hform i hi.symm d).2

theorem subEqSuccAbove {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        coordinateWronskian D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem powBoundInProof_1536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (coordinateWronskian D a i j) ≤ maxWronskianRatio D v a * maxCoordinateValuation v a ^ 2 := by
  by_cases h0 : maxCoordinateValuation v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ maxCoordinateValuation v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [coordinateWronskian, ha]
  · rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem mulLePow_129 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤ v 2 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ maxCoordinateValuation v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (coordinateWronskian D a j l)
      ≤ (v 2 * maxCoordinateValuation v a) * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (powBoundInProof_1536 D v a j l)
    _ = v 2 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem subLePow_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k) ≤ v 8 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by
  rw [subEqSuccAbove D δ δ' φ a k, Valuation.map_mul]
  have h8Impl : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [h8Impl, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (mulLePow_129 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact mulLePow_129 D v δ δ' φ a h _ _ _

theorem existsMemEqSupUniv {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < maxCoordinateValuation v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : maxCoordinateValuation v a = v (a k) := hk
  have hkj : k = j := by
    by_contra hNeInProof
    exact lt_irrefl _ (hN ▸ h k hNeInProof)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem unfoldDivLtOneLt {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < maxCoordinateValuation v a) (q : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) :
    v (subMemSubmodule a ζ q 0) < maxCoordinateValuation v a ∧ v (subMemSubmodule a ζ q 1) < maxCoordinateValuation v a := by
  unfold firstPairValuationRatio at hq
  rw [oneIdentityMaxIdentityEq v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem qIdentity_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) (hq' : firstPairValuationRatio v (subMemSubmodule a ζ q') < 1) : q = q' := by
  have hz := oneIdentity_198 v hζ
  have hN : 0 < maxCoordinateValuation v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := unfoldDivLtOneLt v a hz hN q hq
  have h' := unfoldDivLtOneLt v a hz hN q' hq'
  have key := existsMemEqSupUniv v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem charZeroInProof_11 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem oneBound_314 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem powEqEquivPerm_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * coordinateWronskian D a 2 3 - a 0 ^ 7 * a 3 * coordinateWronskian D a 0 1 = eighthPowerDifference a * coordinateWronskian D a 1 3 := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at hD
    linear_combination hD
  simp only [coordinateWronskian, eighthPowerDifference]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem subLtOne_52 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (oneBound_314 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem epsEq_3 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := by
  simpa [equivPermLam] using finCasesMaxCommEq v c 2

theorem nonnegativeIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    pairedWronskianRatio D v (existsFrameFlat c) = pairedWronskianRatio D v c := by
  simp only [pairedWronskianRatio, epsEq_3]
  rw [max_comm]
  rfl

theorem finCasesLeAntisymmEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    maxWronskianRatio D v (existsFrameFlat c) = maxWronskianRatio D v c := by
  have h : ∀ i j, coordinateWronskian D (existsFrameFlat c) i j = coordinateWronskian D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [maxWronskianRatio, epsEq_3]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem xEqY_70 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem charZeroTwoNeZeroEq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have := charZeroInProof_11 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply xEqY_70 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.hPrimrecSuccEqZero, e, S.const]

theorem epsEqEq {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    maxCoordinateValuation v (resultantIffRoots s c) = maxCoordinateValuation v c := by
  cases s <;> simp [resultantIffRoots, epsEq_3]

theorem nonnegativeIdentity_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    pairedWronskianRatio D v (resultantIffRoots s c) = pairedWronskianRatio D v c := by
  cases s <;> simp [resultantIffRoots, nonnegativeIdentity_9]

theorem epsEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    maxWronskianRatio D v (resultantIffRoots s c) = maxWronskianRatio D v c := by
  cases s <;> simp [resultantIffRoots, finCasesLeAntisymmEq]

theorem algebraMapIdentity_576 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem powLeNonnegative_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = maxCoordinateValuation v c) (p : F) (hp : p = coordinateWronskian D c 0 1 ∨ p = coordinateWronskian D c 2 3) (i i' : Fin 4) :
    v (p * coordinateWronskian D c i i' / c j ^ 6) * maxCoordinateValuation v c ^ 2 ≤ pairedWronskianRatio D v c * maxWronskianRatio D v c := by
  by_cases h0 : maxCoordinateValuation v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (coordinateWronskian D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * coordinateWronskian D c i i' / c j ^ 6) * maxCoordinateValuation v c ^ 2 =
      v p * v (coordinateWronskian D c i i') / (maxCoordinateValuation v c ^ 2 * maxCoordinateValuation v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, pairedWronskianRatio, maxWronskianRatio, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le

theorem valuationMaxEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) :
    S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ ∀ d, S.w d (c 3) = maxCoordinateValuation (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have hPowEqBy_527 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ h01Impl) zero_le (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have e := hn S.finsuppStrictBound
    rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at h01Impl
      exact absurd h01Impl (lt_irrefl _)
  have h23 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have e : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) = S.finsuppStrictBound (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow]
      have e3Impl : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, e3Impl] at hPowEqBy_527
      exact lt_irrefl _ hPowEqBy_527
    · have e : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) = S.finsuppStrictBound (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow]
      have e2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at hPowEqBy_527
      exact lt_irrefl _ hPowEqBy_527
  have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, h23, max_self]
  have hOneIdentity_14 : (0 : Γ) < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr hc3
  have hSubalgebraEqPowNonneg : S.finsuppStrictBound ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hOneIdentity_14 8), h3]
    exact hPowEqBy_527
  have valuationAlgebraMap_5 := subLtOne_52 S.finsuppStrictBound S.small (c 2 / c 3) hSubalgebraEqPowNonneg
  have hlt : S.finsuppStrictBound (c 2 - c 3) < S.finsuppStrictBound (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.finsuppStrictBound (c 3) * S.finsuppStrictBound (c 2 / c 3 - 1) < S.finsuppStrictBound (c 3) * 1 :=
          mul_lt_mul_of_pos_left valuationAlgebraMap_5 hOneIdentity_14
      _ = S.finsuppStrictBound (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have epsInProof_12 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) (h01Impl.trans_eq h3.symm)) d
  have lamInProof_83 : S.w d (c 1) < S.w d (c 3) :=
    eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) (h01Impl.trans_eq h3.symm)) d
  rw [hn, epsInProof_12, max_self, max_eq_right (max_le h0d.le lamInProof_83.le)]

theorem powEqAlgebraMap_11 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (g : F) (hg0 : S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2 =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 2 ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q))
    (hnd : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
          maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, maxCoordinateValuation v a = maxCoordinateValuation v (subMemSubmodule a (algebraMap K F z) q) :=
    fun v => (oneIdentityMaxIdentityEq v a (oneIdentity_198 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [residueEqZero_2, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, hInsertNotMem, hend⟩ := algebraMapIdentity_576 hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [hend, maxNonnegativeNonnegative]
  split_ifs with algebraMapInProof_156
  · have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
        pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
      have e : subMemSubmodule a (algebraMap K F z) (q.1, s) = resultantIffRoots s (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
      have e' : subMemSubmodule a (algebraMap K F z) q = resultantIffRoots q.2 (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
      rw [e, e', nonnegativeIdentity_32, epsEq, nonnegativeIdentity_32, epsEq]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s hInsertNotMem algebraMapInProof_156)

theorem powEqNonnegative_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (j : Fin 4)
    (hj0 : S.finsuppStrictBound (c j) = maxCoordinateValuation S.finsuppStrictBound c) (hjd : ∀ d, S.w d (c j) = maxCoordinateValuation (S.w d) c) :
    ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound c ^ 2 = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) c ^ 2 ≤ pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
  obtain ⟨p, hp, hpvImpl⟩ : ∃ p, (p = coordinateWronskian D c 0 1 ∨ p = coordinateWronskian D c 2 3) ∧
      S.finsuppStrictBound p = max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) := by
    rcases le_total (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  refine ⟨p * coordinateWronskian D c r.1 r.2 / c j ^ 6, ?_,
    fun d => powLeNonnegative_6 D (S.w d) c j (hjd d) p hp r.1 r.2⟩
  have h0 : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [pairedWronskianRatio, maxWronskianRatio, hr, ← hpvImpl, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem powLtOne_19 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem subStrictBound_13 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have hvImpl : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h hvImpl
    _ = v y := mul_one _

theorem subIdentity_338 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have minpolyInProof_4 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans minpolyInProof_4, minpolyInProof_4, subLtOne_52 v h2 _ ?_⟩
  have hvImpl : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hvImpl 8), minpolyInProof_4]
  exact hb

theorem powStrictBound_157 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := powLtOne_19 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem mulLtNonnegative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : firstPairValuationRatio w c = 1)
    (hE : 0 < maxWronskianRatio D w c) (h2 : 0 < w 2)
    (hX : maxNonnegative_3 D w δ c ≤ X ^ 2) (hbig : w 2 * X < pairedWronskianRatio D w c * maxWronskianRatio D w c)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c * maxWronskianRatio D w c < pairedWronskianRatio D w c := by
  have hpos : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at algebraMapInProof_156
  simp only [weightedWronskianRatio, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (eighthPowerGapRatio w c) (w 4) with hb | hb
  · have hOrderBound : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ hOrderBound] at hpos
    have h1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 := by
      calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ maxNonnegative_3 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 := pow_lt_pow_left₀ hbig zero_le (by norm_num)
    have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = (eighthPowerGapRatio w c * maxWronskianRatio D w c) ^ 2 * maxWronskianRatio D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (pairedWronskianRatio D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le (lt_of_mul_lt_mul_right h1 zero_le)
  · exfalso
    have hb0Impl : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le hb
    rw [max_eq_left hb.le, div_le_iff₀ hb0Impl] at hpos
    have : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
      calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ maxNonnegative_3 D w δ c * eighthPowerGapRatio w c := hpos
        _ ≤ (w 2 * maxWronskianRatio D w c ^ 2) ^ 2 * eighthPowerGapRatio w c := mul_le_mul_left algebraMapInProof_156 _
        _ = w 4 * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by rw [mul_pow, h4, ← pow_mul]
        _ < eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
            refine mul_lt_mul_of_pos_right ?_ hb0Impl
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by rw [mul_comm (eighthPowerGapRatio w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem powEqNonnegative {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c = 1) (symbolInProof_4 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1)
    (hlt : eighthPowerGapRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < pairedWronskianRatio D S.finsuppStrictBound c) :
    ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound c ^ 2 = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) c ^ 2 ≤ pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le (Ne.symm inlInr)
  rw [firstPairValuationRatio, hN] at hem
  rw [firstPairValuationRatio, epsEq_3, hN] at symbolInProof_4
  have e0 : existsFrameFlat c 0 = c 2 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e0, e1] at symbolInProof_4
  rw [eighthPowerGapRatio, hN] at hnb
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = N := (div_eq_one_iff_eq inlInr).mp hem
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := (div_eq_one_iff_eq inlInr).mp symbolInProof_4
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hNLeP 8)).mp hnb
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, hLogEqBy_13, hLtOfLtOfLeIdentity_7⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 0) (c 1) N hc1 hMaxEqDivLtOne hbe
  obtain ⟨-, hPowEqExp, hValuationSubringEqMul_2⟩ :=
    subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hbe)
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := lt_of_lt_of_le hPowBound_94 (hsup 0 1)
  obtain ⟨m, hMEqAdd⟩ : ∃ m, max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = m := ⟨_, rfl⟩
  have hArithmeticEqLeMaxLeft : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ m := hMEqAdd ▸ le_max_left _ _
  have hLeMaxRightIdentity_25 : S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ m := hMEqAdd ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPowBound_94 hArithmeticEqLeMaxLeft
  have hkeyImpl : S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) < m * N ^ 8 := by
    rw [eighthPowerGapRatio, maxWronskianRatio, pairedWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 8)
      (pow_pos hNLeP 2)) (pow_pos hNLeP 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le
  have t1 : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hkeyImpl
  have t2 := powStrictBound_157 S.finsuppStrictBound (c 1) (c 3) (c 2) (coordinateWronskian D c 2 3) N m hLogEqBy_13 hPowEqExp hc3 hLeMaxRightIdentity_25 hm hNLeP hValuationSubringEqMul_2
  have t3Impl := powStrictBound_157 S.finsuppStrictBound (c 3) (c 1) (c 0) (coordinateWronskian D c 0 1) N m hPowEqExp hLogEqBy_13 hc1 hArithmeticEqLeMaxLeft hm hNLeP hLtOfLtOfLeIdentity_7
  have hidImpl : c 1 * c 3 * (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) =
      eighthPowerDifference c * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * coordinateWronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hdiff : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.finsuppStrictBound (Valuation.map_sub_lt S.finsuppStrictBound t1 t2) t3Impl
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, hPowEqExp] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hvImpl : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m ∧ S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h | h
    · exfalso
      have hMaxEqRightIdentity : S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by rw [← hMEqAdd, max_eq_right h.le]
      have hlt2 : S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt2, Valuation.map_mul, map_pow, hPowEqExp, hMaxEqRightIdentity,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hmxImpl : max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hMEqAdd, hmxImpl], by rw [← h, ← hMEqAdd, hmxImpl]⟩
    · exfalso
      have hMaxEqLeftIdentity_3 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m := by rw [← hMEqAdd, max_eq_left h.le]
      have hlt2 : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt2, Valuation.map_mul, map_pow, hLogEqBy_13, hMaxEqLeftIdentity_3,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) =
      m * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hPowEqExp, hvImpl.1]
  have hgg : S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6 - coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6)
      < S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) := by
    have e : coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6 - coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6 =
        coordinateWronskian D c r.1 r.2 * (c 1 ^ 6 * coordinateWronskian D c 0 1 - c 3 ^ 6 * coordinateWronskian D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, hLogEqBy_13, hPowEqExp,
      div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 6) (pow_pos hNLeP 6)) (pow_pos hNLeP 6)]
    calc S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) * N ^ 6
        < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos hNLeP 6)
      _ = m * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, pairedWronskianRatio, maxWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ inlInr) (mul_ne_zero (pow_ne_zero _ inlInr) (pow_ne_zero _ inlInr))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have symbolInProof_5 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc1 hLtOfLtOfLeIdentity_7) d)
    have symbolInProof_8 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc3 hValuationSubringEqMul_2) d)
    have hnd : maxCoordinateValuation (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, symbolInProof_5, symbolInProof_8, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = maxCoordinateValuation (S.w d) c := by rw [hnd, max_eq_right h]
      exact powLeNonnegative_6 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = maxCoordinateValuation (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := powLeNonnegative_6 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6) =
          S.w d (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact eqOrNeZeroLtIffLt S hgg d)
      rw [← he]
      exact hb

theorem powEqAlgebraMap_14 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (hnd : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
          maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_47 := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hValueNonneg_47.1
  have hform : ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2 =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 2 ≤
        pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S _ hscImpl hem
      exact powEqNonnegative_2 S _ hscImpl 3 h3 hD3EqAdd
    · have hq' := hq
      rw [ToMultisetCondition, ite_eq_right hem] at hq'
      obtain ⟨valuationCondition_95, hnb, -, -⟩ := hq'
      have hn0Impl : 0 < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
        rw [maxCoordinateValuation, univEqMax_6]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [firstPairValuationRatio, div_le_one₀ hn0Impl, maxCoordinateValuation, univEqMax_6]
        exact le_max_left _ _
      have hE : 0 < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
        rw [maxWronskianRatio]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.atTopAlgebraMap 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos hn0Impl 2)
      have h2 : (0 : Γ) < S.finsuppStrictBound 2 := by
        have := charZeroInProof_11 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (hValueNonneg_47.2 hq).1]
        exact hB.2.2.1
      have hlt := mulLtNonnegative D S.finsuppStrictBound S.δ0 _ X hUnfoldIdentity_7 hE h2 hX (residueEqZero_2 ▸ hbig) algebraMapInProof_156
      exact powEqNonnegative S _ hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := hform
  exact powEqAlgebraMap_11 hC hT K F D S a z X hz hs q hq residueEqZero_2 g hg0 hgd hnd

namespace OfLexInjMaxMulMulLeftTheory

theorem mulEqAdd_125 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_87 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem withZeroNeZeroIffExistsEq_11 {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem primrecSuccIdentity_154 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem powEqMul_61 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [logLeNatAbs]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_125 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem ltOfLtOfLeZeroLtIffLe_6 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccEqZero_157 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [primrecSucc]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_87 h0 h1, hx, hy, add_zero]

theorem primrecSuccEqZero_137 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine primrecSuccEqZero_157 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_154 h1, hy, neg_zero]

theorem primrecSuccEqZero_121 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_157 ih hx

theorem primrecSuccEqZero_155 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_28 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) : primrecSucc (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show primrecSucc ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [primrecSucc]
  | insert b s hb ih => rw [Finset.sup_insert]; exact primrecSuccEqZero_155 (h b) ih

theorem mulIdentity_911 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x * y) = logLeNatAbs (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [mulEqAdd_125 h0 h1,
    mulEqAdd_125 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem iffDivEqMulInvMulIdentity {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mulIdentity_911 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [withZeroNeZeroIffExistsEq_11 h1, withZeroNeZeroIffExistsEq_11 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem powIdentity_849 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact mulIdentity_911 ih hx

theorem maxIdentity_271 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le, max_eq_right zero_le]; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le, max_eq_left zero_le]; exact hx
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0Impl) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → logLeNatAbs u = logLeNatAbs u' → logLeNatAbs v = logLeNatAbs v' →
      u ≤ v → logLeNatAbs (max u v) = logLeNatAbs (max u' v') := by
    intro u v u' v' hu hvImpl hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := ltOfLtOfLeZeroLtIffLe_6 hu huv
      have a2 := ltOfLtOfLeZeroLtIffLe_6 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 h0Impl h1Impl hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h1Impl h0Impl hy.2 hx.2 h

theorem supIdentity_23 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_271 (h b) ih

theorem powIdentity_1051 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g))
    (c : Fin 4 → F) :
    (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 = 0 ↔ v' 2 * (firstPairValuationRatio v' c * maxWronskianRatio D v' c) ^ 2 = 0) ∧
      logLeNatAbs (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) = logLeNatAbs (v' 2 * (firstPairValuationRatio v' c * maxWronskianRatio D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ logLeNatAbs (v g) = logLeNatAbs (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hvImpl g⟩
  have hn : (maxCoordinateValuation v c = 0 ↔ maxCoordinateValuation v' c = 0) ∧ logLeNatAbs (maxCoordinateValuation v c) = logLeNatAbs (maxCoordinateValuation v' c) := by
    unfold maxCoordinateValuation; exact supIdentity_23 _ _ _ fun i => hs (c i)
  have he : (firstPairValuationRatio v c = 0 ↔ firstPairValuationRatio v' c = 0) ∧ logLeNatAbs (firstPairValuationRatio v c) = logLeNatAbs (firstPairValuationRatio v' c) := by
    unfold firstPairValuationRatio; exact iffDivEqMulInvMulIdentity (maxIdentity_271 (hs _) (hs _)) hn
  have hp : (maxWronskianRatio D v c = 0 ↔ maxWronskianRatio D v' c = 0) ∧ logLeNatAbs (maxWronskianRatio D v c) = logLeNatAbs (maxWronskianRatio D v' c) := by
    unfold maxWronskianRatio
    exact iffDivEqMulInvMulIdentity (supIdentity_23 _ _ _ fun q => hs _)
      (powIdentity_849 hn 2)
  exact mulIdentity_911 (hs 2) (powIdentity_849 (mulIdentity_911 he hp) 2)

theorem primrecSuccEqZero_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (hvImpl : ∀ g, primrecSucc (v g) = 0) (c : Fin 4 → F) :
    primrecSucc (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) = 0 := by
  have hn : primrecSucc (maxCoordinateValuation v c) = 0 := by unfold maxCoordinateValuation; exact primrecSuccEqZero_28 _ _ fun i => hvImpl (c i)
  have he : primrecSucc (firstPairValuationRatio v c) = 0 := by
    unfold firstPairValuationRatio; exact primrecSuccEqZero_137 (primrecSuccEqZero_155 (hvImpl _) (hvImpl _)) hn
  have hp : primrecSucc (maxWronskianRatio D v c) = 0 := by
    unfold maxWronskianRatio
    exact primrecSuccEqZero_137 (primrecSuccEqZero_28 _ _ fun q => hvImpl _)
      (primrecSuccEqZero_121 hn 2)
  exact primrecSuccEqZero_157 (hvImpl 2) (primrecSuccEqZero_121 (primrecSuccEqZero_157 he hp) 2)

theorem cIdentity_78 {F : Type} (c : Fin 4 → F) : existsFrameFlat (existsFrameFlat c) = c := by
  funext i; fin_cases i <;> rfl

theorem cIdentityEq_2 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show evalEqZero_3 ζ i a = existsFrameFlat (existsFrameFlat (evalEqZero_3 ζ i a))
    rw [cIdentity_78]

theorem valuationMaxEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q)) (d : S.Dir) (s : Bool)
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ (q.1, s))) :
    firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (q.1, s)) = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [cIdentityEq_2 a ζ q s hs] at hInsertNotMem ⊢
  set c := subMemSubmodule a ζ q with hCEqAdd
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · exfalso
    obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hscImpl hem
    have hOneIdentity_14 : (0 : Γ) < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr (hscImpl.ne 3)
    have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < S.finsuppStrictBound (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ hOneIdentity_14)).mp hem
    have hd0Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) h01Impl) d
    have hd1Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) h01Impl) d
    have hpd : (0 : Γ) < maxCoordinateValuation (S.w d) c := by
      rw [← hD3EqAdd d]; exact (Valuation.pos_iff _).mpr (hscImpl.ne 3)
    have hEps : firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
      rw [firstPairValuationRatio, epsEq_3]
      show max (S.w d (c 2)) (S.w d (c 3)) / maxCoordinateValuation (S.w d) c = 1
      rw [hD3EqAdd d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [ToMultisetCondition, ite_eq_right (by rw [hEps]; exact lt_irrefl 1), cIdentity_78] at hInsertNotMem
    have hlt : firstPairValuationRatio (S.w d) c < 1 := by
      rw [firstPairValuationRatio, div_lt_one₀ hpd, ← hD3EqAdd d]
      exact max_lt hd0Impl hd1Impl
    exact absurd hInsertNotMem.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [ToMultisetCondition, ite_eq_right hem] at hq'
    have hn0Impl : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [firstPairValuationRatio, div_le_one₀ hn0Impl, hn]
      exact le_max_left _ _
    rw [hq'.1, hUnfoldIdentity_7]

theorem algebraMapLeX_3 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hC0Impl.1
  have hx0 := (hC0Impl.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ hs (q.1, s)).2 hInsertNotMem).1
  obtain ⟨hne0, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨hHTInProof_11, hlg, -⟩ := hT' d
  obtain ⟨hClosedBallMembership, hPrimrecSuccEqHflat, hB0, -⟩ := hB
  have hem := valuationMaxEq S a _ q hscImpl hq d s hInsertNotMem
  have hep : maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
    have e : subMemSubmodule a (algebraMap K F z) (q.1, s) = resultantIffRoots s (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
    have e' : subMemSubmodule a (algebraMap K F z) q = resultantIffRoots q.2 (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
    rw [e, e', epsEq, epsEq]
  have mvPolynomialInProof_1025 := powIdentity_1051 D (S.w d) S.finsuppStrictBound (S.size d)
    (subMemSubmodule a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at mvPolynomialInProof_1025
  have subgroupZMod_3 := primrecSuccEqZero_61 D S.finsuppStrictBound S.hPrimrecSuccEqZero (subMemSubmodule a (algebraMap K F z) q)
  by_cases hb0Impl : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2 = 0
  · rw [hb0Impl]; exact zero_le
  have hbdImpl := fun h => hb0Impl (mvPolynomialInProof_1025.1.mp h)
  have h1 := ltOfLtOfLeZeroLtIffLe_6 (pow_ne_zero 2 hbdImpl) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, powEqMul_61 hbdImpl, mvPolynomialInProof_1025.2] at h1
  have h3 := ltOfLtOfLeZeroLtIffLe_6 hne0 hB0
  rw [powEqMul_61 hClosedBallMembership] at h3
  have hle : logLeNatAbs (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ≤ logLeNatAbs X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (xLtY hClosedBallMembership h hb0Impl)
  · exact le_of_eq (xEqY_70 hb0Impl hClosedBallMembership h (by rw [subgroupZMod_3, hPrimrecSuccEqHflat]))

theorem mulBoundInProof_398 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem powBoundInProof_1560 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mulBoundInProof_398 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem valueEqZero_1375 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem powIdentity_433 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA detIsHomogeneous dg derivationRatFunc_2 sAImpl sh sg mvPolynomialBound_2 : F) (_hA : A ≠ 0) (hh : h ≠ 0)
    (torsionPoints : dg = 8 * A ^ 7 * dA) (hdx : derivationRatFunc_2 = h ^ 8 * dg + g * (8 * h ^ 7 * detIsHomogeneous)) :
    4 * A ^ 8 * ((sAImpl * detIsHomogeneous - sh * dA) / (A * h)) =
      (mvPolynomialBound_2 * detIsHomogeneous - sh * derivationRatFunc_2) / (2 * h ^ 9) -
        (mvPolynomialBound_2 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (detIsHomogeneous / h) -
        (sg / 2 - 4 * A ^ 7 * sAImpl) * (detIsHomogeneous / h) := by
  subst hdx torsionPoints
  field_simp
  ring

theorem symbolEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [valueEqZero_1375 v δ hap]
  · unfold symbol
    field_simp

theorem powBoundInProof_1800 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem symbolLeMax_8 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (h01Impl : v (c 0) = v (c 1))
    (hbe : v (eighthPowerDifference c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (equivPermLam_2 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := charZeroInProof_11 (K := K) (F := F)
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have memComplSingletonIff_2 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ memComplSingletonIff_2
  have idealInProof_67 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have hA0Impl : A ≠ 0 := div_ne_zero hc0 hc1
  have listHeightLog : h ≠ 0 := div_ne_zero hc1 hc3
  have algebraMapInProof_153 : v A = 1 := by rw [hA, map_div₀, h01Impl, div_self hv1]
  have hEquivPermEqMapDiv : eighthPowerDifference c = c 1 ^ 8 * g := by
    rw [eighthPowerDifference, hg, hA]
    field_simp
  have hValuationIdentity_4 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [hEquivPermEqMapDiv, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have valuationAlgebraMap_5 : v (A - 1) < 1 := subLtOne_52 v h2 A (hg ▸ lt_of_le_of_lt hValuationIdentity_4 idealInProof_67)
  have hRA := (hR K F v δ h2 hap).2 A valuationAlgebraMap_5
  rw [← hg] at hRA
  have hu := powBoundInProof_1800 v A (hg ▸ h4 ▸ hValuationIdentity_4)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, algebraMapInProof_153, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have hExpIdentity_9 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le hExpIdentity_9 (max_le h42 (hValuationIdentity_4.trans h42)))))
  have hx : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * g := by
    rw [hEquivPermEqMapDiv, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, coordinateWronskian, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have symbolInProof_6 : equivPermLam_2 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [equivPermLam_2, hx, ← hh, hEquivPermEqMapDiv]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (equivPermLam_2 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, symbolInProof_6,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have torsionPoints : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have hidImpl := powIdentity_433 ofMulPow_2 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) hA0Impl listHeightLog torsionPoints hdx
  rw [← hla, ← symbolEqPow_4 D v δ hap ofMulPow_2 g h listHeightLog] at hidImpl
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := powBoundInProof_1560 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero ofMulPow_2 (pow_ne_zero 8 listHeightLog))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (mulBoundInProof_398 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (hValuationIdentity_4.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have h8Impl : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, algebraMapInProof_153, one_pow, mul_one]
  rw [h8Impl, hsym, hidImpl, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem addEqMkSingle {F : Type} [Field F]
    (c0 c1 c3Impl g h mkSingle_4 mkSingle_3 mkSingle_2 Dg mkSingle d0 d1 d3 dg detIsHomogeneous : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : c3Impl ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * c3Impl)
    (hCastSuccIdentity : mkSingle_4 = g * mkSingle_3 + c1 * Dg) (isHomogeneousTotalDegree_4 : mkSingle_3 = h * mkSingle_2 + c3Impl * mkSingle) :
    4 * (c0 * (mkSingle_3 * d3 - d1 * mkSingle_2) - mkSingle_4 * (c1 * d3 - d1 * c3Impl) + d0 * (c1 * mkSingle_2 - mkSingle_3 * c3Impl)) =
      -(c0 * c1 * c3Impl) * (4 * ((dg * mkSingle - detIsHomogeneous * Dg) / (g * h)))
        - 4 * c1 * c3Impl * (d0 - g * d1 - c1 * dg) * ((c3Impl * mkSingle_3 - c1 * mkSingle_2) / (c1 * c3Impl))
        - 4 * c3Impl * (d1 - h * d3 - c3Impl * detIsHomogeneous) * (c0 * mkSingle_3 - c1 * mkSingle_4) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst hCastSuccIdentity
  subst isHomogeneousTotalDegree_4
  subst hg
  subst hh
  field_simp
  ring

theorem maxBound_203 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (scaledDifferentialMinor D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (coordinateWronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have hCastSuccIdentity : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have isHomogeneousTotalDegree_4 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hidImpl : scaledDifferentialMinor D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * coordinateWronskian D c 0 1 / c 1 := by
    have key := addEqMkSingle (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh hCastSuccIdentity isHomogeneousTotalDegree_4
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, coordinateWronskian]
    linear_combination key
  have hE1 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have hE2Impl : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [hidImpl]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right hE1 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * coordinateWronskian D c 0 1 / c 1)
          = v (4 * c 3 * coordinateWronskian D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * coordinateWronskian D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * coordinateWronskian D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right hE2Impl _
        _ = v (c 0 * c 1 * c 3 * (8 * (coordinateWronskian D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (coordinateWronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem powIdentity_625 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (_h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = c 3 ^ 7 * scaledDifferentialMinor D δ c 2 - coordinateWronskian D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem powBoundInProof_1814 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (eighthPowerDifference c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (coordinateWronskian D c 0 1) ≤ e * N ^ 2) (residueEqZero_2 : v (equivPermLam_2 D δ c) ≤ v 2 * e ^ 2) :
    v (scaledDifferentialMinor D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have hAlgebraMapNeZero : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := symbolLeMax_8 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) hAlgebraMapNeZero
  have hIntegrableGtMul := maxBound_203 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at hIntegrableGtMul
  have extInProof_11 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (equivPermLam_2 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos extInProof_11 he)]
    calc v (equivPermLam_2 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' residueEqZero_2 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have h8Impl : v (8 : F) ≤ v 2 := by
    have e8 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using oneBound_314 v 4
    rw [e8, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (coordinateWronskian D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have t3Impl : v 8 * max e (v (coordinateWronskian D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' h8Impl (max_le le_rfl t2)
  calc v (scaledDifferentialMinor D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (coordinateWronskian D c 0 1) / (N * N))) := hIntegrableGtMul
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS t3Impl)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem univIdentity_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) :
    v (coordinateWronskian D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (coordinateWronskian D c 1 3)) (max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3))) = B :=
    ⟨_, rfl⟩
  have hLeMaxLeftIdentity_39 : v (coordinateWronskian D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have hLeTransIdentity_44 : v (coordinateWronskian D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hLeTransIdentity_57 : v (coordinateWronskian D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := by
    intro i j
    have e : coordinateWronskian D c j i = -coordinateWronskian D c i j := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (coordinateWronskian D c i i) ≤ B := fun i => by
    have e : coordinateWronskian D c i i = 0 := by simp only [coordinateWronskian]; ring
    rw [e, map_zero]
    exact zero_le
  have hMulEqAdd_16 : c 1 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have genMulMembership : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have hMulIdentity_358 : c 3 * coordinateWronskian D c 0 2 = c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have hMaxEqMapAdd_2 : v (coordinateWronskian D c 0 3) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 0 3) = v (c 1 * coordinateWronskian D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1) := by rw [hMulEqAdd_16]
      _ ≤ max (v (c 0 * coordinateWronskian D c 1 3)) (v (c 3 * coordinateWronskian D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl hLeMaxLeftIdentity_39)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl hLeTransIdentity_44)
  have valueEqZero_94 : v (coordinateWronskian D c 1 2) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 1 2) = v (c 3 * coordinateWronskian D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3) := by rw [genMulMembership]
      _ ≤ max (v (c 2 * coordinateWronskian D c 1 3)) (v (c 1 * coordinateWronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hLeMaxLeftIdentity_39)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl hLeTransIdentity_57)
  have hMaxEqMapAdd : v (coordinateWronskian D c 0 2) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 0 2) = v (c 3 * coordinateWronskian D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3) := by rw [hMulIdentity_358]
      _ ≤ max (v (c 2 * coordinateWronskian D c 0 3)) (v (c 0 * coordinateWronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hMaxEqMapAdd_2)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl hLeTransIdentity_57)
  have hallImpl : ∀ i j, v (coordinateWronskian D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact hLeTransIdentity_44 | exact hLeTransIdentity_57 | exact hLeMaxLeftIdentity_39 | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hMaxEqMapAdd
      | (rw [hanti]; first
          | exact hLeTransIdentity_44 | exact hLeTransIdentity_57 | exact hLeMaxLeftIdentity_39 | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hMaxEqMapAdd)
  have extInProof_2 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => hallImpl q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push Not at h
  rw [← hB] at extInProof_2
  exact lt_irrefl _ (lt_of_le_of_lt extInProof_2 (max_lt h hlt))

theorem mulBoundInProof_289 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c = 1)
    (symbolInProof_4 : firstPairValuationRatio v (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio v c < 1) (hnn : pairedWronskianRatio D v c < maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2)
    (maxNonnegative_10 : maxNonnegative_3 D v δ (existsFrameFlat c) ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2) :
    scaledMinorValuationRatio D v δ c 0 ≤ v 2 * maxWronskianRatio D v c ∧ scaledMinorValuationRatio D v δ c 2 ≤ v 2 * maxWronskianRatio D v c := by
  have hn : ∀ a : Fin 4 → F,
      maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => univEqMax_6
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le (Ne.symm inlInr)
  have hEmNeZero := hem
  rw [firstPairValuationRatio, hN] at hEmNeZero
  have hUnfoldIdentity_7 := symbolInProof_4
  rw [firstPairValuationRatio, epsEq_3, hN] at hUnfoldIdentity_7
  have e0 : existsFrameFlat c 0 = c 2 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e0, e1] at hUnfoldIdentity_7
  have hNbNonneg := hnb
  rw [eighthPowerGapRatio, hN] at hNbNonneg
  have hMaxEqDivLtOne : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq inlInr).mp hEmNeZero
  have hMaxEqDivEqOneIffEq : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq inlInr).mp hUnfoldIdentity_7
  have hEquivPermEqDivLtOne : v (eighthPowerDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hNLeP 8)).mp hNbNonneg
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hLtOfLeOfLtIdentity_2, hLogEqBy_13, -⟩ := subIdentity_338 v h2 (c 0) (c 1) N hc1 hMaxEqDivLtOne hEquivPermEqDivLtOne
  obtain ⟨coreInProof_93, hPowEqExp, -⟩ := subIdentity_338 v h2 (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hEquivPermEqDivLtOne)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : maxWronskianRatio D v c = M / N ^ 2 := by rw [maxWronskianRatio, hN, hM]
  have hsup : ∀ i j, v (coordinateWronskian D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hMaxEqBy_20 : max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) < M := by
    have h := hnn
    rw [pairedWronskianRatio, hep, hN, div_lt_div_iff₀ (pow_pos hNLeP 2) (pow_pos hNLeP 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hM0Impl : 0 < M := lt_of_le_of_lt zero_le hMaxEqBy_20
  have hE : 0 < maxWronskianRatio D v c := by rw [hep]; exact div_pos hM0Impl (pow_pos hNLeP 2)
  have hMatrixDistinct : M = maxWronskianRatio D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 inlInr)).mp hep.symm
  have hPowBound_90 : v (coordinateWronskian D c 1 3) = M := by
    rw [← hM]
    exact univIdentity_76 D v c N hNLeP hLtOfLeOfLtIdentity_2 hLogEqBy_13 coreInProof_93 hPowEqExp (hM ▸ hMaxEqBy_20)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : weightedWronskianRatio D v c ≤ maxNonnegative_3 D v δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [weightedWronskianRatio, hem, one_pow, one_mul, mul_one] at hpos
  have hByIdentity_403 : eighthPowerGapRatio v c ≤ v 4 := by
    by_contra hb
    push Not at hb
    have hb0Impl : 0 < eighthPowerGapRatio v c := lt_of_le_of_lt zero_le hb
    rw [max_eq_left hb.le, div_le_iff₀ hb0Impl] at hpos
    have : maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 < maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 := by
      calc maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 ≤ maxNonnegative_3 D v δ c * eighthPowerGapRatio v c := hpos
        _ ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2 * eighthPowerGapRatio v c := mul_le_mul' algebraMapInProof_156 le_rfl
        _ = v 4 * maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c := by rw [mul_pow, h4, ← pow_mul]
        _ < eighthPowerGapRatio v c * maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c := by
            refine mul_lt_mul_of_pos_right ?_ hb0Impl
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 := by rw [mul_comm (eighthPowerGapRatio v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have hPowEqPowMul_10 : v (eighthPowerDifference c) ≤ v 4 * N ^ 8 := by
    have h := hByIdentity_403
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le (by norm_num)) h
  have residueEqZero_2 : v (equivPermLam_2 D δ c) ≤ v 2 * maxWronskianRatio D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ algebraMapInProof_156
    unfold maxNonnegative_3
    rw [ite_eq_left (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by rw [← hSubEqMvPolynomial]; rfl
  have hDepEqMulLeMul : eighthPowerGapRatio v (existsFrameFlat c) = eighthPowerGapRatio v c := by rw [eighthPowerGapRatio, eighthPowerGapRatio, hEquivPermIdentity_4, epsEq_3]
  have hPowEqBy_588 : v (equivPermLam_2 D δ (existsFrameFlat c)) ≤ v 2 * maxWronskianRatio D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ maxNonnegative_10
    unfold maxNonnegative_3
    rw [ite_eq_left (by rw [symbolInProof_4, one_pow, hDepEqMulLeMul]; exact hnb)]
    exact le_max_right _ _
  have hlam : v (lam D c) = maxWronskianRatio D v c := by
    have e : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, hLogEqBy_13, hPowEqExp, hPowBound_90, hep,
      pow_two]
  have hLamLeA : v (lam D (existsFrameFlat c)) = maxWronskianRatio D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (coordinateWronskian D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [hPowEqExp, hLogEqBy_13, hPowBound_90, hep, pow_two]
  have hCNotMemAdjoin : ∀ i, existsFrameFlat c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : scaledDifferentialMinor D δ (existsFrameFlat c) 2 = scaledDifferentialMinor D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : existsFrameFlat c 0 = c 2 := rfl
    have a1 : existsFrameFlat c 1 = c 3 := rfl
    have a3 : existsFrameFlat c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have prodEqMul := powBoundInProof_1814 hR K F D v δ h2 hap c hc.ne N (maxWronskianRatio D v c) hLtOfLeOfLtIdentity_2 hLogEqBy_13 hPowEqExp hNLeP hPowEqPowMul_10
    hlam hE (le_trans (le_max_left _ _) (le_of_lt (hMatrixDistinct ▸ hMaxEqBy_20))) residueEqZero_2
  have m0 := powBoundInProof_1814 hR K F D v δ h2 hap (existsFrameFlat c) hCNotMemAdjoin N (maxWronskianRatio D v c) coreInProof_93 hPowEqExp hLogEqBy_13 hNLeP
    (by rw [hEquivPermIdentity_4]; exact hPowEqPowMul_10) hLamLeA hE
    (le_trans (le_max_right _ _) (le_of_lt (hMatrixDistinct ▸ hMaxEqBy_20))) hPowEqBy_588
  rw [hmi] at m0
  constructor
  · rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)]
    exact m0
  · rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)]
    exact prodEqMul

theorem xLeY_21 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem xLeY_30 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le (by norm_num)))

theorem mulBoundInProof_506 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le (by norm_num)))

theorem xLeY_19 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))
end OfLexInjMaxMulMulLeftTheory
end submoduleInProof_372
end Arithmetic.FourTermEighthPowers
end
end
