import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.WithZeroMap -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers

namespace IrreflCompSupEqSupCompOfIsTotalTheory

theorem withZeroCoeUnzeroEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (ho : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem mapZeroValuationEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply withZeroCoeUnzeroEq ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.hPrimrecSuccEqZero]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem primrecSuccEqZero_51 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : primrecSucc (S.w d 2) = 0 := by
  rw [mapZeroValuationEq_2, S.hPrimrecSuccEqZero]

theorem dsimpProdEqSingleMem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ algebraMapIff D δ a ζ := by
  have h0 : 0 < (rangeEqTop D δ a ζ).length := by simp [rangeEqTop]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [rangeEqTop]

theorem lenEdgeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).finsuppStrictBound 2 = (C.S e.1).finsuppStrictBound 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (dsimpProdEqSingleMem _ a ζ)
  rw [← mapZeroValuationEq_2 (C.S e'.1) e'.2, ← mapZeroValuationEq_2 (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply withZeroCoeUnzeroEq ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, primrecSuccEqZero_51, Int.cast_zero, mul_zero, sub_zero]
    · rw [primrecSuccEqZero_51, primrecSuccEqZero_51]

theorem rootIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (x : C.V) :
    (C.S x).finsuppStrictBound 2 = (C.S C.root).finsuppStrictBound 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact lenEdgeEq_2 a ζ B C he

theorem primrecSuccEqOfLex_8 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [primrecSucc]

theorem primrecSuccEqZero_39 (x y : Γ) (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [primrecSucc]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [primrecSucc]
    | coe n =>
      rw [← WithZero.coe_mul, primrecSuccEqOfLex_8]
      rw [primrecSuccEqOfLex_8] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem primrecSuccEqZero_71 (x : Γ) (hx : primrecSucc x = 0) : primrecSucc x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [primrecSucc]
  | coe m =>
    rw [← WithZero.coe_inv, primrecSuccEqOfLex_8]
    rw [primrecSuccEqOfLex_8] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem primrecSuccEqZero_16 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, primrecSucc (w (b j)) = 0) : primrecSucc (firstPairValuationRatio w b) = 0 := by
  unfold firstPairValuationRatio maxCoordinateValuation
  rw [div_eq_mul_inv]
  apply primrecSuccEqZero_39
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply primrecSuccEqZero_71
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem primrecSuccEqZero_143 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : primrecSucc (w (algebraMap K F z)) = 0) (ha : ∀ j, primrecSucc (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : primrecSucc (w (subMemSubmodule a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul] <;>
    first | exact ha _ | exact primrecSuccEqZero_39 _ _ hz (ha _)

theorem existsEdge (hF : ForAllDataValuationIdentityCondition) (hE : SubmonoidEndPlaceCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (hm : PlaceMaxCondition K a) (hB : algebraMapIdentity D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply primrecSuccEqZero_16
    apply primrecSuccEqZero_143
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem oneIdentity_224 {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem unfoldConvRhsEq_2 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : maxCoordinateValuation v b = maxCoordinateValuation v a := by
  unfold maxCoordinateValuation
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem mapMulOneMul {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.finsuppStrictBound (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (algebraMapInProof_147 : MatrixAlgCondition S a) : MatrixAlgCondition S b := by
  have hvImpl : ∀ k, S.finsuppStrictBound (b k) = S.finsuppStrictBound (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := algebraMapInProof_147
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [hvImpl, Equiv.apply_symm_apply, hi, unfoldConvRhsEq_2 _ _ _ π hvImpl]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem maxIdentity_221 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : SubMatrixRelEqCases D a) (algebraMapInProof_147 : MatrixAlgCondition S a)
    (k l : Fin 4) (existsDenCast : k ≠ l) : max (S.finsuppStrictBound (a k)) (S.finsuppStrictBound (a l)) = maxCoordinateValuation S.finsuppStrictBound a := by
  set w := S.finsuppStrictBound with hw
  have hle : ∀ m, w (a m) ≤ maxCoordinateValuation w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := algebraMapInProof_147
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact inlInr hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr inlInr
  have hj0 : w (a j) = maxCoordinateValuation w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra hNeInProof
  have hlt : max (w (a k)) (w (a l)) < maxCoordinateValuation w a := lt_of_le_of_ne (max_le (hle k) (hle l)) hNeInProof
  have hk : w (a k) < maxCoordinateValuation w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < maxCoordinateValuation w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have hrestImpl : ∀ m, m ≠ i → m ≠ j → w (a m) < maxCoordinateValuation w a := by
    intro m hmi hmjImpl
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m existsDenCast hij hki hkj hli hlj hmi hmjImpl
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have hsvImpl : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have finsuppSingle_53 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have hmjImpl := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, hsvImpl, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact hrestImpl m hmi hmjImpl
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, hsvImpl, one_mul]
    exact finsuppSingle_53
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have logHeightLeFinrank : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have hClosedBallIdentity : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have hgeImpl : 1 ≤ w (Polynomial.aeval r P) := by
    rw [logHeightLeFinrank, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [hClosedBallIdentity] at hgeImpl
  exact absurd htop (not_lt.mpr hgeImpl)

theorem algebraMapEqOne_28 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (q : Fin 3 × Bool) (algebraMapInProof_147 : MatrixAlgCondition S a) :
    MatrixAlgCondition S (subMemSubmodule a (algebraMap K F z) q) ∧ smallerPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 := by
  have hζ : S.finsuppStrictBound (algebraMap K F z) = 1 :=
    oneIdentity_224 _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.finsuppStrictBound (algebraMap K F (u k)) = 1) ∧
        ∀ k, subMemSubmodule a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  refine ⟨mapMulOneMul S a _ π u hu hb algebraMapInProof_147, ?_⟩
  have hvImpl : ∀ k, S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q k) = S.finsuppStrictBound (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    change S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold smallerPairValuationRatio
  simp only [hvImpl]
  rw [unfoldConvRhsEq_2 _ _ _ π hvImpl,
    maxIdentity_221 S a ha algebraMapInProof_147 _ _ (π.injective.ne (by decide)),
    maxIdentity_221 S a ha algebraMapInProof_147 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem maxIdentity_100 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem ltOrGtOfNeMapPowEq_3 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h1 | h1
  · have h8Impl : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right h8Impl, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have h8Impl : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left h8Impl, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem powIdentity_466 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : SubMatrixRelEqCases D b) (hF : Flat S b X) (hS : EtaleCoordinatesCondition_4 S b L)
    (hem : firstPairValuationRatio S.finsuppStrictBound b < 1) (_hN : ¬ CondSuccCondition S.finsuppStrictBound b) (hX : X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound b ^ 4 * L ^ 2) :
    S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) ∧ S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound b ∧ S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b ∧
      S.finsuppStrictBound (coordinateWronskian D b 0 1) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 2 * maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2 := by
  have hA := maxIdentity_100 S.finsuppStrictBound b
  have hNeInProof : ∀ i, S.finsuppStrictBound (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have hA0Impl : 0 < maxCoordinateValuation S.finsuppStrictBound b :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have hM0Impl : 0 < max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof 0)) (le_max_left _ _)
  have hMaxIdentity_19 : firstPairValuationRatio S.finsuppStrictBound b = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) / maxCoordinateValuation S.finsuppStrictBound b := rfl
  have hCoeffEqMulPos : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) < maxCoordinateValuation S.finsuppStrictBound b := by
    have h := hem
    rwa [hMaxIdentity_19, div_lt_iff₀ hA0Impl, one_mul] at h
  have hPowEqPowLePowRight_36 : max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) = maxCoordinateValuation S.finsuppStrictBound b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 hCoeffEqMulPos)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound b = firstPairValuationRatio S.finsuppStrictBound b := by
    unfold smallerPairValuationRatio
    rw [hPowEqPowLePowRight_36, min_eq_left hCoeffEqMulPos.le, hMaxIdentity_19]
  have he0 : firstPairValuationRatio S.finsuppStrictBound b ≠ 0 := div_ne_zero hM0Impl.ne' hA0Impl.ne'
  have hValuationDistinct_9 : S.finsuppStrictBound (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.atTopAlgebraMap 0 1 (by decide))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound b ≠ 0 := by
    unfold maxWronskianRatio
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hValuationDistinct_9) ?_)) (pow_ne_zero _ hA0Impl.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : maxWronskianRatio D S.finsuppStrictBound b = L * firstPairValuationRatio S.finsuppStrictBound b := by
    have h := hS.1
    unfold inlIdentityInr at h
    rw [hscImpl] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by
    rw [← map_mul]
    norm_num
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, hunitInProof_6, hz2, integerInProof_16⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : existsFrameFlat (existsFrameFlat b) = b := by
      funext i
      fin_cases i <;> rfl
    have hDir_26 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat b) = 1 := by
      unfold firstPairValuationRatio
      have hDir_36 : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat b) = maxCoordinateValuation S.finsuppStrictBound b := by
        rw [maxIdentity_100, hA]
        simp [existsFrameFlat, max_comm]
      rw [hDir_36]
      simp only [existsFrameFlat]
      simp [hPowEqPowLePowRight_36, hA0Impl.ne']
    unfold resultantIffRoots ToMultisetCondition at hunitInProof_6
    simp only [ite_true, hDir_26, lt_irrefl, ite_false] at hunitInProof_6
    rw [hac] at hunitInProof_6
    exact absurd hunitInProof_6.1 (ne_of_lt hem)
  | false =>
    have hsbImpl : resultantIffRoots false b = b := rfl
    rw [hsbImpl] at hunitInProof_6 hz2 integerInProof_16
    have hbe : S.finsuppStrictBound (eighthPowerDifference b) ≤ max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ^ 8 := by
      unfold eighthPowerDifference
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < maxWronskianRatio D S.finsuppStrictBound b ^ 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ he0))
    have hnb : eighthPowerGapRatio S.finsuppStrictBound b ≠ firstPairValuationRatio S.finsuppStrictBound b ^ 8 := by
      intro h
      have hmax : max (eighthPowerGapRatio S.finsuppStrictBound b) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 8) = firstPairValuationRatio S.finsuppStrictBound b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' hw2Impl.le hw2Impl.le
      have hpos : weightedWronskianRatio D S.finsuppStrictBound b = maxWronskianRatio D S.finsuppStrictBound b ^ 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 4 := by
        unfold weightedWronskianRatio
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : weightedWronskianRatio D S.finsuppStrictBound b ≤ X ^ 2 := by
        rw [← hz2]
        unfold maxNonnegative_3
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound b ^ 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ hw2Impl
      have h2 := mul_le_of_le_one_left (zero_le (a := S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound b ^ 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 4)))
        hw2Impl.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.finsuppStrictBound (eighthPowerDifference b) < max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold eighthPowerGapRatio
      rw [h, hMaxIdentity_19, div_pow]
    have h01Impl : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := ltOrGtOfNeMapPowEq_3 S.finsuppStrictBound (b 0) (b 1) _ rfl hlt
    have hEquivPermEqUnfold : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold eighthPowerDifference
      linear_combination hb.eq
    have hAddEqValuation_10 : S.finsuppStrictBound (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound b ^ 8 := by
      rw [← hEquivPermEqUnfold]
      exact hlt.trans (pow_lt_pow_left₀ hCoeffEqMulPos zero_le (by norm_num))
    have h23 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := ltOrGtOfNeMapPowEq_3 S.finsuppStrictBound (b 2) (b 3) _ hPowEqPowLePowRight_36 hAddEqValuation_10
    have h2 : S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound b := by rw [← hPowEqPowLePowRight_36, ← h23, max_self]
    refine ⟨h01Impl, h2, h23 ▸ h2, ?_⟩
    have hNonnegativeEqBy_12 : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ≤ S.finsuppStrictBound 2 * X := by
      unfold maxNonnegativeNonnegative at integerInProof_16
      split_ifs at integerInProof_16 with hc
      · exact integerInProof_16
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : pairedWronskianRatio D S.finsuppStrictBound b ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 2 * maxWronskianRatio D S.finsuppStrictBound b := by
      refine le_of_mul_le_mul_right (hNonnegativeEqBy_12.trans (le_of_eq ?_)) (zero_lt_iff.2 hValueNeZero_27)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < maxCoordinateValuation S.finsuppStrictBound b ^ 2 := pow_pos hA0Impl 2
    have hplImpl : S.finsuppStrictBound (coordinateWronskian D b 0 1) ≤ pairedWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact hplImpl.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem bBound_29 {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem valueNeZero_439 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem powIdentity_1130 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (valueNeZero_439 (K := K) (F := F))
  linear_combination h

theorem equivPermEqLam {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) (κ : K) :
    D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * coordinateWronskian D b 0 1 / (b 1 * eighthPowerDifference b)) := by
  have hNeInProof := hb.ne
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (eighthPowerDifference b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [eighthPowerDifference, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have frameInProof_9 : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div, hD, frameInProof_9, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, coordinateWronskian]
  field_simp
  unfold eighthPowerDifference
  ring

theorem lamLtAlgebraMap_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : SubMatrixRelEqCases D b) (hS : EtaleCoordinatesCondition_4 S b L) (hem : firstPairValuationRatio S.finsuppStrictBound b < 1)
    (hN : ¬ CondSuccCondition S.finsuppStrictBound b) (h01Impl : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1)) (h2 : S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound b)
    (h3 : S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b)
    (hp : S.finsuppStrictBound (coordinateWronskian D b 0 1) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 2 * maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2) :
    ∃ κ : K, S.finsuppStrictBound (lam D b - algebraMap K F κ) < S.finsuppStrictBound (algebraMap K F κ) ∧
      S.finsuppStrictBound (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.finsuppStrictBound (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 h01Impl (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have hNeInProof := hb.ne
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.finsuppStrictBound (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hNeInProof i))
  have hlk : S.finsuppStrictBound (lam D b) = S.finsuppStrictBound (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have hLtOfLtOfLeIdentity_5 : 0 < S.finsuppStrictBound (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.finsuppStrictBound with hw
  set N := maxCoordinateValuation w b with hXIdentity_2
  set m := w (b 0) with hMEqAdd
  set E := maxWronskianRatio D w b with hBallIdentity_2
  set T := max (w (lam D b)) E with hTdef
  have inlInr : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have hDir_34 : firstPairValuationRatio w b = m / N := by
    unfold firstPairValuationRatio
    rw [← h01Impl, max_self]
  have hmN : m < N := by
    have := hem
    rwa [hDir_34, div_lt_one₀ inlInr] at this
  have hCeilLeIdentity : m ≤ N := hmN.le
  have hscImpl : smallerPairValuationRatio w b = m / N := by
    unfold smallerPairValuationRatio
    rw [← h01Impl, max_self, h2, h3, max_self, min_eq_left hCeilLeIdentity]
  have hnb : w 4 * m ^ 8 ≤ w (eighthPowerDifference b) := by
    simp only [CondSuccCondition, eighthPowerGapRatio, not_lt] at hN
    rw [hscImpl, div_pow, le_div_iff₀ (pow_pos inlInr 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 inlInr.ne')] at hN
    exact hN
  have hIsIntegralEqBy_8 : w (coordinateWronskian D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [hDir_34, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 inlInr.ne'), mul_one]
  have hOneBound_37 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have hLogBound_42 : w (lam D b) ≤ T := le_max_left _ _
  have hIndepGt_2 : E ≤ T := le_max_right _ _
  have hEquivPermEqBy_2 : w (eighthPowerDifference b) ≤ m ^ 8 := by
    unfold eighthPowerDifference
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← h01Impl]
  have hMulEqBy_41 : w (coordinateWronskian D b 0 1) ≤ m * N * T := by
    refine hIsIntegralEqBy_8.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have hMulEqBy_216 : N * w (coordinateWronskian D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (coordinateWronskian D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right hIsIntegralEqBy_8 _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have hMulEqBy_187 : w (coordinateWronskian D b 3 1) ≤ m * N * T := by
    have e : coordinateWronskian D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [hNeInProof 1, hNeInProof 3]
    rw [e, map_mul, map_mul, ← h01Impl, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right hLogBound_42 _)
  have hMulEqBy_199 : w (coordinateWronskian D b 3 0) ≤ m * N * T := by
    refine bBound_29 w (hNeInProof 1)
      (show b 1 * coordinateWronskian D b 3 0 = b 0 * coordinateWronskian D b 3 1 - b 3 * coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring) ?_
    rw [← h01Impl]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right hMulEqBy_187 _
    · rw [map_mul, h3]
      exact hMulEqBy_216
  have hMulEqBy_93 : w (coordinateWronskian D b 2 3) ≤ m * N * T := by
    have hd := powIdentity_1130 D b hb
    refine bBound_29 w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [hNeInProof 0, hNeInProof 1, hNeInProof 2])
      (show b 0 * b 1 * b 2 ^ 8 * coordinateWronskian D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * coordinateWronskian D b 0 1 - eighthPowerDifference b * b 0 * b 2 * coordinateWronskian D b 3 1 by
        unfold coordinateWronskian eighthPowerDifference
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← h01Impl, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (coordinateWronskian D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right hIsIntegralEqBy_8 _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (eighthPowerDifference b) * m * N * w (coordinateWronskian D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hMulEqBy_134 : w (coordinateWronskian D b 2 1) ≤ m * N * T := by
    refine bBound_29 w (hNeInProof 3)
      (show b 3 * coordinateWronskian D b 2 1 = b 2 * coordinateWronskian D b 3 1 + b 1 * coordinateWronskian D b 2 3 by unfold coordinateWronskian; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right hMulEqBy_187 _
    · rw [map_mul, ← h01Impl]
      exact mul_le_mul' hCeilLeIdentity hMulEqBy_93
  have hMulEqBy_283 : w (coordinateWronskian D b 2 0) ≤ m * N * T := by
    refine bBound_29 w (hNeInProof 1)
      (show b 1 * coordinateWronskian D b 2 0 = b 0 * coordinateWronskian D b 2 1 - b 2 * coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring) ?_
    rw [← h01Impl]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right hMulEqBy_134 _
    · rw [map_mul, h2]
      exact hMulEqBy_216
  have hsym : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D b j i) := by
    intro i j
    rw [show coordinateWronskian D b i j = -coordinateWronskian D b j i by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hMulEqBy_41 | exact hMulEqBy_187 | exact hMulEqBy_199 | exact hMulEqBy_93 | exact hMulEqBy_134 | exact hMulEqBy_283
      | exact (hsym _ _).trans_le hMulEqBy_41 | exact (hsym _ _).trans_le hMulEqBy_187
      | exact (hsym _ _).trans_le hMulEqBy_199 | exact (hsym _ _).trans_le hMulEqBy_93
      | exact (hsym _ _).trans_le hMulEqBy_134 | exact (hsym _ _).trans_le hMulEqBy_283
      | simp [coordinateWronskian]
  have hNormLeMul : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [hBallIdentity_2]
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
      exact Finset.sup_le fun q _ => hallImpl q.1 q.2
    by_contra hc
    push Not at hc
    have hE0 : 0 < E := lt_of_lt_of_le (hlk ▸ hLtOfLtOfLeIdentity_5) hc
    rw [hTdef, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos hE0 inlInr)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * coordinateWronskian D b 0 1 / (b 1 * eighthPowerDifference b)) ≤ E := by
    refine bBound_29 w (mul_ne_zero (hNeInProof 1) hbe)
      (show b 1 * eighthPowerDifference b * (b 0 ^ 7 * coordinateWronskian D b 0 1 / (b 1 * eighthPowerDifference b)) = b 0 ^ 7 * coordinateWronskian D b 0 1 by
        field_simp [hNeInProof 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← h01Impl]
    calc m ^ 7 * w (coordinateWronskian D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right hIsIntegralEqBy_8 _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (eighthPowerDifference b) * E := by gcongr
  have hPowEqU : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (valueNeZero_439 (K := K)))
  rw [equivPermEqLam D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ hPowEqU
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (hNormLeMul.trans_eq hlk)) hPowEqU

theorem primrecSuccEqOfLex_15 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]

theorem ofLexIdentity_17 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_39 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_15, primrecSuccEqOfLex_15, primrecSuccEqOfLex_15,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_168 (γ : Γ) : primrecSucc γ⁻¹ = -primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, primrecSuccEqOfLex_15, primrecSuccEqOfLex_15, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem primrecSuccIdentity_120 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ / γ') = primrecSucc γ - primrecSucc γ' := by
  rw [div_eq_mul_inv, primrecSuccIdentity_39 h (inv_ne_zero h'), primrecSuccIdentity_168,
    sub_eq_add_neg]

theorem primrecSuccIdentity_186 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, primrecSuccEqOfLex_15]; simp
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_39 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem withZeroNeZeroIffExistsLt_7 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [ofLexIdentity_17, ofLexIdentity_17] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem ltOfLeOfLtZeroLeLt_3 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : primrecSucc γ = primrecSucc γ') :
    logLeNatAbs γ < logLeNatAbs γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [primrecSuccEqOfLex_15, primrecSuccEqOfLex_15, neg_inj] at ho
  rw [ofLexIdentity_17, ofLexIdentity_17]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem mapZeroNotLtZeroLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have derivationInProof_133 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr derivationInProof_133
  have hMem_25 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply withZeroNeZeroIffExistsLt_7 hMem_25 derivationInProof_133
  rw [S.size, S.size]
  exact ltOfLeOfLtZeroLeLt_3 ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])


theorem charZeroCharZeroOfInjectiveAlgebra_47 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : SubMatrixRelEqCases D b) (hX : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound b < 1) (h23 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3))
    (hl : S.finsuppStrictBound (lam D b - algebraMap K F κ) < S.finsuppStrictBound (algebraMap K F κ))
    (hg : S.finsuppStrictBound (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.finsuppStrictBound (algebraMap K F (8 * κ)))
    (hres : MeasureSubgroupEquivCondition S d) (hd : S.w d (essFiniteTypeEqTrdeg D b) = X ∨ primrecSucc (eighthPowerGapRatio (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNeInProof := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have hR0Impl : b 1 / b 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hAddLeArithmetic : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have hG0Impl : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hAddLeArithmetic (pow_ne_zero _ (hNeInProof 3))
  have hLamIdentity_12 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, coordinateWronskian, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.finsuppStrictBound (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have h8Impl : S.finsuppStrictBound (algebraMap K F (8 * κ)) = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 * S.finsuppStrictBound (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hAlgebraMapDistinct_29 : S.finsuppStrictBound (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [h8Impl]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) hR0Impl).2 κ (by rw [hLamIdentity_12]; exact hl)
  have hG := (hc (eighthPowerDifference b / b 3 ^ 8) hG0Impl).2 (8 * κ) hg
  rcases hd with hd | hd
  · have hLdNonneg := mapZeroNotLtZeroLt S d hl
    have hlam : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) hLdNonneg
      rwa [add_sub_cancel] at e
    have hLamNonneg_2 : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have hPrimrecSuccIdentity_2 : primrecSucc (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have evalIdentity_27 : essFiniteTypeEqTrdeg D b = lam D b ^ 2 * (eighthPowerDifference b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := hNeInProof 1
      have := hNeInProof 3
      unfold essFiniteTypeEqTrdeg
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have subgroupZMod_3 : primrecSucc (S.w d (essFiniteTypeEqTrdeg D b)) = 2 * primrecSucc (S.w d (lam D b)) + primrecSucc (S.w d (eighthPowerDifference b / b 3 ^ 8)) -
        (primrecSucc (S.w d 2) + 4 * primrecSucc (S.w d (b 1 / b 3))) := by
      rw [evalIdentity_27, map_div₀, map_mul, map_mul, map_pow, map_pow,
        primrecSuccIdentity_120 (mul_ne_zero (pow_ne_zero _ (nz _ hLamNonneg_2)) (nz _ hG0Impl))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hR0Impl))),
        primrecSuccIdentity_39 (pow_ne_zero _ (nz _ hLamNonneg_2)) (nz _ hG0Impl),
        primrecSuccIdentity_39 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hR0Impl)),
        primrecSuccIdentity_186 (nz _ hLamNonneg_2), primrecSuccIdentity_186 (nz _ hR0Impl)]
      push_cast
      ring
    rw [hd, hX, hlam, S.const d κ, hPrimrecSuccIdentity_2] at subgroupZMod_3
    have hMapRingHomIdentity : primrecSucc (S.w d (eighthPowerDifference b / b 3 ^ 8)) = 4 * primrecSucc (S.w d (b 1 / b 3)) := by linarith
    rw [hMapRingHomIdentity, h8Impl] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.finsuppStrictBound 4)] at hG
    have h2 : S.finsuppStrictBound 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 3)))
      (Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ 3))
    have symbolInProof_4 : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) < maxCoordinateValuation S.finsuppStrictBound b := by
      have e := hem
      unfold firstPairValuationRatio at e
      rwa [div_lt_one₀ hpos] at e
    have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation S.finsuppStrictBound b = S.finsuppStrictBound (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.finsuppStrictBound (b i)
      have hi' : maxCoordinateValuation S.finsuppStrictBound b = S.finsuppStrictBound (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) symbolInProof_4))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) symbolInProof_4))
      · exact hi'.trans h23
      · exact hi'
    rw [hLtOfLtOfLeDistinct_2] at symbolInProof_4
    have h0 : S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 3) := lt_of_le_of_lt (le_max_left _ _) symbolInProof_4
    have h1 : S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 3) := lt_of_le_of_lt (le_max_right _ _) symbolInProof_4
    have hbe : S.finsuppStrictBound (eighthPowerDifference b) < S.finsuppStrictBound (b 3 ^ 8) := by
      unfold eighthPowerDifference
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have hDir_7 := mapZeroNotLtZeroLt S d hbe
    have h2InProof_3 : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + eighthPowerDifference b := by
        unfold eighthPowerDifference
        linear_combination -hb.eq
      have e8 : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ hDir_7]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' e8
    have hMaxIdentity_15 : maxCoordinateValuation (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (mapZeroNotLtZeroLt S d h0).le
      · exact (mapZeroNotLtZeroLt S d h1).le
      · exact h2InProof_3
      · exact le_rfl
    have hnb : eighthPowerGapRatio (S.w d) b = S.w d (eighthPowerDifference b / b 3 ^ 8) := by
      unfold eighthPowerGapRatio
      rw [hMaxIdentity_15, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact hAlgebraMapDistinct_29 hG.symm

theorem primrecSuccIff_44 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem mulEqPrimrecSucc_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' ∧ primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem ltTrichotomyEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : logLeNatAbs γ = logLeNatAbs γ')
    (h2 : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (primrecSuccIff_44 h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (primrecSuccIff_44 h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def withZeroMap_3 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp; rfl }

theorem multiplicativeIdentity_33 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap_3 (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem monotoneInProof_62 : Monotone withZeroMap_3 := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [multiplicativeIdentity_33, multiplicativeIdentity_33, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem primrecSuccIdentity_22 (γ : Γ) :
    logLeNatAbs (withZeroMap_3 γ) = logLeNatAbs γ ∧ primrecSucc (withZeroMap_3 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [logLeNatAbs, primrecSucc]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [multiplicativeIdentity_33]
  simp [logLeNatAbs, primrecSucc]

theorem primrecSuccIff_29 {γ : Γ} (h : γ ≠ 0) :
    (γ < withZeroMap_3 γ ↔ 0 < primrecSucc γ) ∧ (withZeroMap_3 γ < γ ↔ primrecSucc γ < 0) ∧
      (withZeroMap_3 γ = γ ↔ primrecSucc γ = 0) := by
  have h' : withZeroMap_3 γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [multiplicativeIdentity_33]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := primrecSuccIdentity_22 γ
  refine ⟨?_, ?_, ?_⟩
  · rw [primrecSuccIff_44 h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [primrecSuccIff_44 h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact ltTrichotomyEq h' h h1 (h2.trans e.symm)


theorem valueNeZero_451 {γ : Γ} (h : γ ≠ 0) : withZeroMap_3 γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [multiplicativeIdentity_33]; exact WithZero.coe_ne_zero

theorem proj3_apply {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    w.map ⟨withZeroMap_3, monotoneInProof_62⟩ x = withZeroMap_3 (w x) := rfl

theorem monotoneIdentity_18 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    withZeroMap_3 (maxCoordinateValuation w b) = maxCoordinateValuation (w.map ⟨withZeroMap_3, monotoneInProof_62⟩) b := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_62 (by simp)]
  rfl

theorem monotoneIdentity_19 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    withZeroMap_3 (firstPairValuationRatio w b) = firstPairValuationRatio (w.map ⟨withZeroMap_3, monotoneInProof_62⟩) b ∧
    withZeroMap_3 (smallerPairValuationRatio w b) = smallerPairValuationRatio (w.map ⟨withZeroMap_3, monotoneInProof_62⟩) b ∧
    withZeroMap_3 (eighthPowerGapRatio w b) = eighthPowerGapRatio (w.map ⟨withZeroMap_3, monotoneInProof_62⟩) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold firstPairValuationRatio
    rw [map_div₀, monotoneIdentity_18, Monotone.map_max monotoneInProof_62]
    rfl
  · unfold smallerPairValuationRatio
    rw [map_div₀, monotoneIdentity_18, Monotone.map_min monotoneInProof_62,
      Monotone.map_max monotoneInProof_62, Monotone.map_max monotoneInProof_62]
    rfl
  · unfold eighthPowerGapRatio
    rw [map_div₀, map_pow, monotoneIdentity_18]
    rfl

theorem monotoneIdentity_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) :
    S.finsuppStrictBound.map ⟨withZeroMap_3, monotoneInProof_62⟩ = S.finsuppStrictBound ∧
      (S.w d).map ⟨withZeroMap_3, monotoneInProof_62⟩ = S.finsuppStrictBound := by
  have h0 : ∀ g, withZeroMap_3 (S.finsuppStrictBound g) = S.finsuppStrictBound g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (primrecSuccIff_29 ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.hPrimrecSuccEqZero g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [proj3_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg
  exact ltTrichotomyEq (valueNeZero_451 ha) (valueNeZero_451 hb)
    (by rw [(primrecSuccIdentity_22 _).1, (primrecSuccIdentity_22 _).1, S.size])
    (by rw [(primrecSuccIdentity_22 _).2, (primrecSuccIdentity_22 _).2])

theorem oneBound_361 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    firstPairValuationRatio w b ≤ 1 := by
  unfold firstPairValuationRatio
  rcases eq_or_ne (maxCoordinateValuation w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem xIdentity_204 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.finsuppStrictBound g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact ltTrichotomyEq ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.hPrimrecSuccEqZero, subgroupZMod_3])

theorem unfoldMonotone {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (_hb : ∀ k, b k ≠ 0) (h : CondSuccCondition S.finsuppStrictBound b) (d : S.Dir) :
    CondSuccCondition (S.w d) b := by
  unfold CondSuccCondition at *
  by_contra hc
  have h1 := monotoneInProof_62 (not_lt.mp hc)
  rw [map_mul, map_pow, (monotoneIdentity_19 _ _).2.1, (monotoneIdentity_19 _ _).2.2,
    ← proj3_apply (S.w d),
    (monotoneIdentity_10 S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem maxIdentity_129 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem oneIdentity_486 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : smallerPairValuationRatio w b = 1) : firstPairValuationRatio w b = 1 := by
  refine le_antisymm (oneBound_361 w b) ?_
  rw [← h]
  unfold smallerPairValuationRatio firstPairValuationRatio
  rw [div_eq_mul_inv, div_eq_mul_inv]
  gcongr; exact min_le_left _ _

theorem maxIdentityMatrix {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : firstPairValuationRatio w b < 1) (h2 : firstPairValuationRatio w (existsFrameFlat b) < 1) : False := by
  have hN : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
    rw [maxIdentity_129, maxIdentity_129]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold firstPairValuationRatio at h1 h2
  rw [hN] at h2
  have h : maxCoordinateValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := maxIdentity_129 w b
  simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      ] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem primrecSuccPos_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : firstPairValuationRatio S.finsuppStrictBound b = 1) (h : firstPairValuationRatio (S.w d) b < 1) :
    0 < primrecSucc (firstPairValuationRatio (S.w d) b) := by
  have hr : withZeroMap_3 (firstPairValuationRatio (S.w d) b) = 1 := by
    rw [(monotoneIdentity_19 _ _).1, (monotoneIdentity_10 S d).2, h1]
  have h0 : firstPairValuationRatio (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (primrecSuccIff_29 h0).1.mp (hr ▸ h)

theorem d1NePrimrecSucc (hI : ValuationBoundUltrafilterCarrier) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (aevalElim_16 : ∀ s, SubMatrixRelEqCases D (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)))
    (flatAlgebraMap : ∀ s, Flat S (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X ∧
      EtaleCoordinatesCondition_4 S (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) L)
    (hlt : X < S.finsuppStrictBound 2 * L ^ 2)
    (algebraMapInProof_147 : ∀ s, MatrixAlgCondition S (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) ∧
      smallerPairValuationRatio S.finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < primrecSucc (firstPairValuationRatio (S.w d1) (resultantIffRoots false (evalEqZero_3 (algebraMap K F z) i a))) ∧
      0 < primrecSucc (firstPairValuationRatio (S.w d2) (resultantIffRoots true (evalEqZero_3 (algebraMap K F z) i a))) ∧
      ∀ s, CondSuccCondition S.finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (aevalElim_16 s) L (flatAlgebraMap s).1 (flatAlgebraMap s).2).2 hlt (algebraMapInProof_147 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (algebraMapInProof_147 false).1
  have he : existsFrameFlat (resultantIffRoots false (evalEqZero_3 (algebraMap K F z) i a)) =
      resultantIffRoots true (evalEqZero_3 (algebraMap K F z) i a) := by simp [resultantIffRoots]
  rw [he] at h2
  refine ⟨d1, d2, ?_, primrecSuccPos_3 S _ d1 (oneIdentity_486 _ _ (algebraMapInProof_147 false).2) h1,
    primrecSuccPos_3 S _ d2 (oneIdentity_486 _ _ (algebraMapInProof_147 true).2) h2, fun s => (hIn s).1⟩
  intro hdd
  rw [hdd] at h1
  rw [← he] at h2
  exact maxIdentityMatrix _ _ ((aevalElim_16 false).ne 0) h1 h2


theorem prodMemUnivImage {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (hNeInProof : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ univImage N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ hNeInProof j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem oneIdentity_258 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h8Impl : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'

theorem valuationIdentity_242 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0)
    (ha : SubMatrixRelEqCases D a) (δ : F → F) (q : Fin 3 × Bool) (hq : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) :
    ∃ g ∈ algebraMapIff D δ a ζ, ∀ v : Valuation F Γ, v (essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hvImpl := fun v => oneIdentity_258 v ζ hζ
  have hValueNonneg_2 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, c3Impl, hmn, hplImpl, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 c3Impl : F), m ≠ n ∧
      coordinateWronskian D (subMemSubmodule a ζ q) 3 1 = c * coordinateWronskian D a m n ∧ subMemSubmodule a ζ q 1 = c1 * a p ∧ subMemSubmodule a ζ q 3 = c3Impl * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v c3Impl = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3], by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat], by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3], by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat], by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3], fun v => by simp [hvImpl v]⟩
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat],
        by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat], fun v => by simp [hvImpl v]⟩
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21]
      ring
  have hbe : eighthPowerDifference (subMemSubmodule a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, coordinateWronskian D a m n, eighthPowerDifference (subMemSubmodule a ζ q)] j ∈ rangeEqTop D δ a ζ := by
    intro j
    fin_cases j
    · simp [rangeEqTop]
    · simp [rangeEqTop]
      fin_cases p <;> simp
    · simp [rangeEqTop]
      fin_cases r <;> simp
    · simp only [rangeEqTop, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [rangeEqTop]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [subMemSubmodule, resultantIffRoots, equivPermLam]
  have hNeInProof : ∀ j, ![2, a p, a r, coordinateWronskian D a m n, eighthPowerDifference (subMemSubmodule a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.atTopAlgebraMap m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, coordinateWronskian D a m n, eighthPowerDifference (subMemSubmodule a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    prodMemUnivImage _ _ hmem hNeInProof _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : c3Impl ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have hidImpl : essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q) = c ^ 2 / (c1 ^ 6 * c3Impl ^ 6) *
      ∏ j, ![2, a p, a r, coordinateWronskian D a m n, eighthPowerDifference (subMemSubmodule a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold essFiniteTypeEqTrdeg lam
    rw [hplImpl, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp

  rw [hidImpl, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem valueNeZero_433 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : firstPairValuationRatio w b ≠ 0 := by
  unfold firstPairValuationRatio
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : maxCoordinateValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem xIdentity_181 {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aevalMvPolynomial_21 : D ζ = 0) (ha : SubMatrixRelEqCases D a) (B : Set F) (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0) (q : Fin 3 × Bool) (hq : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q)) = X) : (C.S y).w d' (essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, hvImpl⟩ := valuationIdentity_242 D a ζ hζ aevalMvPolynomial_21 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [hvImpl] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have hPrimrecSuccEqZero_8 : primrecSucc ((C.S y).w d' g) = 0 := by rw [ho, h, subgroupZMod_3, neg_zero]
  exact ltTrichotomyEq ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, subgroupZMod_3]; simp)
    (by rw [hPrimrecSuccEqZero_8, subgroupZMod_3])

theorem primrecSucc_6 (hM : SubmonoidEndCondition_2) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : SubMatrixRelEqCases D a) (B : Set F) (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0) (aevalMvPolynomial_21 : D ζ = 0) (q : Fin 3 × Bool) (hq : SubMatrixRelEqCases D (subMemSubmodule a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    primrecSucc (firstPairValuationRatio ((C.S y).w d') (subMemSubmodule a ζ q)) = -primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) ∧
      (0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) →
        firstPairValuationRatio (C.S y).finsuppStrictBound (subMemSubmodule a ζ q) < firstPairValuationRatio (C.S x).finsuppStrictBound (subMemSubmodule a ζ q)) ∧
      (primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) < 0 →
        firstPairValuationRatio (C.S x).finsuppStrictBound (subMemSubmodule a ζ q) < firstPairValuationRatio (C.S y).finsuppStrictBound (subMemSubmodule a ζ q)) ∧
      (CondSuccCondition ((C.S x).w d) (subMemSubmodule a ζ q) → CondSuccCondition ((C.S y).w d') (subMemSubmodule a ζ q)) ∧
      ((C.S x).w d (essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q)) = X → (C.S y).w d' (essFiniteTypeEqTrdeg D (subMemSubmodule a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ algebraMapIff D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, hLogBound, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  have hgT : g ∈ algebraMapIff D ((C.S x).δ d) a ζ := by
    obtain ⟨e, heImpl, rfl⟩ := hg
    exact ⟨e, fun k => (heImpl k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g hgT
  have ofRealIdentity : firstPairValuationRatio (C.S x).finsuppStrictBound (subMemSubmodule a ζ q) = withZeroMap_3 (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) := by
    rw [(monotoneIdentity_19 _ _).1, (monotoneIdentity_10 _ d).2]
  have subIffAsIdeal : firstPairValuationRatio (C.S y).finsuppStrictBound (subMemSubmodule a ζ q) = withZeroMap_3 (firstPairValuationRatio ((C.S y).w d') (subMemSubmodule a ζ q)) := by
    rw [(monotoneIdentity_19 _ _).1, (monotoneIdentity_10 _ d').2]
  have casesZero := valueNeZero_451 (valueNeZero_433 ((C.S x).w d) _ hq.ne)
  have ny := valueNeZero_451 (valueNeZero_433 ((C.S y).w d') _ hq.ne)
  have hlg : logLeNatAbs (withZeroMap_3 (firstPairValuationRatio ((C.S y).w d') (subMemSubmodule a ζ q))) =
      logLeNatAbs (withZeroMap_3 (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q))) -
        len * primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) := by
    rw [(primrecSuccIdentity_22 _).1, (primrecSuccIdentity_22 _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, hLogBound.mp,
    xIdentity_181 D a ζ hζ aevalMvPolynomial_21 ha B C X hX subgroupZMod_3 q hq he⟩
  · rw [ofRealIdentity, subIffAsIdeal, primrecSuccIff_44 ny casesZero]
    left
    rw [hlg]
    have : (0 : ℝ) < len * primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [ofRealIdentity, subIffAsIdeal, primrecSuccIff_44 casesZero ny]
    left
    rw [hlg]
    have : len * primrecSucc (firstPairValuationRatio ((C.S x).w d) (subMemSubmodule a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem zeroLtIffValuationEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : CondSuccCondition w b) (hem : firstPairValuationRatio w b < 1) : firstPairValuationRatio w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := maxIdentity_129 w b
  have hn : maxCoordinateValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
    unfold firstPairValuationRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : maxCoordinateValuation w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have hscImpl : smallerPairValuationRatio w b = firstPairValuationRatio w b := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (eighthPowerDifference b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold CondSuccCondition eighthPowerGapRatio at hN
    rw [hscImpl] at hN; unfold firstPairValuationRatio at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have h01Impl : w (b 0) = w (b 1) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have h8Impl : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w h8Impl
      unfold eighthPowerDifference at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have h8Impl : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w h8Impl
      unfold eighthPowerDifference at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have hSubEqMvPolynomial : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < maxCoordinateValuation w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have hMulEqZeroIdentity_2 : w (b 2) = w (b 3) := by
    by_contra hNeInProof
    rw [hSubEqMvPolynomial] at hbe
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have h8Impl : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w h8Impl, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have h8Impl : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w h8Impl, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold firstPairValuationRatio
  rw [h23, h01Impl, hMulEqZeroIdentity_2, max_self, max_self, ← h01Impl, Valuation.map_div]

theorem primrecSuccNeg_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) (hN : CondSuccCondition S.finsuppStrictBound b) (hem : firstPairValuationRatio S.finsuppStrictBound b < 1)
    (d : S.Dir) (hd : primrecSucc (firstPairValuationRatio (S.w d) b) ≠ 0) :
    ∃ d', primrecSucc (firstPairValuationRatio (S.w d') b) * primrecSucc (firstPairValuationRatio (S.w d) b) < 0 := by
  have key : ∀ e, firstPairValuationRatio (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := unfoldMonotone S b hb.ne hN e
    have hr : withZeroMap_3 (firstPairValuationRatio (S.w e) b) = firstPairValuationRatio S.finsuppStrictBound b := by
      rw [(monotoneIdentity_19 _ _).1, (monotoneIdentity_10 S e).2]
    have symbolInProof_4 : firstPairValuationRatio (S.w e) b < 1 := by
      by_contra hc
      have := monotoneInProof_62 (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := monotoneInProof_62 (not_lt.mp hc)
      rw [map_one, ← proj3_apply (S.w e),
        (monotoneIdentity_10 S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact zeroLtIffValuationEq (S.w e) b hb.eq hb.ne h4 hN' symbolInProof_4
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => primrecSucc (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hallImpl : ∀ e, 0 ≤ -primrecSucc (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -primrecSucc (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos hallImpl ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have hallImpl : ∀ e, 0 ≤ primrecSucc (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos hallImpl ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem oneIdentity_246 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.finsuppStrictBound (b j) = maxCoordinateValuation S.finsuppStrictBound b)
    (hr : ∀ k, ∃ c : K, S.finsuppStrictBound (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    firstPairValuationRatio (S.w e) b = 1 := by
  have hInrIdentity_3 : ∀ g, withZeroMap_3 (S.w e g) = S.finsuppStrictBound g := fun g => by
    rw [← proj3_apply (S.w e),
      (monotoneIdentity_10 S e).2]
  have hje : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := monotoneInProof_62 (not_lt.mp h)
      rw [map_one, hInrIdentity_3] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.finsuppStrictBound (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ k)
    have hc1 : S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have hNeInProof : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (primrecSuccIff_29 hNeInProof).2.2.mpr (S.const e c), hInrIdentity_3]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hje)] at hq
  have hn : maxCoordinateValuation (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold firstPairValuationRatio
  rw [hm, hn, div_self hje]

theorem algebraMapLtOne_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (algebraMapInProof_147 : ¬ MatrixAlgCondition S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.finsuppStrictBound (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.finsuppStrictBound (b j) = maxCoordinateValuation S.finsuppStrictBound b) :
    ∀ k, ∃ c : K, S.finsuppStrictBound (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.finsuppStrictBound (b k) = S.finsuppStrictBound (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : maxCoordinateValuation S.finsuppStrictBound b = maxCoordinateValuation S.finsuppStrictBound a := by
    unfold maxCoordinateValuation
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ _)
  have hj' : S.finsuppStrictBound (a (π j)) = maxCoordinateValuation S.finsuppStrictBound a := by rw [← hwb, hj, hn]
  intro k
  unfold MatrixAlgCondition at algebraMapInProof_147
  push Not at algebraMapInProof_147
  obtain ⟨c, hc⟩ := algebraMapInProof_147 (π j) (π k) hj'
  have hujImpl : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have hMapZeroDistinct_12 : u j ≠ 0 := fun h => hujImpl (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem primrecSuccEqZero_138 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3)
    (s : Bool) (algebraMapInProof_147 : ¬ MatrixAlgCondition S a) (h1 : firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : primrecSucc (firstPairValuationRatio (S.w d) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a))) = 0 := by
  have hz1Impl : S.finsuppStrictBound (algebraMap K F z) = 1 := by
    have h8Impl : S.finsuppStrictBound (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.finsuppStrictBound (algebraMap K F z)) 1 with h | h | h
    · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'
  set b := resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a) with hBEqMatrix
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.finsuppStrictBound (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [hz1Impl],
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [hz1Impl],
        fun k => by fin_cases k <;> simp [hBEqMatrix, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have complexInProof_10 : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.finsuppStrictBound (b j) = maxCoordinateValuation S.finsuppStrictBound b := by
    have hn : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (complexInProof_10 0)))
      (Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ 0)))
    have he : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) = maxCoordinateValuation S.finsuppStrictBound b := by
      unfold firstPairValuationRatio at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := oneIdentity_246 S b complexInProof_10 j hj hjm
    (algebraMapLtOne_12 S a b ha.ne algebraMapInProof_147 π hπ u hu hb j hjm) d
  rw [hem]
  simp [primrecSucc]; rfl

theorem xLtPow_5 {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem xLtPow_4 {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem wellFoundedIsTrans {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem dirInProof_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).finsuppStrictBound 2 = (C.S y).finsuppStrictBound 2)
    (hstepImpl : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      primrecSucc (firstPairValuationRatio ((C.S y).w d') (b s)) = -primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) ∧
      (0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) → firstPairValuationRatio (C.S y).finsuppStrictBound (b s) < firstPairValuationRatio (C.S x).finsuppStrictBound (b s)) ∧
      (primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0 → firstPairValuationRatio (C.S x).finsuppStrictBound (b s) < firstPairValuationRatio (C.S y).finsuppStrictBound (b s)) ∧
      (CondSuccCondition ((C.S x).w d) (b s) → CondSuccCondition ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (essFiniteTypeEqTrdeg D (b s)) = X → (C.S y).w d' (essFiniteTypeEqTrdeg D (b s)) = X))
    (dirInProof_10 : ∀ s x (d : (C.S x).Dir), 0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (edgeInProof_7 : ∀ s x (d : (C.S x).Dir), CondSuccCondition ((C.S x).w d) (b s) → primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (valuationAlgebraMap_5 : ∀ s x, CondSuccCondition (C.S x).finsuppStrictBound (b s) → ∀ d, CondSuccCondition ((C.S x).w d) (b s))
    (dirInProof_13 : ∀ s x, CondSuccCondition (C.S x).finsuppStrictBound (b s) → firstPairValuationRatio (C.S x).finsuppStrictBound (b s) < 1 → ∀ d,
      primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', primrecSucc (firstPairValuationRatio ((C.S x).w d') (b s)) * primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0)
    (dirInProof_17 : ∀ s x, ¬ MatrixAlgCondition (C.S x) a → firstPairValuationRatio (C.S x).finsuppStrictBound (b s) = 1 →
      ∀ d, primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, firstPairValuationRatio (C.S x).finsuppStrictBound (b s) ≤ 1)
    (dirInProof_16 : ∀ s x d0, firstPairValuationRatio (C.S x).finsuppStrictBound (b s) < 1 → ¬ CondSuccCondition (C.S x).finsuppStrictBound (b s) →
      CondSuccCondition ((C.S x).w d0) (b s) →
      X = (C.S x).finsuppStrictBound 2 * firstPairValuationRatio (C.S x).finsuppStrictBound (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (CondSuccCondition ((C.S x).w d) (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (essFiniteTypeEqTrdeg D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (CondSuccCondition ((C.S x).w d) (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0) ∧
          (CondSuccCondition ((C.S x).w d') (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S x).w d') (b s)) < 0)))
    (dirInProof_18 : ∀ s x, CondSuccCondition (C.S x).finsuppStrictBound (b s) →
      (C.S x).finsuppStrictBound (essFiniteTypeEqTrdeg D (b s)) < X ∨ ∀ d, (C.S x).w d (essFiniteTypeEqTrdeg D (b s)) = X)
    (dirInProof_12 : ∀ s x, MatrixAlgCondition (C.S x) a → (C.S x).finsuppStrictBound (essFiniteTypeEqTrdeg D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (essFiniteTypeEqTrdeg D (b s)) = X → (C.S x).finsuppStrictBound (essFiniteTypeEqTrdeg D (b s)) = X)
    (hsplit : ∀ x, MatrixAlgCondition (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < primrecSucc (firstPairValuationRatio ((C.S x).w d1) (b false)) ∧
      0 < primrecSucc (firstPairValuationRatio ((C.S x).w d2) (b true)) ∧ ∀ s, CondSuccCondition (C.S x).finsuppStrictBound (b s))
    (dirInProof_11 : ∃ x, MatrixAlgCondition (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, firstPairValuationRatio (C.S x).finsuppStrictBound (b s) < 1 ∧ ¬ CondSuccCondition (C.S x).finsuppStrictBound (b s) ∧
      CondSuccCondition ((C.S x).w d0) (b s) ∧ ∀ d, PrimrecSuccPlaceCondition (C.S x) (b s) d → MeasureSubgroupEquivCondition (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have evalIdentity_27 : ∀ s x, (∃ d, 0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) ∧ CondSuccCondition ((C.S x).w d) (b s) ∧
      (C.S x).w d (essFiniteTypeEqTrdeg D (b s)) = X) →
      X < (C.S x).finsuppStrictBound 2 * firstPairValuationRatio (C.S x).finsuppStrictBound (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine wellFoundedIsTrans (fun x => OrderDual.toDual (firstPairValuationRatio (C.S x).finsuppStrictBound (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, hDerivativeIdentity_3⟩ hlt
    have hw := hw0 s x d hDerivativeIdentity_3
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases inlInr : CondSuccCondition (C.S x).finsuppStrictBound (b s)
      · rcases dirInProof_18 s x inlInr with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := dirInProof_13 s x inlInr hem d hd.ne'
          have hneg : primrecSucc (firstPairValuationRatio ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', heImpl⟩ := edgeInProof_7 s x d' (valuationAlgebraMap_5 s x inlInr d') hneg
          obtain ⟨subgroupZMod_3, -, hupImpl, hNe, hXe⟩ := hstepImpl s x e'.1 d' e'.2 heImpl
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (hupImpl hneg))
            ⟨e'.2, by rw [subgroupZMod_3]; omega, hNe (valuationAlgebraMap_5 s x inlInr d'), hXe (h d')⟩
            (xLtPow_4 (h2 e'.1 x ▸ hlt) (hupImpl hneg).le)
      · have := (dirInProof_16 s x d hem inlInr hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases algebraMapInProof_147 : MatrixAlgCondition (C.S x) a
      · exact absurd hw (dirInProof_12 s x algebraMapInProof_147).ne
      · have := dirInProof_17 s x algebraMapInProof_147 hem d
        omega
  have hdfImpl : ∀ s y, ¬ H.core y → firstPairValuationRatio (C.S y).finsuppStrictBound (b s) < 1 → primrecSucc (firstPairValuationRatio ((C.S y).w (H.up y)) (b s)) < 0 →
      CondSuccCondition ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      firstPairValuationRatio (C.S r).finsuppStrictBound (b s) < 1 ∧ ¬ CondSuccCondition (C.S r).finsuppStrictBound (b s) ∧ ∃ d0, CondSuccCondition ((C.S r).w d0) (b s) := by
    intro s
    refine wellFoundedIsTrans H.height _ ?_
    intro y IH hc hem hu hNu
    by_cases inlInr : CondSuccCondition (C.S y).finsuppStrictBound (b s)
    · obtain ⟨d, hd⟩ := dirInProof_13 s y inlInr hem (H.up y) hu.ne
      have hpos : 0 < primrecSucc (firstPairValuationRatio ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', heImpl⟩ := dirInProof_10 s y d hpos
      rcases H.side _ _ heImpl with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hcyImpl, -⟩
      · obtain ⟨subgroupZMod_3, hdn, -, hNe, -⟩ := hstepImpl s y e'.1 d e'.2 heImpl
        rw [hu'] at subgroupZMod_3 hNe
        obtain ⟨r, hr1, hr2Impl, hr3Impl⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [subgroupZMod_3]; omega)
          (hNe (valuationAlgebraMap_5 s y inlInr d))
        exact ⟨r, hr1, hr2Impl.trans hh.le, hr3Impl⟩
      · have hExteriorPowerGt : d = H.up y := hdu
        rw [hExteriorPowerGt] at hpos; omega
      · exact absurd hcyImpl hc
    · exact ⟨y, hc, le_rfl, hem, inlInr, _, hNu⟩
  have torsionPoints : ∀ s y, ¬ H.core y → 0 < primrecSucc (firstPairValuationRatio ((C.S y).w (H.up y)) (b s)) →
      CondSuccCondition ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).finsuppStrictBound 2 * firstPairValuationRatio (C.S y).finsuppStrictBound (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ MatrixAlgCondition (C.S m) a := by
    intro s
    refine wellFoundedIsTrans H.height _ ?_
    intro y IH hc hu hNu hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases inlInr : CondSuccCondition (C.S y).finsuppStrictBound (b s)
      · obtain ⟨d, hd⟩ := dirInProof_13 s y inlInr hem (H.up y) hu.ne'
        have hneg : primrecSucc (firstPairValuationRatio ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', heImpl⟩ := edgeInProof_7 s y d (valuationAlgebraMap_5 s y inlInr d) hneg
        rcases H.side _ _ heImpl with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hcyImpl, -⟩
        · obtain ⟨subgroupZMod_3, -, hupImpl, hNe, -⟩ := hstepImpl s y e'.1 d e'.2 heImpl
          rw [hu'] at subgroupZMod_3 hNe
          obtain ⟨m, hm1, hm2Impl, hMBound⟩ := IH e'.1 hh hc' (by rw [subgroupZMod_3]; omega) (hNe (valuationAlgebraMap_5 s y inlInr d))
            (xLtPow_4 (h2 e'.1 y ▸ hlt) (hupImpl hneg).le)
          exact ⟨m, hm1, hm2Impl.trans hh.le, hMBound⟩
        · have hExteriorPowerGt : d = H.up y := hdu
          rw [hExteriorPowerGt] at hneg; omega
        · exact absurd hcyImpl hc
      · have := (dirInProof_16 s y _ hem inlInr hNu).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases algebraMapInProof_147 : MatrixAlgCondition (C.S y) a
      · exact ⟨y, hc, le_rfl, algebraMapInProof_147⟩
      · have := dirInProof_17 s y algebraMapInProof_147 hem (H.up y)
        omega
  have hDir_16 : ∀ s r d0, firstPairValuationRatio (C.S r).finsuppStrictBound (b s) < 1 → ¬ CondSuccCondition (C.S r).finsuppStrictBound (b s) →
      CondSuccCondition ((C.S r).w d0) (b s) →
      X = (C.S r).finsuppStrictBound 2 * firstPairValuationRatio (C.S r).finsuppStrictBound (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (CondSuccCondition ((C.S r).w d) (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S r).w d) (b s)) < 0) ∧
        (CondSuccCondition ((C.S r).w d') (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem inlInr hN
    obtain ⟨hXe, h | h⟩ := dirInProof_16 s r d0 hem inlInr hN
    · obtain ⟨d, ⟨hNdImpl, hneg⟩, hDerivativeIdentity_3⟩ := h
      obtain ⟨e', heImpl⟩ := edgeInProof_7 s r d hNdImpl hneg
      obtain ⟨subgroupZMod_3, -, hupImpl, hNe, hSubgroupZModHstep⟩ := hstepImpl s r e'.1 d e'.2 heImpl
      exact (evalIdentity_27 s e'.1 ⟨e'.2, by rw [subgroupZMod_3]; omega, hNe hNdImpl, hSubgroupZModHstep hDerivativeIdentity_3⟩
        (h2 e'.1 r ▸ xLtPow_5 hX hXe (hupImpl hneg))).elim
    · exact ⟨hXe, h⟩
  have hValueNonneg_35 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).finsuppStrictBound 2 * firstPairValuationRatio (C.S r).finsuppStrictBound (b s) ^ 4 * L ^ 2 → CondSuccCondition ((C.S r).w d) (b s) →
      primrecSucc (firstPairValuationRatio ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ MatrixAlgCondition (C.S m) a := by
    intro s r d e' hXe hNdImpl hneg heImpl hc' hu'
    obtain ⟨subgroupZMod_3, -, hupImpl, hNe, -⟩ := hstepImpl s r e'.1 d e'.2 heImpl
    rw [hu'] at subgroupZMod_3 hNe
    exact torsionPoints s e'.1 hc' (by rw [subgroupZMod_3]; omega) (hNe hNdImpl)
      (h2 e'.1 r ▸ xLtPow_5 hX hXe (hupImpl hneg))
  have hrd : ∀ s r d0, ¬ H.core r → firstPairValuationRatio (C.S r).finsuppStrictBound (b s) < 1 → ¬ CondSuccCondition (C.S r).finsuppStrictBound (b s) →
      CondSuccCondition ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ MatrixAlgCondition (C.S m) a := by
    intro s r d0 hc hem inlInr hN
    obtain ⟨hXe, d, d', hdd, ⟨hNdImpl, hd⟩, ⟨hPowEqPowLePowLeft_3, hd'⟩⟩ := hDir_16 s r d0 hem inlInr hN
    have key : ∀ ddImpl : (C.S r).Dir, ddImpl ≠ H.up r → CondSuccCondition ((C.S r).w ddImpl) (b s) →
        primrecSucc (firstPairValuationRatio ((C.S r).w ddImpl) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ MatrixAlgCondition (C.S m) a := by
      intro ddImpl hNeInProof hNBound_4 hn
      obtain ⟨e', heImpl⟩ := edgeInProof_7 s r ddImpl hNBound_4 hn
      rcases H.side _ _ heImpl with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hcyImpl, -⟩
      · obtain ⟨m, hm1, hm2Impl, hMBound⟩ := hValueNonneg_35 s r ddImpl e' hXe hNBound_4 hn heImpl hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt hm2Impl hh, hMBound⟩
      · exact absurd hdu hNeInProof
      · exact absurd hcyImpl hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => hdd (h.trans h'.symm)) hPowEqPowLePowLeft_3 hd'
    · exact key d h hNdImpl hd
  have hno : ∀ x, ¬ H.core x → ¬ MatrixAlgCondition (C.S x) a := by
    refine wellFoundedIsTrans H.height _ ?_
    intro x IH hc algebraMapInProof_147
    obtain ⟨d1, d2, hdd, hp1, hp2, hN⟩ := hsplit x algebraMapInProof_147
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) → False := by
      intro s d hNeInProof hpos
      obtain ⟨e', heImpl⟩ := dirInProof_10 s x d hpos
      rcases H.side _ _ heImpl with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hcyImpl, -⟩
      · obtain ⟨subgroupZMod_3, hdn, -, hNe, -⟩ := hstepImpl s x e'.1 d e'.2 heImpl
        rw [hu'] at subgroupZMod_3 hNe
        obtain ⟨r, hr1, hr2Impl, hr3Impl, hr4, d0, hRLePow⟩ :=
          hdfImpl s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [subgroupZMod_3]; omega) (hNe (valuationAlgebraMap_5 s x (hN s) d))
        obtain ⟨m, hm1, hm2Impl, hMBound⟩ := hrd s r d0 hr1 hr3Impl hr4 hRLePow
        exact IH m ((lt_of_lt_of_le hm2Impl hr2Impl).trans hh) hm1 hMBound
      · exact hNeInProof hdu
      · exact hc hcyImpl
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => hdd (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, firstPairValuationRatio (C.S r).finsuppStrictBound (b s) < 1 → ¬ CondSuccCondition (C.S r).finsuppStrictBound (b s) →
      CondSuccCondition ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem inlInr hN
    by_contra hc
    obtain ⟨m, hm1, -, hMBound⟩ := hrd s r d0 hc hem inlInr hN
    exact hno m hm1 hMBound
  have hfsImpl : ∀ s x (d : (C.S x).Dir), H.core x → 0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) →
      CondSuccCondition ((C.S x).w d) (b s) → firstPairValuationRatio (C.S x).finsuppStrictBound (b s) ≤ 1 → ∃ y, H.core y ∧
      firstPairValuationRatio (C.S y).finsuppStrictBound (b s) < firstPairValuationRatio (C.S x).finsuppStrictBound (b s) ∧ ∃ d', primrecSucc (firstPairValuationRatio ((C.S y).w d') (b s)) < 0 ∧
      CondSuccCondition ((C.S y).w d') (b s) := by
    intro s x d hcx hpos hNdImpl hle1
    obtain ⟨e', heImpl⟩ := dirInProof_10 s x d hpos
    obtain ⟨subgroupZMod_3, hdn, -, hNe, -⟩ := hstepImpl s x e'.1 d e'.2 heImpl
    rcases H.side _ _ heImpl with ⟨hc', hu', hh⟩ | ⟨hPadicNormEqHk, -⟩ | ⟨-, hcyImpl, -⟩
    · rw [hu'] at subgroupZMod_3 hNe
      obtain ⟨r, hr1, -, hr3Impl, hr4, d0, hRLePow⟩ := hdfImpl s e'.1 hc' (lt_of_lt_of_le (hdn hpos) hle1)
        (by rw [subgroupZMod_3]; omega) (hNe hNdImpl)
      exact absurd (hrc s r d0 hr3Impl hr4 hRLePow) hr1
    · exact absurd hcx hPadicNormEqHk
    · exact ⟨e'.1, hcyImpl, hdn hpos, e'.2, by rw [subgroupZMod_3]; omega, hNe hNdImpl⟩
  have hcf : ∀ s x, H.core x → firstPairValuationRatio (C.S x).finsuppStrictBound (b s) < 1 → (∃ d', primrecSucc (firstPairValuationRatio ((C.S x).w d') (b s)) < 0 ∧
      CondSuccCondition ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, firstPairValuationRatio (C.S y).finsuppStrictBound (b s) < 1 ∧
      ¬ CondSuccCondition (C.S y).finsuppStrictBound (b s) ∧ CondSuccCondition ((C.S y).w d0) (b s) ∧
      ∀ d, PrimrecSuccPlaceCondition (C.S y) (b s) d → MeasureSubgroupEquivCondition (C.S y) d := by
    intro s
    refine wellFoundedIsTrans (fun x => firstPairValuationRatio (C.S x).finsuppStrictBound (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', hPowEqPowLePowLeft_3⟩
    by_cases inlInr : CondSuccCondition (C.S x).finsuppStrictBound (b s)
    · obtain ⟨d, hd⟩ := dirInProof_13 s x inlInr hem d' hd'.ne
      have hpos : 0 < primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, hcyImpl, hlt, hy⟩ := hfsImpl s x d hcx hpos (valuationAlgebraMap_5 s x inlInr d) hem.le
      exact IH y hlt hcyImpl (hlt.trans hem) hy
    · refine ⟨x, d', hem, inlInr, hPowEqPowLePowLeft_3, fun d hg => ?_⟩
      have hg' : CondSuccCondition ((C.S x).w d) (b s) ∧ primrecSucc (firstPairValuationRatio ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := hDir_16 s x d' hem inlInr hPowEqPowLePowLeft_3
      obtain ⟨e', heImpl⟩ := edgeInProof_7 s x d hg'.1 hg'.2
      rcases H.side _ _ heImpl with ⟨hc', hu', -⟩ | ⟨hPadicNormEqHk, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, hMBound⟩ := hValueNonneg_35 s x d e' hXe hg'.1 hg'.2 heImpl hc' hu'
        exact absurd hMBound (hno m hm1)
      · exact absurd hcx hPadicNormEqHk
      · exact hres
  obtain ⟨x0, hx0⟩ := dirInProof_11
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, hcyImpl, hlt, hy⟩ := hfsImpl false x0 d1 hc0 hp1 (valuationAlgebraMap_5 false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y hcyImpl (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem existsDirAlgebraMap (hC : Choice) (hF : ForAllDataValuationIdentityCondition) (hE : SubmonoidEndPlaceCondition) (hM : SubmonoidEndCondition_2) (hL : TopPermConditionCondition)
    (hI : ValuationBoundUltrafilterCarrier) (_hS : AddSubgroupSubmoduleCondition) (hR : IsAlgClosedCharZeroCondition_11) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (hm : PlaceMaxCondition K a) (hB : algebraMapIdentity D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (flatAlgebraMap : ∀ x s, Flat (C.S x) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X ∧
      EtaleCoordinatesCondition_4 (C.S x) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).finsuppStrictBound 2 * L ^ 2)
    (edgeInProof_7 : ∀ x s (d : (C.S x).Dir), PrimrecSuccPlaceCondition (C.S x) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (algebraMapInProof_147 : ∀ x s, MatrixAlgCondition (C.S x) a → MatrixAlgCondition (C.S x) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) ∧
      smallerPairValuationRatio (C.S x).finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, firstPairValuationRatio (C.S x).finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) < 1 ∧
      ¬ CondSuccCondition (C.S x).finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) ∧
      CondSuccCondition ((C.S x).w d0) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) ∧
      ∀ d, PrimrecSuccPlaceCondition (C.S x) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) d → MeasureSubgroupEquivCondition (C.S x) d := by
  have hZBound_5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : ∀ s, SubMatrixRelEqCases D (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).finsuppStrictBound (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).subgroupEquivIdentity hZBound_5 ha) (i, s)).1
  have hX : X ≠ 0 := (flatAlgebraMap C.root false).1.1
  have subgroupZMod_3 : primrecSucc X = 0 := (flatAlgebraMap C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (aevalElim_16 s) L (flatAlgebraMap x s).1 (flatAlgebraMap x s).2
  obtain ⟨dirInProof_11, -⟩ := hL K F D a z B C hz ha hm hB H
  refine dirInProof_2 C H a (fun s => resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X L hX
    (fun x y => (rootIdentity_3 a _ B C x).trans (rootIdentity_3 a _ B C y).symm)
    (fun s x y d d' he => primrecSucc_6 hM D a _ hZBound_5 ha B C X hX subgroupZMod_3
      (D.map_algebraMap z) (i, s) (aevalElim_16 s) he)
    (fun s x d hd => existsEdge hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => edgeInProof_7 x s d ⟨h1, h2⟩)
    (fun s x h d => unfoldMonotone (C.S x) _ (aevalElim_16 s).ne h d)
    (fun s x hN hem d hd => primrecSuccNeg_3 (C.S x) _ (aevalElim_16 s) hN hem d hd)
    (fun s x algebraMapInProof_147 h1 d => primrecSuccEqZero_138 (C.S x) a z hz ha i s algebraMapInProof_147 h1 d)
    (fun s x => oneBound_361 _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (algebraMapInProof_147 x s h).2).2 (algebraMapInProof_147 x s h).1).1)
    (fun s x d h => xIdentity_204 (C.S x) _ X hX subgroupZMod_3 d h)
    (fun x h => d1NePrimrecSucc hI (C.S x) a z hz i X L aevalElim_16 (flatAlgebraMap x) (hlt x)
      (fun s => algebraMapInProof_147 x s h)) dirInProof_11
  intro s x d0 hem hN inlInr
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (aevalElim_16 s) L d0 (flatAlgebraMap x s).1 (flatAlgebraMap x s).2 hem
    hN inlInr
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end IrreflCompSupEqSupCompOfIsTotalTheory

open IrreflCompSupEqSupCompOfIsTotalTheory in
theorem choiceCondition_2 : ChoiceCondition_2 := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L flatAlgebraMap x
  have hZBound_5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : ∀ s, SubMatrixRelEqCases D (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).finsuppStrictBound (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).subgroupEquivIdentity hZBound_5 ha) (i, s)).1
  have hFlatAlgebraMap : ∀ y s, Flat (C.S y) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X ∧
      EtaleCoordinatesCondition_4 (C.S y) (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [resultantIffRoots] using flatAlgebraMap y
    · have h0 : SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) := by simpa [resultantIffRoots] using aevalElim_16 false
      simpa [resultantIffRoots] using hS K F D (C.S y) (evalEqZero_3 (algebraMap K F z) i a) z X hz h0 L (flatAlgebraMap y).1 (flatAlgebraMap y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).finsuppStrictBound 2 * L ^ 2 := by
    intro y
    rw [rootIdentity_3 a _ B C y, ← rootIdentity_3 a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, inlInr, hres⟩ := existsDirAlgebraMap hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i hFlatAlgebraMap hlt (fun y s d hd => existsEdge hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s algebraMapInProof_147 => algebraMapEqOne_28 (C.S y) a z hz ha (i, s) algebraMapInProof_147)
  obtain ⟨hFDivisibility, hbrImpl⟩ := hR K F D (C.S y) _ z X hz (aevalElim_16 s) L d0 (hFlatAlgebraMap y s).1 (hFlatAlgebraMap y s).2 hem hN inlInr
  obtain ⟨h01Impl, h2, h3, hp⟩ := powIdentity_466 (C.S y) _ X L (aevalElim_16 s) (hFlatAlgebraMap y s).1 (hFlatAlgebraMap y s).2 hem hN hFDivisibility
  obtain ⟨κ, hl, hg⟩ := lamLtAlgebraMap_3 (C.S y) _ L (aevalElim_16 s) (hFlatAlgebraMap y s).2 hem hN h01Impl h2 h3 hp
  have subgroupZMod_3 : primrecSucc X = 0 := (hFlatAlgebraMap y s).1.2.1
  rcases hbrImpl with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact charZeroCharZeroOfInjectiveAlgebra_47 (C.S y) _ X d κ (aevalElim_16 s) subgroupZMod_3 hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact charZeroCharZeroOfInjectiveAlgebra_47 (C.S y) _ X d κ (aevalElim_16 s) subgroupZMod_3 hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end Arithmetic.FourTermEighthPowers
end
end
