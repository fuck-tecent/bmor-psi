import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.FiniteTypeSubalgebra -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace finiteTypeSubalgebra

theorem xEqHahnSeries {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem finitePlaceMaximalIdealInjEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (ho : primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', hl, ho]

theorem primrecSuccEqZero_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) :
    primrecSucc (S.w d g) = 0 := by
  by_contra hNeInProof
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNeInProof)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem yIdentity_95 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (Y : Γ) (hY : Y ≠ 0) (subgroupZMod_3 : primrecSucc Y = 0)
    (f : S.Dir → Γ) (rEqZero : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, logLeNatAbs (f d) = logLeNatAbs Y)
    (g : F) (hg0 : g ≠ 0) (hgl : logLeNatAbs (S.finsuppStrictBound g) = logLeNatAbs Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, logLeNatAbs (S.w d g) = logLeNatAbs (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ primrecSucc (f d) := fun d => by
    have := (valuationIffComap (rEqZero d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, primrecSucc (f d) ≤ primrecSucc (S.w d g) := fun d => (valuationIffComap (hw0 d) (rEqZero d) (hwl d)).mp (hg d)
  have h3 := primrecSuccEqZero_5 S g (fun d => le_trans (h1 d) (h2 d)) d
  exact finitePlaceMaximalIdealInjEq (rEqZero d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem neron {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q))
    (hx : ∀ d, X ^ 2 ≤ xi2 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    PostCarrier D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem maxIdentity_116 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem oneIdentity_302 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem algebraMapIdentity_359 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem mulIdentity_1394 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentityMapMulEq_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := mulIdentity_1394 a ζ q
  have hw : ∀ i, w (subMemSubmodule a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ _)

theorem algebraMapIdentity_513 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := mulIdentity_1394 a (algebraMap K F z) q
  have hD : ∀ i, D (subMemSubmodule a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, algebraMapIdentity_359]
  have hw : ∀ i j, w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) i j) = w (coordinateWronskian D a (σ i) (σ j)) :=
    fun i j => by
    have e : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) i j = c i * c j * coordinateWronskian D a (σ i) (σ j) := by
      unfold coordinateWronskian
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold maxWronskianRatio
  rw [mulIdentityMapMulEq_5 w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem subIdentity_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D b j i = - coordinateWronskian D b i j := by
  unfold coordinateWronskian; ring


theorem maxBound_70 {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem maxBound_55 {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem addLtG {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem mBound_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h8Impl : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (hm2Impl : w (coordinateWronskian D b 0 2) ≤ m) (hMBound : w (coordinateWronskian D b 1 3) ≤ m)
    (i j : Fin 4) : w (coordinateWronskian D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have hPowEqPowPos_6 : 0 < n ^ 7 := pow_pos hn 7
  have hPowEqPowLePowLeft_45 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have hDetFinThree : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp hDetFinThree).resolve_left h8Impl
  have tendstoGtAtTop : b 3 ^ 7 * coordinateWronskian D b 0 3 = b 1 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 0 2 := by
    unfold coordinateWronskian; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * coordinateWronskian D b 1 2 = b 0 ^ 7 * coordinateWronskian D b 1 0 + b 3 ^ 7 * coordinateWronskian D b 1 3 := by
    unfold coordinateWronskian; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * coordinateWronskian D b 2 3 = b 1 ^ 7 * coordinateWronskian D b 2 1 - b 0 ^ 7 * coordinateWronskian D b 2 0 := by
    unfold coordinateWronskian; linear_combination b 2 * hS - D (b 2) * heq
  have mulIdentity_5 : b 2 * coordinateWronskian D b 0 1 = b 0 * coordinateWronskian D b 2 1 - b 1 * coordinateWronskian D b 2 0 := by
    unfold coordinateWronskian; ring
  have hp : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [subIdentity_242, Valuation.map_neg]
  have hs : ∀ i j, w (coordinateWronskian D b i j) ≤ m → w (coordinateWronskian D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ max (μ ^ 7 * w (coordinateWronskian D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right hMBound _
  have e2 : n * w (coordinateWronskian D b 0 1) ≤ μ * max (w (coordinateWronskian D b 1 2)) m := by
    have h := congrArg w mulIdentity_5
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 hm2Impl)
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (coordinateWronskian D b 1 2) ≤ w (coordinateWronskian D b 0 1) := by
      have h : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ n ^ 7 * w (coordinateWronskian D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left hPowEqPowLePowLeft_45 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h hPowEqPowPos_6
    have hp0 : 0 < w (coordinateWronskian D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (coordinateWronskian D b 0 1) ≤ μ * w (coordinateWronskian D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (coordinateWronskian D b 1 2) ≤ m := by
    have h : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' hPowEqPowLePowLeft_45 h01Impl) le_rfl)
    exact le_of_mul_le_mul_left h hPowEqPowPos_6
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ m := by
    have h := congrArg w tendstoGtAtTop
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (coordinateWronskian D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hPowEqPowLePowLeft_45) h01Impl
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right hm2Impl _
    exact le_of_mul_le_mul_left h' hPowEqPowPos_6
  have h23 : w (coordinateWronskian D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (coordinateWronskian D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hPowEqPowLePowLeft_45) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans hPowEqPowLePowLeft_45) hm2Impl
    exact le_of_mul_le_mul_left h' hPowEqPowPos_6
  have hd : ∀ i, w (coordinateWronskian D b i i) ≤ m := fun i => by simp [coordinateWronskian]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact h01Impl | exact h12 | exact hAddNeZero_2 | exact h23 | exact hm2Impl | exact hMBound
    | exact hs _ _ h01Impl | exact hs _ _ h12 | exact hs _ _ hAddNeZero_2 | exact hs _ _ h23
    | exact hs _ _ hm2Impl | exact hs _ _ hMBound

theorem zeroLtIffMulLtOfLtOneLeft (t X M T p prodEqMul maxLeMaxRightMap A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (prodEqMul ^ 2) = X) (hR : ¬ (p < M * T ∧ prodEqMul < M * T))
    (h1 : prodEqMul ^ 2 ≤ max (t * X) (M * T * p)) (h2 : maxLeMaxRightMap ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * maxLeMaxRightMap ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * prodEqMul ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left hClosedBallMembership ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have hMulEqBy_226 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have hm2Impl : prodEqMul ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX hMulEqBy_226)
  have hMBound : maxLeMaxRightMap ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX hMulEqBy_226)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (prodEqMul ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt hm2Impl)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) hm2Impl.le)
  have hCoeffMemComap : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) hMBound.le) hc))
  have hpB : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) hm2Impl.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt hCoeffMemComap hpB
  exact absurd hXe (ne_of_lt h)

theorem matrixDetFinThreeEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 = scaledDifferentialMinor D δ b 2 := by
  simp only [scaledDifferentialMinor]
  congr 1
  simp only [deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem subIdentity_189 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 = - scaledDifferentialMinor D δ b 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem subIdentity_245 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 = - scaledDifferentialMinor D δ b 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem valuationNeZeroIff {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D b) (h8Impl : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : firstPairValuationRatio w b < 1)
    (hR : ¬ ToMultisetCondition D w δ b) (hx : max (firstWronskianRatio D w b * maxWronskianRatio D w b) (scaledMinorValuationRatio D w δ b 2 ^ 2) = X)
    (hn : univSup_4 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, hNeInProof, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hNeInProof i)
  obtain ⟨n, hnA⟩ : ∃ n, maxCoordinateValuation w b = n := ⟨_, rfl⟩
  obtain ⟨μ, hFinrankEqRpowInvNatCastPow⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := hFinrankEqRpowInvNatCastPow ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := hFinrankEqRpowInvNatCastPow ▸ le_max_right _ _
  have hLeTransIdentity := maxIdentity_116 w b
  rw [hnA, hFinrankEqRpowInvNatCastPow] at hLeTransIdentity
  have hb0Impl : w (b 0) ≤ n := hLeTransIdentity ▸ le_max_of_le_left h0
  have hn0Impl : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) hb0Impl
  have hem : firstPairValuationRatio w b = μ / n := by unfold firstPairValuationRatio; rw [hnA, hFinrankEqRpowInvNatCastPow]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ hn0Impl, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hLeTransIdentity; exact absurd hLeTransIdentity (ne_of_gt hμ)
    · rw [h] at hLeTransIdentity; exact hLeTransIdentity.symm
  have hValuationIdentity_22 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (addLtG w _ _ _ _ (hValuationIdentity_22 1 (lt_of_le_of_lt h1 hμ))
      (hValuationIdentity_22 2 hl) (hValuationIdentity_22 0 (lt_of_le_of_lt h0 hμ))))
  have valuationIdentity_252 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (addLtG w _ _ _ _ (hValuationIdentity_22 0 (lt_of_le_of_lt h0 hμ))
      (hValuationIdentity_22 3 hl) (hValuationIdentity_22 1 (lt_of_le_of_lt h1 hμ))))
  have hv2Impl : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have hOneIdentity_14 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, valuationIdentity_252]
  have hsmImpl : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hs2Impl : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hEquivIdentity : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, valuationIdentity_252, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hValuationIdentity_77 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, valuationIdentity_252, div_self hn0Impl.ne']
  have hValuationIdentity_125 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, valuationIdentity_252, div_self hn0Impl.ne']
  have hT : ∀ i j, w (coordinateWronskian D b i j) / n ^ 2 ≤ maxWronskianRatio D w b := fun i j => by
    unfold maxWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (coordinateWronskian D b 0 1) / n ^ 2 = firstWronskianRatio D w b := by unfold firstWronskianRatio; rw [hnA]
  have hp' : w (coordinateWronskian D b 1 0) / n ^ 2 = firstWronskianRatio D w b := by
    rw [subIdentity_242, Valuation.map_neg, hp]
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) / n ^ 3 = scaledMinorValuationRatio D w δ b 2 := by unfold scaledMinorValuationRatio; rw [hnA]
  have hMBound : w (scaledDifferentialMinor D δ b 3) / n ^ 3 = scaledMinorValuationRatio D w δ b 3 := by unfold scaledMinorValuationRatio; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => hsmImpl _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold univSup_4 at hn
  have hk : ∀ k, derivativeInProof_2 D w δ (equivPermLam k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k b)) (Finset.mem_univ k)) hn
  have hAlgebraMapNeMapNeZero : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have hIfPosIdentity : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have hNatDegreeIdentity_14 : μ ≤ n := hμ.le
  have pairIdentity : w (b 2 * equivPerm_8 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show equivPermLam 0 b = b from rfl] at h
    unfold derivativeInProof_2 at h
    rw [hnA, ite_eq_right_of_eq_false _ _ (eq_false hAlgebraMapNeMapNeZero), ite_eq_left_of_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * equivPerm_8 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show equivPermLam 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : maxCoordinateValuation w ![b 1, b 0, b 3, b 2] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_right (max_le (h1.trans hNatDegreeIdentity_14) (h0.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA,
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from hIfPosIdentity)),
      ite_eq_left_of_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from valuationIdentity_252))] at h
    rwa [map_mul, valuationIdentity_252]
  have f2 : w (b 2 * equivPerm_6 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show equivPermLam 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : maxCoordinateValuation w ![b 2, b 3, b 0, b 1] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_left (max_le (h0.trans hNatDegreeIdentity_14) (h1.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA, ite_eq_left_of_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have f3Impl : w (b 3 * equivPerm_6 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show equivPermLam 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : maxCoordinateValuation w ![b 3, b 2, b 1, b 0] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_left (max_le (h1.trans hNatDegreeIdentity_14) (h0.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA, ite_eq_left_of_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from valuationIdentity_252))]
      at h
    rwa [map_mul, valuationIdentity_252]
  have hb2 := hNeInProof 2
  have coeffInProof_53 := hNeInProof 3
  have expSymElim : b 2 * equivPerm_8 D δ b = (b 0 / b 2) ^ 7 * (scaledDifferentialMinor D δ b 2 / b 2 ^ 3) ^ 2 +
      coordinateWronskian D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (coordinateWronskian D b 0 1 / b 2 ^ 2) +
      eighthPowerDifference b / b 2 ^ 8 * (b 0 / b 2) * (coordinateWronskian D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold equivPerm_8; field_simp; ring
  have SubDegCondition : b 3 * equivPerm_8 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      coordinateWronskian D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (coordinateWronskian D b 1 0 / b 3 ^ 2) +
      eighthPowerDifference ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (coordinateWronskian D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show equivPerm_8 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + eighthPowerDifference ![b 1, b 0, b 3, b 2] * b 1 * coordinateWronskian D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have countInProof : b 2 * equivPerm_6 D δ ![b 2, b 3, b 0, b 1] = (scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (coordinateWronskian D b 3 1 / b 2 ^ 2) * (coordinateWronskian D b 0 1 / b 2 ^ 2) := by
    rw [show equivPerm_6 D δ ![b 2, b 3, b 0, b 1] = (scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have matrixFromBlocks : b 3 * equivPerm_6 D δ ![b 3, b 2, b 1, b 0] = (scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (coordinateWronskian D b 2 0 / b 3 ^ 2) * (coordinateWronskian D b 1 0 / b 3 ^ 2) := by
    rw [show equivPerm_6 D δ ![b 3, b 2, b 1, b 0] = (scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : scaledMinorValuationRatio D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * maxWronskianRatio D w b * firstWronskianRatio D w b) := by
    have g := maxBound_70 w _ _ _ _ f2 countInProof
    rw [map_pow, hv2Impl, matrixDetFinThreeEq_3, hm2Impl] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hValuationIdentity_77, one_mul, hv2Impl, hv2Impl, hp]
    exact mul_le_mul_left (mul_le_mul' (hs2Impl 0 h0) (hT 3 1)) _
  have e3Impl : scaledMinorValuationRatio D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * maxWronskianRatio D w b * firstWronskianRatio D w b) := by
    have g := maxBound_70 w _ _ _ _ f3Impl matrixFromBlocks
    rw [map_pow, hOneIdentity_14, subIdentity_189, Valuation.map_neg, hMBound] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hValuationIdentity_125, one_mul, hOneIdentity_14, hOneIdentity_14, hp']
    exact mul_le_mul_left (mul_le_mul' (hEquivIdentity 1 h1) (hT 2 0)) _
  have hAlgebraMapIdentity_28 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ maxWronskianRatio D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * maxWronskianRatio D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (coordinateWronskian D b 1 3) / n ^ 2 * firstWronskianRatio D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * scaledMinorValuationRatio D w δ b 2 ^ 2) ((μ / n) ^ 9 * maxWronskianRatio D w b ^ 2)) := by
    have g := maxBound_55 w _ _ _ _ _ pairIdentity expSymElim
    rw [map_mul, map_mul, hValuationIdentity_77, mul_one, hv2Impl, hv2Impl, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hv2Impl, hm2Impl]
      exact mul_le_mul_left (pow_le_pow_left' (hs2Impl 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, hv2Impl]
      exact hAlgebraMapIdentity_28 _ _ _ (hbe _ _ h0 h1) (hs2Impl 0 h0) (by rw [hv2Impl]; exact hT 1 3)
  have eA : w (coordinateWronskian D b 0 2) / n ^ 2 * firstWronskianRatio D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * scaledMinorValuationRatio D w δ b 3 ^ 2) ((μ / n) ^ 9 * maxWronskianRatio D w b ^ 2)) := by
    have g := maxBound_55 w _ _ _ _ _ f1 SubDegCondition
    rw [map_mul, map_mul, hValuationIdentity_125, mul_one, hOneIdentity_14, hOneIdentity_14, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hOneIdentity_14, subIdentity_245, Valuation.map_neg, hMBound]
      exact mul_le_mul_left (pow_le_pow_left' (hEquivIdentity 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, hOneIdentity_14]
      exact hAlgebraMapIdentity_28 _ _ _ (hbe _ _ h1 h0) (hEquivIdentity 1 h1) (by rw [hOneIdentity_14]; exact hT 0 2)
  have hTm : maxWronskianRatio D w b ≤ max (w (coordinateWronskian D b 0 2) / n ^ 2) (w (coordinateWronskian D b 1 3) / n ^ 2) := by
    unfold maxWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact mBound_47 D w b heq h8Impl μ n _ h0 h1 hμ h2n valuationIdentity_252 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold ToMultisetCondition at hR
  rw [ite_eq_left_of_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact zeroLtIffMulLtOfLtOneLeft _ X (μ / n) (maxWronskianRatio D w b) (firstWronskianRatio D w b) (scaledMinorValuationRatio D w δ b 2) (scaledMinorValuationRatio D w δ b 3) _ _ ht
    hM hX hx hR e2 e3Impl eA eB hTm

theorem algebraMapLtOne_36 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.finsuppStrictBound (algebraMap K F z) = 1 := oneIdentity_302 _ _ hz'
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h8Impl : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := ho
  unfold xi2 at hxi
  unfold padicIntIffValuation at residueEqZero_2
  rw [dite_eq_right hnR, dite_eq_left hex] at hxi residueEqZero_2
  rw [← algebraMapIdentity_513 D S.finsuppStrictBound a z hζ hex.choose] at hxi
  have aevalElim_16 := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hz' hs hex.choose).1
  exact valuationNeZeroIff D S.finsuppStrictBound S.δ0 _ X aevalElim_16 h8Impl h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) residueEqZero_2

theorem mulEqAdd_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (hEa : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (detFinThree_13 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * deletedCoordinateMinor D a b j = s * (E j * deletedCoordinateMinor D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * coordinateWronskian D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEa + (-a 2*b 3 + a 3*b 2) * detFinThree_13
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * hEa + (-a 1*b 3 + a 3*b 1) * detFinThree_13
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEa + (-a 1*b 2 + a 2*b 1) * detFinThree_13
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEa + (-a 2*b 3 + a 3*b 2) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEa + (a 0*b 3 - a 3*b 0) * detFinThree_13
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * hEa + (a 0*b 2 - a 2*b 0) * detFinThree_13
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * hEa + (a 1*b 3 - a 3*b 1) * detFinThree_13
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEa + (a 0*b 3 - a 3*b 0) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEa + (-a 0*b 1 + a 1*b 0) * detFinThree_13
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEa + (-a 1*b 2 + a 2*b 1) * detFinThree_13
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * hEa + (-a 0*b 2 + a 2*b 0) * detFinThree_13
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEa + (-a 0*b 1 + a 1*b 0) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩

theorem existsFinCasesInl {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ equivPermLam k a = a ∘ σ ∧
      (scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a k ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [equivPermLam])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, existsFrameFlat]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem unfoldLeAntisymmEq_54 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem powIdentity_519 (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1716 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D a)
    (hlt : maxWronskianRatio D w a < maxScaledMinorRatio D w δ a) : maxScaledMinorRatio D w δ a ^ 2 ≤ univSup_4 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le))
  have hNLeP : ∀ n : ℕ, 0 < maxCoordinateValuation w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n inlInr)
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hMvPolynomialIdentity_9 : w (a i0) = maxCoordinateValuation w a := hi0Impl.symm
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (scaledMinorValuationRatio D w δ a)
  have hToNatEqToNatOfNonneg : w (scaledDifferentialMinor D δ a j0Impl) = maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 := by
    have h : maxScaledMinorRatio D w δ a = scaledMinorValuationRatio D w δ a j0Impl := hj0
    rw [h, scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
  have hplImpl : ∀ k l, w (coordinateWronskian D a k l) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    intro k l
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have e3Impl : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have hwE : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, e3Impl]
  have hEa : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, e3Impl]; linear_combination hs.eq
  have detFinThree_13 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, e3Impl]
    have h8Impl : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h8Impl with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have hOneBound_37 : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordinateValuation w a ^ 8 := by
    have hidImpl : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [hidImpl]
    have hP := w.map_sub_le (hOneBound_37 0) (hOneBound_37 1)
    have hR := w.map_sub_le (hOneBound_37 0) (hOneBound_37 2)
    have hMapSubLeIdentity := w.map_sub_le (w.map_sub_le (w.map_add_le (hOneBound_37 0) (hOneBound_37 3)) (hOneBound_37 1)) (hOneBound_37 2)
    have hLogIdentity_13 : maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hP hR
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hMapSubLeIdentity (hOneBound_37 3)
  have hCardEqBy_4 : w Y ≤ maxCoordinateValuation w a ^ 8 := by
    have hRLeA := (arithmeticAllDegreesForm K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans hRLeA (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, ht1Impl, hidImpl⟩ := mulEqAdd_178 D a (δ ∘ a) E hEa detFinThree_13 i0 j0Impl
  have hMulEqAdd_21 : E i0 * scaledDifferentialMinor D δ a j0Impl = s * (E j0Impl * scaledDifferentialMinor D δ a i0) + t * (Y * coordinateWronskian D a k l) := by
    simp only [scaledDifferentialMinor]
    rw [e0, e1, e2, e3Impl] at hidImpl
    simp only [Function.comp_apply] at hidImpl
    rw [hY]
    linear_combination 4 * hidImpl
  have hsvImpl : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases ht1Impl with rfl | rfl <;> simp
  have hlhs : w (E i0 * scaledDifferentialMinor D δ a j0Impl) = maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
    rw [map_mul, hwE, hMvPolynomialIdentity_9, hToNatEqToNatOfNonneg]
  have hPowEqBy_645 : w (t * (Y * coordinateWronskian D a k l)) ≤ maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' hCardEqBy_4 (hplImpl k l)
  have hstrict : maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) <
      maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
    rw [powIdentity_519]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hNLeP 3)) (hNLeP 7)
  have hkeyImpl : maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 ≤ w (scaledDifferentialMinor D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E j0Impl * scaledDifferentialMinor D δ a i0)) < maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
      rw [map_mul, hsvImpl, one_mul, map_mul, hwE]
      calc w (a j0Impl) ^ 7 * w (scaledDifferentialMinor D δ a i0) ≤ maxCoordinateValuation w a ^ 7 * w (scaledDifferentialMinor D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle j0Impl) 7) zero_le
        _ < maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := mul_lt_mul_of_pos_left hcon (hNLeP 7)
    have h2' := w.map_add (s * (E j0Impl * scaledDifferentialMinor D δ a i0)) (t * (Y * coordinateWronskian D a k l))
    rw [← hMulEqAdd_21, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt hPowEqBy_645 hstrict)))
  obtain ⟨σ, algebraMapInProof_146, rangeConsConsEmpty, existsDenCast, hmi⟩ := existsFinCasesInl D δ a i0
  have hb : maxCoordinateValuation w (equivPermLam i0 a) = maxCoordinateValuation w a := by rw [existsDenCast]; exact unfoldLeAntisymmEq_54 w a σ rangeConsConsEmpty
  have hb0Impl : w (equivPermLam i0 a 0) = maxCoordinateValuation w (equivPermLam i0 a) := by
    rw [hb, existsDenCast, Function.comp_apply, algebraMapInProof_146, hMvPolynomialIdentity_9]
  have hPowEqBy_549 : maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 ≤ w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact hkeyImpl
    · rw [Valuation.map_neg]; exact hkeyImpl
  have hbx : ∀ i, w (equivPermLam i0 a i) ≤ maxCoordinateValuation w a := fun i => by rw [existsDenCast]; exact hle (σ i)
  have hPowIdentity_495 : ∀ x y, w (coordinateWronskian D (equivPermLam i0 a) x y) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun x y => by
    rw [existsDenCast]; exact hplImpl (σ x) (σ y)
  have finsuppSingle_53 : w (equivPermLam i0 a 1 * equivPermLam i0 a 2 * coordinateWronskian D (equivPermLam i0 a) 1 3 * coordinateWronskian D (equivPermLam i0 a) 2 3) <
      w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (equivPermLam i0 a 1 * equivPermLam i0 a 2 * coordinateWronskian D (equivPermLam i0 a) 1 3 * coordinateWronskian D (equivPermLam i0 a) 2 3)
        ≤ maxCoordinateValuation w a * maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (hPowIdentity_495 1 3)) (hPowIdentity_495 2 3)
      _ = (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (hNLeP 3)) zero_le two_ne_zero
      _ ≤ w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0) ^ 2 := pow_le_pow_left' hPowEqBy_549 2
  have hnuImpl : maxScaledMinorRatio D w δ a ^ 2 ≤ derivativeInProof_2 D w δ (equivPermLam i0 a) := by
    rw [derivativeInProof_2, ite_eq_left hb0Impl, hb, equivPerm_6, map_div₀, w.map_add_eq_of_lt_left finsuppSingle_53,
      map_pow (w) (equivPermLam i0 a 0),
      hb0Impl, hb, ← mul_div_assoc, le_div_iff₀ (hNLeP 7)]
    calc maxScaledMinorRatio D w δ a ^ 2 * maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxCoordinateValuation w a * w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' hPowEqBy_549 2)
  exact le_trans hnuImpl (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ i0))

theorem powIdentity_784 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dite_eq_right hR, dite_eq_right hE]
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation; rw [dite_eq_right hR, dite_eq_right hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) (maxWronskianRatio D S.finsuppStrictBound a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := powBoundInProof_1716 arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 a h2 S.subgroupEquivIdentity hs hlt
    have hN := ho.2.2
    rw [residueEqZero_2] at hN
    have hj0 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    have hClosedBallMembership : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have hlt2 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr hClosedBallMembership) h2)
    have h4 := pow_lt_pow_left₀ hlt2 zero_le two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem withZeroCoeLtCoeLt_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq h h' hl ho) (ne_of_lt hlt)
  · exact absurd (withZeroCoeLtCoeLt_5 h' h hl) (lt_asymm hlt)

theorem algebraMapEqOne_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h8Impl : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem nDistinct_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (a i))
  have hj' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.finsuppStrictBound (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have h0Impl : S.finsuppStrictBound (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.finsuppStrictBound (a i - a j) < S.finsuppStrictBound (a j) := hj' ▸ hO i j
  have h2 : logLeNatAbs (S.finsuppStrictBound (a i - a j)) < logLeNatAbs (S.finsuppStrictBound (a j)) :=
    ltTrichotomyAbsurdLt h0 h0Impl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    withZeroCoeLtCoeLt_5 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem oneIdentity_399 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : firstPairValuationRatio w b = 1 := by
  have hA : maxCoordinateValuation w b = N := by
    unfold maxCoordinateValuation
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold firstPairValuationRatio
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem nIdentity_50 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (subMemSubmodule a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (evalEqZero_3 ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [evalEqZero_3, ha, hζ]
  cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat, hf]

theorem algebraMapLtOne_46 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := nDistinct_5 S a hs.ne hO d
  rw [oneIdentity_399 (S.w d) _ N hN
    (nIdentity_50 (S.w d) a _ (algebraMapEqOne_63 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem zeroLtIffWithZeroLt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq h h' hl ho) (ne_of_lt hlt)
  · exact absurd (zeroLtIffWithZeroLt h hl) (not_lt_of_gt hlt)

theorem existsMemEqSupUnivEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = maxCoordinateValuation (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply zeroLtIffWithZeroLt (by simpa using hak)
    rw [S.size, S.size]
    apply ltTrichotomyAbsurdLt_3 (by simpa using hz) (by simpa using hak)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
    rw [← hk']; exact hO j k
  have hs : maxCoordinateValuation (S.w d) a = S.w d (a k) := by
    unfold maxCoordinateValuation
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem powBoundInProof_1792 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4) (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1)
    (hR : ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, maxWronskianRatio D (S.w d) a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold xi2 at h1
    rw [dite_eq_right (fun ⟨q, hq⟩ => hR d q hq), dite_eq_right (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (maxScaledMinorRatio D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  set g := coordinateWronskian D a q.1 q.2 / (a q.1 * a q.2) with hg
  have hvalImpl : ∀ v : Valuation F Γ, (∀ i, v (a i) = maxCoordinateValuation v a) → v g ≤ maxWronskianRatio D v a := by
    intro v hvImpl
    rw [hg, map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.finsuppStrictBound g = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [hg, map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio]
    exact congrArg (· / maxCoordinateValuation S.finsuppStrictBound a ^ 2) hq.symm
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have hWdPos : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (hvalImpl (S.w d) (existsMemEqSupUnivEq_6 S a hO d)) (hle d)
    have h2 := (valuationIffComap (hWdPos d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.hPrimrecSuccEqZero] at h2
    exact h2
  have heq : S.w d g = maxWronskianRatio D S.finsuppStrictBound a :=
    finitePlaceMaximalIdealInjEq (hWdPos d) hY (by rw [S.size, hg0]) (by rw [primrecSuccEqZero_5 S g subgroupZMod_3 d, ← hg0, S.hPrimrecSuccEqZero])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact hvalImpl (S.w d) (existsMemEqSupUnivEq_6 S a hO d)

theorem tIdentity_26 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : maxCoordinateValuation v c = t := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem powLeNonnegative_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![coordinateWronskian D a 2 3, coordinateWronskian D a 1 3, coordinateWronskian D a 1 2] q.1) / t ^ 2 ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (subMemSubmodule a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz, ht]
  unfold pairedWronskianRatio
  rw [tIdentity_26 v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem notAlgebraMap_2 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = maxWronskianRatio D S.finsuppStrictBound a) (hgn : S.w d g ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) :
    ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold ToMultisetCondition at hR'
  rw [ite_eq_right hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := (pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [hAlgebraMapIdentity_127.1, hB] at hb
  have hz2 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hY0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr hY0Impl) hY
  have hm : maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a <
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have hm2Impl := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at hm2Impl
  exact absurd (lt_of_lt_of_le hm2Impl (le_trans hz2 hb)) (lt_irrefl _)

theorem algebraMapEqOne_31 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h8Impl : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem algebraMapInProof_108 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![coordinateWronskian D a 2 3 / (a 2 * a 3), coordinateWronskian D a 1 3 / (a 1 * a 3),
      coordinateWronskian D a 1 2 / (a 1 * a 2)] f) = maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro d q
  have ht' := existsMemEqSupUnivEq_6 S a hO d
  have hgeImpl := powLeNonnegative_4 D (S.w d) a z (maxCoordinateValuation (S.w d) a) (algebraMapEqOne_31 _ z hz) ht' q
  refine notAlgebraMap_2 pderivInProof_11 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) hgeImpl
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem yIdentity_56 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.finsuppStrictBound (algebraMap K F κ) = Y) (hg : S.finsuppStrictBound (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have hAlgebraMapEqValuation : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact finitePlaceMaximalIdealInjEq hAlgebraMapEqValuation (by simpa using hc0) (S.size _ _) (by rw [S.const, S.hPrimrecSuccEqZero])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr hAlgebraMapEqValuation
  apply zeroLtIffWithZeroLt hAlgebraMapEqValuation
  rw [S.size, S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hz) (by simpa using hc0) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
    (hκ ▸ hg)

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2

theorem univIdentity_101 {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem mapMulOneMulEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    maxCoordinateValuation w c = maxCoordinateValuation w a ∧ maxWronskianRatio D w c = maxWronskianRatio D w a := by
  have hvImpl : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (e i) (e j)) := by
    intro i j
    have h : coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (e i) (e j) := by
      simp only [coordinateWronskian, hc, Derivation.leibniz, hu, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : maxCoordinateValuation w c = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    simp only [hvImpl]
    exact univIdentity_101 e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  simp only [hp]
  exact univIdentity_101 (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))

theorem algebraMapIdentity_591 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have hDistLeO : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      hDistLeO hwz (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact mapMulOneMulEq_4 D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      hDistLeO hwz (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])

theorem powStrictBound_53 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  have hNeInProof := hs.ne
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hNeInProof 0
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hXLeMax : X ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    have h : X ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hOneIdentity_12 : 0 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dite_eq_right ho.1, dite_eq_right (fun ⟨q, hq⟩ => hA q hq)]
  have hnuImpl : derivativeInProof_2 D S.finsuppStrictBound S.δ0 a ≤ univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold univSup_4
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a)) (Finset.mem_univ 0)
  have hLa : derivativeInProof_2 D S.finsuppStrictBound S.δ0 a = maxCoordinateValuation S.finsuppStrictBound a * S.finsuppStrictBound (equivPerm_6 D S.δ0 a) := by
    unfold derivativeInProof_2; rw [ite_eq_left (hSqrtEqMulNonneg_3 0)]
  have coefficientNormInProof : S.finsuppStrictBound (equivPerm_6 D S.δ0 a * a 0) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [map_mul, hSqrtEqMulNonneg_3 0, mul_comm, ← hLa]
    calc derivativeInProof_2 D S.finsuppStrictBound S.δ0 a ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := residueEqZero_2 ▸ hnuImpl
      _ ≤ S.finsuppStrictBound 2 * X := ht.2.2.1
      _ ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := mul_le_mul' le_rfl hXLeMax
      _ < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := mul_lt_of_lt_one_left hOneIdentity_12 h2
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    intro i j
    rw [map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.finsuppStrictBound (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [hNeInProof 0]
    rw [e, map_div₀, hSqrtEqMulNonneg_3 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.finsuppStrictBound (x - 1) < 1 → S.finsuppStrictBound (y - 1) < 1 → S.finsuppStrictBound (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.finsuppStrictBound y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (by rwa [map_one] : S.finsuppStrictBound (y - 1) < S.finsuppStrictBound 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.finsuppStrictBound (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [hNeInProof 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have hr2Impl : S.finsuppStrictBound (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have hT2Impl : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (hplImpl 1 3) (hplImpl 2 3)) le_rfl
      _ < maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_right (by rw [← sq]; exact hOneIdentity_12) hr2Impl
      _ = maxWronskianRatio D S.finsuppStrictBound a ^ 2 := (sq _).symm
  have e : (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
      equivPerm_6 D S.δ0 a * a 0 + coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [equivPerm_6]
    field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ coefficientNormInProof hT2Impl

theorem addIdentity_1284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    scaledDifferentialMinor D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    scaledDifferentialMinor D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    scaledDifferentialMinor D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove]

theorem existsFinCasesSimpAll {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, scaledDifferentialMinor D δ (subMemSubmodule a ζ q) k = scaledDifferentialMinor D δ a j ∨ scaledDifferentialMinor D δ (subMemSubmodule a ζ q) k = -scaledDifferentialMinor D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := addIdentity_1284 D δ (subMemSubmodule a ζ (i, s))
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩ := addIdentity_1284 D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true]
  · refine ⟨0, Or.inl ?_⟩; rw [g0Impl]
  · refine ⟨1, Or.inl ?_⟩; rw [g1]
  · refine ⟨2, Or.inl ?_⟩; rw [g2]
  · refine ⟨3, Or.inl ?_⟩; rw [continuousLinearMapInProof]
  · refine ⟨2, Or.inl ?_⟩; rw [g2]; ring
  · refine ⟨3, Or.inl ?_⟩; rw [continuousLinearMapInProof]; ring
  · refine ⟨0, Or.inl ?_⟩; rw [g0Impl]; ring
  · refine ⟨1, Or.inl ?_⟩; rw [g1]; ring
  · refine ⟨0, Or.inr ?_⟩; rw [g0Impl]; ring
  · refine ⟨2, Or.inl ?_⟩; rw [g2]
  · refine ⟨1, Or.inl ?_⟩; rw [g1]
  · refine ⟨3, Or.inr ?_⟩; rw [continuousLinearMapInProof]; ring
  · refine ⟨1, Or.inl ?_⟩; rw [g1]; ring
  · refine ⟨3, Or.inr ?_⟩; rw [continuousLinearMapInProof]; ring
  · refine ⟨0, Or.inr ?_⟩; rw [g0Impl]; ring
  · refine ⟨2, Or.inl ?_⟩; rw [g2]; ring

theorem powStrictBound_120 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem powIdentity_866 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * scaledDifferentialMinor D δ a 1 - a 1 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 2 3 ∧
    a 0 ^ 7 * scaledDifferentialMinor D δ a 2 + a 2 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 1 3 ∧
    a 0 ^ 7 * scaledDifferentialMinor D δ a 3 + a 3 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 1 2 := by
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩ := addIdentity_1284 D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [g0Impl, g1, coordinateWronskian]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [g0Impl, g2, coordinateWronskian]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [g0Impl, continuousLinearMapInProof, coordinateWronskian]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem subLtPow_2 {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N maxWronskianRatio : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : maxWronskianRatio ≠ 0) (h2 : v 2 < 1) (hM0Impl : v M0 ≤ maxWronskianRatio * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ maxWronskianRatio * N ^ 2) (hidImpl : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < maxWronskianRatio * N ^ 3 := by
  have hE : 0 < maxWronskianRatio * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hE2Impl : 0 < maxWronskianRatio * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have extInProof_21 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (maxWronskianRatio * N ^ 2) = N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη hE2Impl)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := powStrictBound_120 v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM0Impl zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < maxWronskianRatio * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← hidImpl]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ extInProof_21).mp h3
  rcases hs with rfl | rfl
  · have e3Impl : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [e3Impl]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      hM0Impl zero_le) (mul_lt_of_lt_one_left hE h2)
  · have e3Impl : M - M0 = M + -1 * M0 := by ring
    rw [e3Impl]; exact hC

theorem algebraMapLtPow_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hvImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hm' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hvImpl 0]; simpa using hs.ne 0
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.finsuppStrictBound (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    have hxi := ho.2.1
    unfold xi2 at hxi
    rw [dite_eq_right ho.1, dite_eq_right (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold scaledMinorValuationRatio at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have hOneBound_37 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun i j =>
    powStrictBound_120 S.finsuppStrictBound _ _ _ (hvImpl i).le (hvImpl j).le (hO i j) 4 (by norm_num)
  have hPowEqZeroLe : ∀ i, S.finsuppStrictBound (a i ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun i => by rw [map_pow, hvImpl]
  have hc : S.finsuppStrictBound (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hPowEqZeroLe 1) (hPowEqZeroLe 2)) (hPowEqZeroLe 0)
  have hidImpl : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have he2Impl : S.finsuppStrictBound e ^ 2 < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    have hb : S.finsuppStrictBound e ^ 2 ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 4)
        (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, hidImpl, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have hprodImpl : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      have := mul_lt_mul'' (hOneBound_37 0 1) (hOneBound_37 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have hNDistinct : 0 < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 4)
        (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hprodImpl h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.finsuppStrictBound e = 0
      · rw [he0, zero_pow two_ne_zero]; exact hNDistinct
      have h1 : S.finsuppStrictBound e ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
        have h3 : S.finsuppStrictBound e * S.finsuppStrictBound e ≤ S.finsuppStrictBound e * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have e4 : (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.finsuppStrictBound e ^ 2 ≤ (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8) := e4
        _ < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity).1 a hs.eq
  rw [← hη, ← he] at hR1
  have hAlgebraMapEqBy_20 : S.finsuppStrictBound η < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact he2Impl
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  obtain ⟨i1Impl, i2Impl, i3Impl⟩ := powIdentity_866 D S.δ0 a hs.eq hd
  rw [← hη] at i1Impl i2Impl i3Impl
  have hplImpl : ∀ r s, S.finsuppStrictBound (coordinateWronskian D a r s) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro r s
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have pairInProof_27 : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (hvImpl 0) (hvImpl 1)
        (hO 1 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 2 3) (by rw [← i1Impl]; ring)
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (hvImpl 0) (hvImpl 2)
        (hO 2 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 1 3) (by rw [← i2Impl]; ring)
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (hvImpl 0) (hvImpl 3)
        (hO 3 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 1 2) (by rw [← i3Impl]; ring)
  have hallImpl : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 ∧
      S.finsuppStrictBound (-scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    intro j
    refine ⟨pairInProof_27 j, ?_⟩
    have e1 : -scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0 =
        -(scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) - 2 * scaledDifferentialMinor D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact pairInProof_27 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := existsFinCasesSimpAll D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(hallImpl j).1, (hallImpl j).2]

theorem mulStrictBound_38 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem mulStrictBound_12 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem oneStrictBound_44 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem oneBound_335 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem mulLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (oneBound_335 w hc) le_rfl) (by rwa [one_mul])

theorem powLtOne_6 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mulLtOne_7 w ih hc

theorem subLtOne_21 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem mulLtE_4 {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem subLtOne_27 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem subLtOne_14 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply oneStrictBound_44
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply oneStrictBound_44
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply oneStrictBound_44
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem addLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have hw2Impl : w (2 : F) ≠ 0 := by simpa using memComplSingletonIff
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have hValuationIdentity_30 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have epsilonMulVecMulVec : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have hByIdentity_250 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hByIdentity_250 epsilonMulVecMulVec) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl hValuationIdentity_30
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr hw2Impl)).mpr hsum) h2

theorem mulLtOne_28 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have hU2Impl : w (ζ ^ 2 - 1) ≤ 1 := (powLtOne_6 w hU 2).le
  have hRHSImpl : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl hU2Impl).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := addLtOne_8 w δ hap h2 memComplSingletonIff
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR hRHSImpl) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (powLtOne_6 w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem addLtE {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 arithmeticInProof_15 T R : F) (he : M = c1 * m + c2 * arithmeticInProof_15 + R) (hc1 : w (c1 - 1) < 1)
    (hc2Impl : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w arithmeticInProof_15 ≤ E)
    (hbalanced : w (arithmeticInProof_15 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * arithmeticInProof_15 - arithmeticInProof_15) + (arithmeticInProof_15 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) hbalanced) hR
  · exact mulLtE_4 w hc1 hm hE
  · exact mulLtE_4 w hc2Impl hD hE

theorem addIdentity_677 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat b) k = scaledDifferentialMinor D δ b (k + 2) := by
  simp only [scaledDifferentialMinor]
  congr 1
  fin_cases k <;> simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem powIdentity_822 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 = -ζ ^ 2 * scaledDifferentialMinor D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * coordinateWronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 1) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem addIdentity_1141 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 = -ζ * scaledDifferentialMinor D δ a 3 + (4 * δ ζ) * (a 1 * coordinateWronskian D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 2) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem powIdentity_655 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = -ζ ^ 2 * scaledDifferentialMinor D δ a 2 + (4 * ζ * δ ζ) * (a 0 * coordinateWronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 1 0) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem addIdentity_658 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 = -ζ * scaledDifferentialMinor D δ a 1 + (-4 * δ ζ) * (a 3 * coordinateWronskian D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 0) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
