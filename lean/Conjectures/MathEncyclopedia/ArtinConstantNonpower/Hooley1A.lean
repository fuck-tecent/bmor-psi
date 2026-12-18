import Mathlib
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon

/-!
# Worker 1A: Kummer Splitting Field, Discriminant Bound, and Splitting Equivalence

Standalone complete proofs of Lemmas 1–3 for `Hooley1_KummerDegree.lean`:
1. `kummerField_isSplittingField`
2. `kummer_discr_bound`
3. `kummer_split_iff`
-/

namespace ArtinHooleyArtinConstantNonpower

open Module NumberField Polynomial
open scoped NumberField BigOperators

section KummerConstruction

/-! ## Shared Definitions (verbatim from `Hooley1_KummerDegree.lean`) -/

/-- Canonical primitive `k`-th root of unity in `ℂ`. -/
noncomputable def zetaC (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / k)

lemma zetaC_isPrimitiveRoot {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (zetaC k) k :=
  Complex.isPrimitiveRoot_exp k hk

/-- A chosen `k`-th root of `(a : ℂ)` in `ℂ`. -/
noncomputable def radC (a : ℤ) {k : ℕ} (hk : k ≠ 0) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hk)).choose

lemma radC_pow (a : ℤ) {k : ℕ} (hk : k ≠ 0) : (radC a hk) ^ k = (a : ℂ) :=
  (IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hk)).choose_spec

/-- The Kummer subfield `K_k = ℚ(ζ_k, a^{1/k}) ⊂ ℂ`. -/
noncomputable def kummerField (a : ℤ) {k : ℕ} (hk : k ≠ 0) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zetaC k, radC a hk} : Set ℂ)

lemma zetaC_mem_kummerField (a : ℤ) {k : ℕ} (hk : k ≠ 0) :
    zetaC k ∈ kummerField a hk :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

lemma radC_mem_kummerField (a : ℤ) {k : ℕ} (hk : k ≠ 0) :
    radC a hk ∈ kummerField a hk :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

/-- The generating polynomial `(X^k - 1) * (X^k - a)` over `ℚ`. -/
noncomputable def kummerPoly (a : ℤ) (k : ℕ) : ℚ[X] :=
  (X ^ k - 1) * (X ^ k - C (a : ℚ))

/-! ## Step 1a: `kummerField_isSplittingField` -/

private lemma kummer_root_mem {E : Type*} [Field E] [Algebra ℚ E] [CharZero E]
    (sub : Subalgebra ℚ E) {a : ℤ} (ha : a ≠ 0) {k : ℕ} [NeZero k]
    {z x y : E} (hz : IsPrimitiveRoot z k) (hx : x ^ k = (a : E))
    (hzs : z ∈ sub) (hxs : x ∈ sub)
    (hy : (y ^ k - 1) * (y ^ k - (a : E)) = 0) : y ∈ sub := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at hy
  rcases hy with hone | hroot
  · obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hone
    exact hi ▸ sub.pow_mem hzs i
  · have ha0 : (a : E) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hx0 : x ≠ 0 := fun he => ha0 (by rw [← hx, he, zero_pow (NeZero.ne k)])
    have hquot : (y / x) ^ k = 1 := by rw [div_pow, hroot, hx, div_self ha0]
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hquot
    rw [(div_eq_iff hx0).mp hi.symm]
    exact sub.mul_mem (sub.pow_mem hzs i) hxs

/-- Every root of `kummerPoly a k` in `ℂ` lies in `kummerField a hk`, so it is a splitting field
hence finite-dimensional (`NumberField`) and Galois (`IsGalois ℚ`)! -/
lemma kummerField_isSplittingField {a : ℤ} (ha : a ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    let K := kummerField a hk
    ∃ (_ : NumberField K) (_ : IsGalois ℚ K),
      Algebra.adjoin ℚ
        ({(⟨zetaC k, zetaC_mem_kummerField a hk⟩ : K),
          (⟨radC a hk, radC_mem_kummerField a hk⟩ : K)} : Set K) = ⊤ := by
  classical
  let : NeZero k := ⟨hk⟩
  have hz : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk
  have hx : (radC a hk) ^ k = (a : ℂ) := radC_pow a hk
  have hpoly : kummerPoly a k ≠ 0 := by
    have h1 : (X ^ k - (1 : ℚ[X])).Monic := by
      simpa only [map_one] using (monic_X_pow_sub_C (1 : ℚ) hk)
    have h2 : (X ^ k - C (a : ℚ)).Monic := monic_X_pow_sub_C (a : ℚ) hk
    exact (h1.mul h2).ne_zero
  set K := kummerField a hk
  have hzK : zetaC k ∈ K := zetaC_mem_kummerField a hk
  have hxK : radC a hk ∈ K := radC_mem_kummerField a hk
  have heq : IntermediateField.adjoin ℚ ((kummerPoly a k).rootSet ℂ) = K := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply kummer_root_mem K.toSubalgebra ha hz hx hzK hxK
      have hroot := (mem_rootSet.mp hy).2
      simpa [kummerPoly] using hroot
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet_of_ne hpoly]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [kummerPoly, hz.pow_eq_one, hx]
  let : IsSplittingField ℚ K (kummerPoly a k) := by
    rw [← heq]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K (kummerPoly a k)
  let : Normal ℚ K := Normal.of_isSplittingField (kummerPoly a k)
  let : IsGalois ℚ K := ⟨⟩
  let : NumberField K := ⟨⟩
  let z' : K := ⟨zetaC k, hzK⟩
  let x' : K := ⟨radC a hk, hxK⟩
  have hz' : IsPrimitiveRoot z' k :=
    ⟨Subtype.ext hz.pow_eq_one, fun i hi => hz.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  have hx' : x' ^ k = (a : K) := by
    apply Subtype.ext
    simpa [x'] using hx
  have hgen : Algebra.adjoin ℚ ({z', x'} : Set K) = ⊤ := by
    apply top_unique
    rw [← IsSplittingField.adjoin_rootSet (K := ℚ) (L := K) (kummerPoly a k)]
    apply Algebra.adjoin_le
    intro y hy
    apply kummer_root_mem _ ha hz' hx'
      (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp))
    have hroot := (mem_rootSet.mp hy).2
    simpa [kummerPoly] using hroot
  exact ⟨inferInstance, inferInstance, hgen⟩

/-! ## Step 1b: Universal Discriminant Bound via `BK.Good` + `integral_discr_le` -/

private lemma integral_discr_le_aux {K : Type} [Field K] [NumberField K]
    (vec : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → K) (hi : ∀ i, IsIntegral ℤ (vec i))
    (hn : Algebra.discr ℚ vec ≠ 0) :
    |(NumberField.discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ vec)‖ := by
  classical
  have hint : IsIntegral ℤ ((integralBasis K).toMatrix vec).det := by
    apply IsIntegral.det
    intro row col
    rw [Module.Basis.toMatrix_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mpr
      ⟨_, (integralBasis_repr_apply K ⟨vec col, hi col⟩ row).symm⟩
  obtain ⟨det, hdet⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he := Algebra.discr_of_matrix_vecMul (integralBasis K) ((integralBasis K).toMatrix vec)
  rw [Module.Basis.toMatrix_map_vecMul, ← hdet, ← NumberField.coe_discr] at he
  have hd : det ≠ 0 := by
    intro h
    exact hn (by rw [he, h]; simp)
  have hd' : (1 : ℝ) ≤ |(det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd)
  change Algebra.discr ℚ vec = (det : ℚ) ^ 2 * (NumberField.discr K : ℚ) at he
  rw [he, map_mul, map_pow, norm_mul, norm_pow, map_intCast, Complex.norm_intCast,
    map_intCast, Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hd')

private lemma discr_of_good_any_deg {K : Type} [Field K] [NumberField K]
    {gens : Set K} {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hgood : BK.Good gens d B) (hgen : Algebra.adjoin ℚ gens = ⊤) :
    |(NumberField.discr K : ℝ)| ≤
      ((Module.finrank ℚ K : ℝ) * B) ^ (2 * Module.finrank ℚ K) := by
  classical
  obtain ⟨vec, hvec, hint, hsize⟩ := hgood
  rw [hgen] at hvec
  have hspan_top : Submodule.span ℚ (Set.range vec) = ⊤ := hvec
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Set.range vec)
  rw [hspan_top] at ht_span
  have : Finite t := (Set.finite_range vec).subset ht_sub
  let : Fintype t := Fintype.ofFinite t
  let bT : Module.Basis t ℚ K := Module.Basis.mk ht_li (by simpa [Subtype.range_coe] using ht_span.ge)
  let indices := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcardI : Fintype.card indices = Module.finrank ℚ K :=
    (finrank_eq_card_basis (integralBasis K)).symm
  have hcardT : Fintype.card t = Module.finrank ℚ K :=
    (finrank_eq_card_basis bT).symm
  let perm : indices ≃ t := Fintype.equivOfCardEq (hcardI.trans hcardT.symm)
  let basisVec : indices → K := fun i => (perm i).val
  have hli : LinearIndependent ℚ basisVec := ht_li.comp perm perm.injective
  have hdisc : Algebra.discr ℚ basisVec ≠ 0 := by
    let b := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hcardI).ge
    rw [← show (b : indices → K) = basisVec from Module.Basis.coe_mk _ _]
    exact Algebra.discr_not_zero_of_basis ℚ b
  have hintB : ∀ i : indices, IsIntegral ℤ (basisVec i) := by
    intro i
    obtain ⟨j, hj⟩ := ht_sub (perm i).property
    change IsIntegral ℤ (perm i).val
    rw [← hj]
    exact hint j
  have hsizeB : ∀ (σ : K →ₐ[ℚ] ℂ) (i : indices), ‖σ (basisVec i)‖ ≤ B := by
    intro σ i
    obtain ⟨j, hj⟩ := ht_sub (perm i).property
    change ‖σ (perm i).val‖ ≤ B
    rw [← hj]
    exact hsize σ j
  refine (integral_discr_le_aux basisVec hintB hdisc).trans ?_
  let places : indices ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (hcardI.trans (AlgHom.card ℚ K ℂ).symm)
  let mat := Algebra.embeddingsMatrixReindex ℚ ℂ basisVec places
  have hm : ∀ row col, ‖mat row col‖ ≤ B := fun row col => hsizeB (places col) row
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ basisVec places,
    norm_pow, mul_comm 2, pow_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (Matrix.det_le (A := mat) (abv := NormedField.toAbsoluteValue ℂ) hm).trans ?_
  rw [hcardI, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (Module.finrank ℚ K))
    (pow_nonneg hB _)

lemma kummer_discr_bound {a : ℤ} (ha : 1 < |a|) {k : ℕ} (hk : 1 ≤ k)
    (K : Type) [Field K] [NumberField K]
    (z x : K) (hz : IsPrimitiveRoot z k) (hx : x ^ k = (a : K))
    (hgen : Algebra.adjoin ℚ ({z, x} : Set K) = ⊤)
    (hdeg_le : Module.finrank ℚ K ≤ k * k) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      (4 * Real.log k + 2 * Real.log (a.natAbs : ℝ)) * (Module.finrank ℚ K : ℝ) := by
  have hk_pos : 0 < k := by omega
  have ha_abs_ge2 : 2 ≤ a.natAbs := by
    have ha' : (1 : ℤ) < (a.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
    omega
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast (show 0 < a.natAbs by omega)
  have ha_ge1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ a.natAbs by omega)
  have hxi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow hk_pos
    rw [hx]
    exact isIntegral_intCast a
  have hxgood : BK.Good ({x} : Set K) k (a.natAbs : ℝ) := by
    refine BK.good1 (monic_X_pow_sub_C (a : ℚ) hk_pos.ne') ?_
      (natDegree_X_pow_sub_C _) hxi ?_
    · simp [hx]
    · intro σ i hi
      by_cases h1 : ‖σ x‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg _) h1).trans ha_ge1
      · refine (pow_le_pow_right₀ (le_of_not_ge h1) hi.le).trans ?_
        rw [← norm_pow, ← map_pow, hx, map_intCast, Complex.norm_intCast,
          ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hgood : BK.Good ({z, x} : Set K) (k.totient * k) (a.natAbs : ℝ) := by
    have h := BK.join (BK.goodRoot hk_pos hz) hxgood
    simpa only [Set.singleton_union, one_mul] using h
  have hdisc := discr_of_good_any_deg ha_pos.le hgood hgen
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hlog_disc : Real.log |(NumberField.discr K : ℝ)| ≤
      (2 * (Module.finrank ℚ K : ℝ)) * Real.log ((Module.finrank ℚ K : ℝ) * (a.natAbs : ℝ)) := by
    have hl := Real.log_le_log (by positivity : 0 < |(NumberField.discr K : ℝ)|) hdisc
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have harg_le : (Module.finrank ℚ K : ℝ) * (a.natAbs : ℝ) ≤ (k : ℝ) ^ 2 * (a.natAbs : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ ha_pos.le
    have : (Module.finrank ℚ K : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hdeg_le
    simpa [sq] using this
  have hlog_arg : Real.log ((Module.finrank ℚ K : ℝ) * (a.natAbs : ℝ)) ≤
      2 * Real.log (k : ℝ) + Real.log (a.natAbs : ℝ) := by
    have hl := Real.log_le_log (mul_pos hn_pos ha_pos) harg_le
    rw [Real.log_mul (pow_ne_zero 2 hkR_pos.ne') ha_pos.ne', Real.log_pow] at hl
    push_cast at hl
    exact hl
  have hmul := mul_le_mul_of_nonneg_left hlog_arg (show 0 ≤ 2 * (Module.finrank ℚ K : ℝ) by positivity)
  linarith

/-! ## Step 1c: Bidirectional Splitting Equivalence for Squarefree `k` and Arbitrary `a : ℤ` -/

private lemma integralPowInt {K : Type} [Field K] [NumberField K]
    {n : ℕ} {c : ℤ} (hn : 0 < n) {y : K} (hy : y ^ n = (c : K)) :
    ∃ t : 𝓞 K, (t : K) = y ∧ t ^ n = (c : 𝓞 K) := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hn (by rw [hy]; exact isIntegral_intCast c)
  let t : 𝓞 K := ⟨y, hi⟩
  refine ⟨t, rfl, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_intCast]
  exact hy

private lemma fixedPowInt {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (n : ℕ) (c : ℤ) {w : F} (hw : w ^ n = (c : F)) (hd : n ∣ p - 1)
    (h : (c : ZMod p) ^ ((p - 1) / n) = 1) : w ^ (p - 1) = 1 := by
  have h' := congrArg (ZMod.castHom (dvd_refl p) F) h
  rw [map_pow, map_intCast, map_one, ← hw, ← pow_mul, Nat.mul_div_cancel' hd] at h'
  exact h'

private lemma eqRestrictInt {A F : Type} [CommRing A] [IsDomain A] [Field F]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (f : A →+* F) (σ τ : A ≃ₐ[ℤ] A)
    (hk : (RingHom.ker f).comap σ = (RingHom.ker f).comap τ)
    (y : A) (n : ℕ) (c : ℤ) (hy : y ^ n = (c : A)) (hn : 0 < n) (hd : n ∣ p - 1)
    (h : (c : ZMod p) ^ ((p - 1) / n) = 1) : σ y = τ y := by
  have hp1 := hp.out.one_lt
  have hne : (n : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact fun hnp => by
      have := Nat.le_of_dvd hn hnp
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hpow : f (σ y) ^ (p - 1) = 1 := fixedPowInt n c
    (by rw [← map_pow, ← map_pow, hy, map_intCast, map_intCast]) hd h
  have hnz : f (σ y) ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  refine BK.uniqueRoot f hne hnz
    (by rw [← map_pow, ← map_pow, hy, map_intCast, map_intCast]) ?_
  have hm : f (σ y) ∈ (⊥ : Subfield F) := by
    rw [Subfield.mem_bot_iff_pow_eq_self F p]
    calc
      f (σ y) ^ p = f (σ y) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = f (σ y) := by rw [pow_succ, hpow, one_mul]
  obtain ⟨m, hm'⟩ := (mem_bot_iff_intCast p F).mp hm
  have hmem : y - (m : A) ∈ (RingHom.ker f).comap σ := by
    rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_intCast, map_sub, map_intCast, hm', sub_self]
  rw [hk, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_intCast, map_sub, map_intCast,
    hm', sub_eq_zero] at hmem
  exact hmem.symm

private lemma galEqInt {K : Type} [Field K] [NumberField K]
    {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (f : 𝓞 K →+* F) (σ τ : Gal(K/ℚ))
    (hk : (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) σ) =
      (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) τ))
    (y : K) (n : ℕ) (c : ℤ) (hy : y ^ n = (c : K)) (hn : 0 < n) (hd : n ∣ p - 1)
    (h : (c : ZMod p) ^ ((p - 1) / n) = 1) : σ y = τ y := by
  obtain ⟨t, ht, he⟩ := integralPowInt hn hy
  have h' := eqRestrictInt f _ _ hk t n c he hn hd h
  have g := congrArg (algebraMap (𝓞 K) K) h'
  rw [algebraMap_galRestrict_apply, algebraMap_galRestrict_apply] at g
  exact ht ▸ g

private lemma splitMapInt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {F : Type} [Field F] {p k : ℕ} {a : ℤ} (hp : p.Prime) (hk : 0 < k) [CharP F p]
    (f : 𝓞 K →+* F) {z x : K} (hz : IsPrimitiveRoot z k) (hx : x ^ k = (a : K))
    (hgen : Algebra.adjoin ℚ ({z, x} : Set K) = ⊤)
    (hd : k ∣ p - 1) (hpow : (a : ZMod p) ^ ((p - 1) / k) = 1) : BK.SplitP K p := by
  have : Fact p.Prime := ⟨hp⟩
  let J := fun σ : Gal(K/ℚ) => (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) σ)
  apply BK.splitOfInj hp J
  · intro σ τ heq
    have hgal := galEqInt (p := p) f σ τ heq
    have g1 : σ z = τ z := hgal z k 1 (by simp [hz.pow_eq_one]) hk hd (by simp)
    have g2 : σ x = τ x := hgal x k a hx hk hd hpow
    have he : σ.toAlgHom = τ.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact g1
      · exact g2
    exact AlgEquiv.ext fun y => DFunLike.congr_fun he y
  · intro σ
    have := RingHom.ker_isPrime f
    refine ⟨Ideal.comap_isPrime _ _, ?_⟩
    dsimp only [J]
    rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast, CharP.cast_eq_zero F p]

lemma kummer_split_iff {a : ℤ} (ha : 1 < |a|) {k : ℕ} (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (z x : K) (hz : IsPrimitiveRoot z k) (hx : x ^ k = (a : K))
    (hgen : Algebra.adjoin ℚ ({z, x} : Set K) = ⊤) :
    ∀ p : ℕ, p.Prime → max 7 (max k a.natAbs) < p →
      (BK.SplitP K p ↔ allOffenders a k p) := by
  intro p hp hbig
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := by omega
  have ha_nat_pos : 0 < a.natAbs := by
    have ha' : (1 : ℤ) < (a.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
    omega
  have ha_lt_p : a.natAbs < p := by omega
  have hndvd : ¬ (p : ℤ) ∣ a := by
    intro hd
    have hd_nat : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact Nat.not_dvd_of_pos_of_lt ha_nat_pos ha_lt_p hd_nat
  have ha_zmod_ne : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hndvd
  have hord_dvd : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_zmod_ne)
  rw [allOffenders_iff_dvd hk_sqf]
  constructor
  · intro hs
    refine ⟨hndvd, ?_⟩
    obtain ⟨ht, ⟨f⟩⟩ := BK.ofSplit hp hp7 hs
    have hd : k ∣ p - 1 := (BK.torsionDvd (by omega) hz).trans ht
    obtain ⟨t, _, htpow⟩ := integralPowInt (by omega : 0 < k) hx
    have hred : (f t) ^ k = (a : ZMod p) := by
      rw [← map_pow, htpow, map_intCast]
    have hft_ne : f t ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by omega)] at hred
      exact ha_zmod_ne hred.symm
    have hpow : (a : ZMod p) ^ ((p - 1) / k) = 1 := by
      rw [← hred, ← pow_mul, Nat.mul_div_cancel' hd]
      exact ZMod.pow_card_sub_one_eq_one hft_ne
    have hord_dvd_div : orderOf (a : ZMod p) ∣ (p - 1) / k :=
      orderOf_dvd_of_pow_eq_one hpow
    have hmul_dvd : orderOf (a : ZMod p) * k ∣ p - 1 := by
      rw [mul_comm]
      exact Nat.mul_dvd_of_dvd_div hd hord_dvd_div
    exact Nat.dvd_div_of_mul_dvd hmul_dvd
  · rintro ⟨_, hk_dvd_idx⟩
    have hmul_dvd : orderOf (a : ZMod p) * k ∣ p - 1 :=
      Nat.mul_dvd_of_dvd_div hord_dvd hk_dvd_idx
    have hd : k ∣ p - 1 := dvd_of_mul_left_dvd hmul_dvd
    have hord_dvd_div : orderOf (a : ZMod p) ∣ (p - 1) / k := by
      rw [mul_comm] at hmul_dvd
      exact Nat.dvd_div_of_mul_dvd hmul_dvd
    have hpow : (a : ZMod p) ^ ((p - 1) / k) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    obtain ⟨P, hP, hmem⟩ := BK.existsP K hp
    have hne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
      exact hp.ne_zero hmem
    have := hP.isMaximal hne
    let := Ideal.Quotient.field P
    have : CharP ((𝓞 K) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      exact hmem)
    exact splitMapInt hp (by omega) (Ideal.Quotient.mk P) hz hx hgen hd hpow

end KummerConstruction

end ArtinHooleyArtinConstantNonpower
