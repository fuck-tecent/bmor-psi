import Mathlib
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1A

/-!
# Worker 1C: Odd Kummer Degree and Full Kummer Degree Assembly

Standalone complete proofs of:
1. `odd_kummer_finrank`: exact degree `[ℚ(ζ_k, a^{1/k}) : ℚ] = φ(k) * (k / gcd k m)` for odd
   squarefree `k ≥ 1`.
2. `kummer_finrank_of_sqrt_iff`: exact degree `[ℚ(ζ_k, a^{1/k}) : ℚ] = kummerDeg m u k` for all
   squarefree `k ≥ 1`, parameterized cleanly by the quadratic cyclotomic membership criterion.
-/

namespace ArtinHooleyArtinConstantNonpower

open Module NumberField Polynomial
open scoped NumberField BigOperators

section OddAndFinrank

/-! ## Private Helpers: Cyclotomic Subfield and Complex Conjugation -/

private noncomputable abbrev cycField (k : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ)

private lemma zetaC_mem_cycField (k : ℕ) : zetaC k ∈ cycField k :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

private lemma zetaC_isIntegral {k : ℕ} (hk0 : k ≠ 0) : IsIntegral ℚ (zetaC k) := by
  refine ⟨X ^ k - 1, ?_, ?_⟩
  · simpa only [map_one] using monic_X_pow_sub_C (1 : ℚ) hk0
  · simp [(zetaC_isPrimitiveRoot hk0).pow_eq_one]

private lemma cycField_finrank {k : ℕ} (hk_pos : 1 ≤ k) :
    Module.finrank ℚ (cycField k) = k.totient := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
  let : NeZero (k : ℚ) := ⟨by exact_mod_cast hk0⟩
  have hz : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk0
  rw [IntermediateField.adjoin.finrank (zetaC_isIntegral hk0)]
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hk_pos)]
  exact natDegree_cyclotomic k ℚ

private lemma cycField_galois_and_gen {k : ℕ} (hk0 : k ≠ 0) :
    let F := cycField k
    ∃ (_ : FiniteDimensional ℚ F) (_ : IsGalois ℚ F),
      Algebra.adjoin ℚ ({(⟨zetaC k, zetaC_mem_cycField k⟩ : F)} : Set F) = ⊤ := by
  classical
  let : NeZero k := ⟨hk0⟩
  have hz : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk0
  set F := cycField k
  have hpoly : ((X : ℚ[X]) ^ k - 1) ≠ 0 := by
    have h1 : ((X : ℚ[X]) ^ k - 1).Monic := by
      simpa only [map_one] using monic_X_pow_sub_C (1 : ℚ) hk0
    exact h1.ne_zero
  have heq : IntermediateField.adjoin ℚ (((X : ℚ[X]) ^ k - 1).rootSet ℂ) = F := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      have hroot : y ^ k = 1 := by
        have hr := (mem_rootSet.mp hy).2
        simpa [sub_eq_zero] using hr
      obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hroot
      exact hi ▸ F.pow_mem (zetaC_mem_cycField k) i
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet_of_ne hpoly]
      rcases Set.mem_singleton_iff.mp hy with rfl
      simp [hz.pow_eq_one]
  let : IsSplittingField ℚ F ((X : ℚ[X]) ^ k - 1) := by
    rw [← heq]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ F := IsSplittingField.finiteDimensional F ((X : ℚ[X]) ^ k - 1)
  let : Normal ℚ F := Normal.of_isSplittingField ((X : ℚ[X]) ^ k - 1)
  let : IsGalois ℚ F := ⟨⟩
  let z' : F := ⟨zetaC k, zetaC_mem_cycField k⟩
  have hz' : IsPrimitiveRoot z' k :=
    ⟨Subtype.ext hz.pow_eq_one, fun i hi => hz.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  have hgen : Algebra.adjoin ℚ ({z'} : Set F) = ⊤ := by
    apply top_unique
    rw [← IsSplittingField.adjoin_rootSet (K := ℚ) (L := F) ((X : ℚ[X]) ^ k - 1)]
    apply Algebra.adjoin_le
    intro y hy
    have hroot : y ^ k = 1 := by
      have hr := (mem_rootSet.mp hy).2
      simpa [sub_eq_zero] using hr
    obtain ⟨i, _, hi⟩ := hz'.eq_pow_of_pow_eq_one hroot
    exact hi ▸ Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton z')) i
  exact ⟨inferInstance, inferInstance, hgen⟩

private lemma conj_zetaC (k : ℕ) : starRingEnd ℂ (zetaC k) = (zetaC k)⁻¹ := by
  unfold zetaC
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma conj_eq_inv_of_pow_eq_one {u : ℂ} {q : ℕ} (hq : q ≠ 0) (hu : u ^ q = 1) :
    starRingEnd ℂ u = u⁻¹ := by
  have hnorm_pow : ‖u‖ ^ q = 1 := by rw [← norm_pow, hu, norm_one]
  have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
  have hnorm : ‖u‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hnorm_pow (ne_of_lt (pow_lt_one₀ hnorm_nonneg hlt hq))
    · exact absurd hnorm_pow (ne_of_gt (one_lt_pow₀ hgt hq))
  have hmul : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma conj_mem_cycField {k : ℕ} (hk0 : k ≠ 0) {y : ℂ} (hy : y ∈ cycField k) :
    starRingEnd ℂ y ∈ cycField k := by
  obtain ⟨_, _, hgen⟩ := cycField_galois_and_gen hk0
  set F := cycField k
  let z' : F := ⟨zetaC k, zetaC_mem_cycField k⟩
  have hmem : (⟨y, hy⟩ : F) ∈ Algebra.adjoin ℚ ({z'} : Set F) := by
    rw [hgen]; trivial
  have hprop : ∀ x : F, x ∈ Algebra.adjoin ℚ ({z'} : Set F) → starRingEnd ℂ x.1 ∈ F := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro w hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      change starRingEnd ℂ (zetaC k) ∈ F
      rw [conj_zetaC]
      exact F.inv_mem (zetaC_mem_cycField k)
    · intro r
      change starRingEnd ℂ (algebraMap ℚ ℂ r) ∈ F
      have hrat : starRingEnd ℂ (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
        simp
      rw [hrat]
      exact F.algebraMap_mem r
    · intro x₁ x₂ _ _ h₁ h₂
      change starRingEnd ℂ (x₁.1 + x₂.1) ∈ F
      rw [map_add]
      exact F.add_mem h₁ h₂
    · intro x₁ x₂ _ _ h₁ h₂
      change starRingEnd ℂ (x₁.1 * x₂.1) ∈ F
      rw [map_mul]
      exact F.mul_mem h₁ h₂
  exact hprop ⟨y, hy⟩ hmem

private noncomputable def cycConj {k : ℕ} (hk0 : k ≠ 0) : cycField k ≃ₐ[ℚ] cycField k :=
  AlgEquiv.ofAlgHom
    { toFun := fun y => ⟨starRingEnd ℂ y.1, conj_mem_cycField hk0 y.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (by simp) }
    { toFun := fun y => ⟨starRingEnd ℂ y.1, conj_mem_cycField hk0 y.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (by simp) }
    (by ext y; exact Complex.conj_conj y.1)
    (by ext y; exact Complex.conj_conj y.1)

private lemma cycConj_comm {k : ℕ} (hk0 : k ≠ 0) (σ : cycField k ≃ₐ[ℚ] cycField k)
    (y : cycField k) : σ (cycConj hk0 y) = cycConj hk0 (σ y) := by
  obtain ⟨_, _, hgen⟩ := cycField_galois_and_gen hk0
  let F := cycField k
  let z' : F := ⟨zetaC k, zetaC_mem_cycField k⟩
  let : NeZero k := ⟨hk0⟩
  have hz' : IsPrimitiveRoot z' k :=
    ⟨Subtype.ext (zetaC_isPrimitiveRoot hk0).pow_eq_one,
     fun i hi => (zetaC_isPrimitiveRoot hk0).dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  have hτz : cycConj hk0 z' = z'⁻¹ := Subtype.ext (conj_zetaC k)
  have hσz_pow : (σ z') ^ k = 1 := by rw [← map_pow, hz'.pow_eq_one, map_one]
  obtain ⟨j, _, hj⟩ := hz'.eq_pow_of_pow_eq_one hσz_pow
  have hcomm_z : σ (cycConj hk0 z') = cycConj hk0 (σ z') := by
    rw [hτz, map_inv₀, ← hj, map_pow, hτz, inv_pow]
  have hhom : (σ.toAlgHom.comp (cycConj hk0).toAlgHom) =
      ((cycConj hk0).toAlgHom.comp σ.toAlgHom) := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact hcomm_z
  exact AlgHom.congr_fun hhom y

/-! ## Private Helper: No Odd Prime Power Roots of `b` in `ℚ(ζ_k)` -/

private lemma not_pow_in_cycField {k q : ℕ} {b : ℤ}
    (hk_pos : 1 ≤ k) (hq : q.Prime) (hq_odd : Odd q) (hqk : q ∣ k)
    (hb0 : b ≠ 0) (hb : ∀ v : ℤ, b ≠ v ^ q) :
    ∀ r : cycField k, r ^ q ≠ (b : cycField k) := by
  intro r hr
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
  obtain ⟨hFD, hGal, _⟩ := cycField_galois_and_gen hk0
  let F := cycField k
  let r₀ : ℝ :=
    if 0 ≤ b then (b : ℝ) ^ ((q : ℝ)⁻¹)
    else -(((-b : ℤ) : ℝ) ^ ((q : ℝ)⁻¹))
  have hr₀_pow_real : r₀ ^ q = (b : ℝ) := by
    dsimp only [r₀]
    split_ifs with hnonneg
    · exact Real.rpow_inv_natCast_pow (by exact_mod_cast hnonneg) hq.ne_zero
    · have hneg_nonneg : (0 : ℝ) ≤ ((-b : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ -b := by omega
        exact_mod_cast this
      rw [hq_odd.neg_pow, Real.rpow_inv_natCast_pow hneg_nonneg hq.ne_zero]
      push_cast
      ring
  have hr₀_pow : (r₀ : ℂ) ^ q = (b : ℂ) := by exact_mod_cast hr₀_pow_real
  have hbC0 : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := fun h => hbC0 (by rw [← hr₀_pow, h, zero_pow hq.ne_zero])
  have hr_val_pow : r.1 ^ q = (b : ℂ) := by
    have h := congrArg Subtype.val hr
    simpa using h
  let zq : ℂ := (zetaC k) ^ (k / q)
  have hzq : IsPrimitiveRoot zq q := by
    have hz := zetaC_isPrimitiveRoot hk0
    have hmul : k / q * q = k := Nat.div_mul_cancel hqk
    refine ⟨?_, fun d hd => ?_⟩
    · dsimp only [zq]; rw [← pow_mul, hmul, hz.pow_eq_one]
    · dsimp only [zq] at hd
      rw [← pow_mul] at hd
      have hdvd : k ∣ k / q * d := hz.dvd_of_pow_eq_one _ hd
      have hkq_pos : 0 < k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq.pos
      have hdvd' : k / q * q ∣ k / q * d := by rwa [hmul]
      exact (Nat.mul_dvd_mul_iff_left hkq_pos).mp hdvd'
  let : NeZero q := ⟨hq.ne_zero⟩
  have hquot_pow : (r.1 / (r₀ : ℂ)) ^ q = 1 := by
    rw [div_pow, hr_val_pow, hr₀_pow, div_self hbC0]
  obtain ⟨i, _, hi⟩ := hzq.eq_pow_of_pow_eq_one hquot_pow
  have hr₀_mem : (r₀ : ℂ) ∈ F := by
    have hzq_mem : zq ∈ F := F.pow_mem (zetaC_mem_cycField k) (k / q)
    have hr_ne : r.1 ≠ 0 := fun h => hbC0 (by rw [← hr_val_pow, h, zero_pow hq.ne_zero])
    have heq : (r₀ : ℂ) = r.1 / zq ^ i := by
      rw [hi, div_div_eq_mul_div, mul_div_cancel_left₀ _ hr_ne]
    rw [heq]
    exact F.div_mem r.2 (F.pow_mem hzq_mem i)
  let x₀ : F := ⟨(r₀ : ℂ), hr₀_mem⟩
  have hx₀_ne : x₀ ≠ 0 := fun h => hr₀_ne (congrArg Subtype.val h)
  have hx₀_pow : x₀ ^ q = (b : F) := Subtype.ext (by simpa [x₀] using hr₀_pow)
  have hx₀_conj : cycConj hk0 x₀ = x₀ := Subtype.ext (by simp [cycConj, x₀, Complex.conj_ofReal])
  have hfixed : ∀ σ : F ≃ₐ[ℚ] F, σ x₀ = x₀ := by
    intro σ
    let u : F := σ x₀ / x₀
    have hu_pow : u ^ q = 1 := by
      dsimp only [u]
      rw [div_pow, ← map_pow, hx₀_pow, map_intCast, div_self (Int.cast_ne_zero.mpr hb0)]
    have hu_conj_inv : cycConj hk0 u = u⁻¹ := by
      apply Subtype.ext
      exact conj_eq_inv_of_pow_eq_one hq.ne_zero (by simpa using congrArg Subtype.val hu_pow)
    have hu_conj_self : cycConj hk0 u = u := by
      dsimp only [u]
      rw [map_div₀, ← cycConj_comm hk0 σ x₀, hx₀_conj]
    have hu_sq : u ^ 2 = 1 := by
      have hinv : u⁻¹ = u := hu_conj_inv.symm.trans hu_conj_self
      have hu_ne : u ≠ 0 := fun h => by
        rw [h, zero_pow hq.ne_zero] at hu_pow
        exact zero_ne_one hu_pow
      calc u ^ 2 = u * u := sq u
        _ = u * u⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel₀ hu_ne
    obtain ⟨t, ht⟩ := hq_odd
    have hu_one : u = 1 := by
      calc u = 1 ^ t * u := by simp
        _ = (u ^ 2) ^ t * u := by rw [hu_sq]
        _ = u ^ (2 * t + 1) := by rw [← pow_mul, pow_succ]
        _ = u ^ q := by rw [← ht]
        _ = 1 := hu_pow
    exact (div_eq_one_iff_eq hx₀_ne).mp hu_one
  have hx₀_bot : x₀ ∈ (⊥ : IntermediateField ℚ F) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ F)]
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hfixed σ
  obtain ⟨v, hv⟩ := IntermediateField.mem_bot.mp hx₀_bot
  have hvq : v ^ q = (b : ℚ) := by
    apply (algebraMap ℚ F).injective
    rw [map_pow, hv, hx₀_pow, map_intCast]
  have hv_int : IsIntegral ℤ v := by
    refine ⟨X ^ q - C b, monic_X_pow_sub_C b hq.ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hvq]
    simp
  obtain ⟨v', hv'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hv_int
  have hbv : b = v' ^ q := by
    apply Int.cast_injective (α := ℚ)
    have hv'q : (v' : ℚ) = v := hv'
    rw [Int.cast_pow, hv'q, hvq]
  exact hb v' hbv

/-! ## Private Helpers: Tower Finrank and Squarefree Factorization -/

private lemma intermediateField_zpow_mem {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K)
    (n : ℤ) : x ^ n ∈ K := by
  cases n with
  | ofNat m => simpa using pow_mem hx m
  | negSucc m =>
    rw [zpow_negSucc]
    exact K.inv_mem (pow_mem hx (m + 1))

private lemma finrank_extendScalars_eq {F K : IntermediateField ℚ ℂ} (hFK : F ≤ K) :
    Module.finrank ℚ (IntermediateField.extendScalars hFK) = Module.finrank ℚ K := by
  let e : IntermediateField.extendScalars hFK ≃ₗ[ℚ] K :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

private lemma finrank_mul_extendScalars {F K : IntermediateField ℚ ℂ} (hFK : F ≤ K) :
    Module.finrank ℚ F * Module.finrank F (IntermediateField.extendScalars hFK) =
      Module.finrank ℚ K := by
  rw [Module.finrank_mul_finrank ℚ F (IntermediateField.extendScalars hFK),
    finrank_extendScalars_eq hFK]

private lemma finrank_dvd_of_le {F : Type*} [Field F] [Algebra F ℂ]
    {L K : IntermediateField F ℂ} (hLK : L ≤ K) :
    Module.finrank F L ∣ Module.finrank F K := by
  let e : IntermediateField.extendScalars hLK ≃ₗ[F] K :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Module.finrank L (IntermediateField.extendScalars hLK), ?_⟩
  rw [← e.finrank_eq, Module.finrank_mul_finrank F L (IntermediateField.extendScalars hLK)]

private lemma dvd_of_primeFactors_dvd_of_squarefree {n d : ℕ}
    (hsqf : Squarefree n) (h : ∀ q ∈ n.primeFactors, q ∣ d) : n ∣ d := by
  rw [← Nat.prod_primeFactors_of_squarefree hsqf]
  exact Finset.prod_primes_dvd d (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) h

/-! ## Step 1d(A): `odd_kummer_finrank` -/

/-- Claim A (Odd Kummer Degree): for odd squarefree `k_odd` and `b : ℤ` with no odd prime power
roots, `[ℚ(ζ_{k_odd}, b^{1/k1}) : ℚ(ζ_{k_odd})] = k1` where `k1 = k_odd / gcd k_odd m`. -/
lemma odd_kummer_finrank {a b : ℤ} {m k : ℕ}
    (ha : 1 < |a|) (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k) (hk_odd : Odd k)
    [NumberField (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos))] :
    Module.finrank ℚ (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos)) =
      Nat.totient k * (k / Nat.gcd k m) := by
  have _ := hmodd
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by
    intro h
    apply ha0
    rw [hab, h, zero_pow (by omega)]
  set g := Nat.gcd k m
  set k1 := k / g
  set m1 := m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
  have hgk : g * k1 = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
  have hgm : g * m1 = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hk1_pos : 0 < k1 := Nat.div_pos (Nat.gcd_le_left m (by omega)) hg_pos
  have hk1_ne : k1 ≠ 0 := hk1_pos.ne'
  have hk1_dvd : k1 ∣ k := ⟨g, by rw [mul_comm, hgk]⟩
  have hk1_sqf : Squarefree k1 := hk_sqf.squarefree_of_dvd hk1_dvd
  have hcop : Nat.Coprime k1 m1 := Nat.coprime_div_gcd_div_gcd hg_pos
  set F := cycField k
  set K := kummerField a hk0
  have hFK : F ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact zetaC_mem_kummerField a hk0)
  obtain ⟨w, hw_pow⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) hk1_pos
  have hbC0 : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hw_ne : w ≠ 0 := fun h => hbC0 (by rw [← hw_pow, h, zero_pow hk1_ne])
  have haC_eq : (a : ℂ) = (b : ℂ) ^ m := by exact_mod_cast hab
  let x : ℂ := radC a hk0
  have hx_pow : x ^ k = (a : ℂ) := radC_pow a hk0
  have hwm1_pow : (w ^ m1) ^ k = (a : ℂ) := by
    calc (w ^ m1) ^ k = w ^ (m1 * k) := (pow_mul w m1 k).symm
      _ = w ^ (k1 * m) := by
        congr 1
        calc m1 * k = m1 * (g * k1) := by rw [hgk]
          _ = k1 * (g * m1) := by ring
          _ = k1 * m := by rw [hgm]
      _ = (w ^ k1) ^ m := pow_mul w k1 m
      _ = (b : ℂ) ^ m := by rw [hw_pow]
      _ = (a : ℂ) := haC_eq.symm
  have haC0 : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha0
  let : NeZero k := ⟨hk0⟩
  have hz : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk0
  have hquot_pow : (x / w ^ m1) ^ k = 1 := by
    rw [div_pow, hx_pow, hwm1_pow, div_self haC0]
  obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hquot_pow
  have hx_eq : x = (zetaC k) ^ i * w ^ m1 := (div_eq_iff (pow_ne_zero m1 hw_ne)).mp hi.symm
  have hwm1_mem_K : w ^ m1 ∈ K := by
    have hzi_ne : (zetaC k) ^ i ≠ 0 := pow_ne_zero i (hz.ne_zero hk0)
    have hEq : w ^ m1 = x / (zetaC k) ^ i := by
      rw [hx_eq, mul_div_cancel_left₀ _ hzi_ne]
    rw [hEq]
    exact K.div_mem (radC_mem_kummerField a hk0) (K.pow_mem (zetaC_mem_kummerField a hk0) i)
  have hw_mem_K : w ∈ K := by
    have hbez : (1 : ℤ) = (k1 : ℤ) * Nat.gcdA k1 m1 + (m1 : ℤ) * Nat.gcdB k1 m1 := by
      have h := Nat.gcd_eq_gcd_ab k1 m1
      rw [hcop.gcd_eq_one] at h
      simpa using h
    have hwk1_mem : w ^ k1 ∈ K := by
      rw [hw_pow]
      exact K.intCast_mem b
    have hw_expr : w = (w ^ k1) ^ (Nat.gcdA k1 m1) * (w ^ m1) ^ (Nat.gcdB k1 m1) := by
      rw [← zpow_natCast w k1, ← zpow_natCast w m1, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hw_ne,
        ← hbez, zpow_one]
    rw [hw_expr]
    exact K.mul_mem (intermediateField_zpow_mem hwk1_mem _) (intermediateField_zpow_mem hwm1_mem_K _)
  set K_F : IntermediateField F ℂ := IntermediateField.extendScalars hFK
  have hKF_eq : K_F = IntermediateField.adjoin F ({w} : Set ℂ) := by
    apply le_antisymm
    · intro y hy
      have hyK : y ∈ K := hy
      have hKle : K ≤ (IntermediateField.adjoin F ({w} : Set ℂ)).restrictScalars ℚ := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · change zetaC k ∈ IntermediateField.adjoin F ({w} : Set ℂ)
          exact (IntermediateField.adjoin F ({w} : Set ℂ)).algebraMap_mem
            ⟨zetaC k, zetaC_mem_cycField k⟩
        · change x ∈ IntermediateField.adjoin F ({w} : Set ℂ)
          rw [hx_eq]
          have hz_mem : zetaC k ∈ IntermediateField.adjoin F ({w} : Set ℂ) :=
            (IntermediateField.adjoin F ({w} : Set ℂ)).algebraMap_mem
              ⟨zetaC k, zetaC_mem_cycField k⟩
          have hw_mem : w ∈ IntermediateField.adjoin F ({w} : Set ℂ) :=
            IntermediateField.subset_adjoin F {w} (Set.mem_singleton w)
          exact (IntermediateField.adjoin F ({w} : Set ℂ)).mul_mem
            ((IntermediateField.adjoin F ({w} : Set ℂ)).pow_mem hz_mem i)
            ((IntermediateField.adjoin F ({w} : Set ℂ)).pow_mem hw_mem m1)
      exact hKle hyK
    · apply IntermediateField.adjoin_le_iff.mpr
      intro u hu
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact hw_mem_K
  have hw_int : IsIntegral F w := by
    refine ⟨X ^ k1 - C (b : F), monic_X_pow_sub_C (b : F) hk1_ne, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hw_pow]
    simp
  have hdeg_le : Module.finrank F K_F ≤ k1 := by
    rw [hKF_eq, IntermediateField.adjoin.finrank hw_int]
    have hdvd : minpoly F w ∣ X ^ k1 - C (b : F) := by
      apply minpoly.dvd F w
      rw [map_sub, map_pow, aeval_X, aeval_C, hw_pow]
      simp
    have hne : (X ^ k1 - C (b : F) : F[X]) ≠ 0 := (monic_X_pow_sub_C (b : F) hk1_ne).ne_zero
    exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans (by rw [natDegree_X_pow_sub_C])
  have hdeg_dvd : k1 ∣ Module.finrank F K_F := by
    apply dvd_of_primeFactors_dvd_of_squarefree hk1_sqf
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqk1 : q ∣ k1 := Nat.dvd_of_mem_primeFactors hq_mem
    have hqk : q ∣ k := hqk1.trans hk1_dvd
    have hq_odd : Odd q := hk_odd.of_dvd_nat hqk
    let wq : ℂ := w ^ (k1 / q)
    have hwq_pow : wq ^ q = (b : ℂ) := by
      dsimp only [wq]
      rw [← pow_mul, Nat.div_mul_cancel hqk1, hw_pow]
    have hwq_int : IsIntegral F wq := by
      refine ⟨X ^ q - C (b : F), monic_X_pow_sub_C (b : F) hq.ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hwq_pow]
      simp
    have hirr : Irreducible (X ^ q - C (b : F) : F[X]) :=
      irreducible_X_pow_sub_C_of_prime hq (not_pow_in_cycField hk_pos hq hq_odd hqk hb0 (hb q hq hq_odd))
    have hmin : minpoly F wq = X ^ q - C (b : F) :=
      (minpoly.eq_of_irreducible_of_monic hirr
        (by rw [map_sub, map_pow, aeval_X, aeval_C, hwq_pow]; simp)
        (monic_X_pow_sub_C (b : F) hq.ne_zero)).symm
    let Lq : IntermediateField F ℂ := IntermediateField.adjoin F ({wq} : Set ℂ)
    have hLq_le : Lq ≤ K_F := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro u hu
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact K_F.pow_mem hw_mem_K (k1 / q)
    have hLq_deg : Module.finrank F Lq = q := by
      rw [IntermediateField.adjoin.finrank hwq_int, hmin, natDegree_X_pow_sub_C]
    rw [← hLq_deg]
    exact finrank_dvd_of_le hLq_le
  have hdeg_pos : 0 < Module.finrank F K_F := by
    have hK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hmul := finrank_mul_extendScalars hFK
    by_contra h0
    have hzero : Module.finrank F K_F = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, mul_zero] at hmul
    omega
  have hdeg_eq : Module.finrank F K_F = k1 :=
    le_antisymm hdeg_le (Nat.le_of_dvd hdeg_pos hdeg_dvd)
  rw [← finrank_mul_extendScalars hFK, cycField_finrank hk_pos, hdeg_eq]

/-! ## Private Helpers for Even `k` in `kummer_finrank_of_sqrt_iff` -/

private lemma zetaC_two_mul_sq {k' : ℕ} (hk'0 : k' ≠ 0) :
    (zetaC (2 * k')) ^ 2 = zetaC k' := by
  unfold zetaC
  rw [← Complex.exp_nat_mul]
  congr 1
  have hk'C : (k' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk'0
  push_cast
  field_simp [hk'C]

private lemma neg_zetaC_isPrimitiveRoot {k' : ℕ} (hk'0 : k' ≠ 0) (hk'_odd : Odd k') :
    IsPrimitiveRoot (-zetaC k') (2 * k') := by
  have hz' : IsPrimitiveRoot (zetaC k') k' := zetaC_isPrimitiveRoot hk'0
  refine ⟨?_, fun d hd => ?_⟩
  · rw [pow_mul, neg_sq, pow_right_comm, hz'.pow_eq_one, one_pow]
  · have h2d : (zetaC k') ^ (2 * d) = 1 := by
      calc (zetaC k') ^ (2 * d) = ((zetaC k') ^ 2) ^ d := pow_mul _ 2 d
        _ = ((-zetaC k') ^ 2) ^ d := by rw [neg_sq]
        _ = ((-zetaC k') ^ d) ^ 2 := by rw [← pow_mul, mul_comm 2 d, pow_mul]
        _ = 1 ^ 2 := by rw [hd]
        _ = 1 := one_pow 2
    have hk'd2 : k' ∣ 2 * d := hz'.dvd_of_pow_eq_one (2 * d) h2d
    have hcop : Nat.Coprime k' 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        exact (Nat.not_even_iff_odd.mpr hk'_odd) (even_iff_two_dvd.mpr h2))).symm
    have hk'd : k' ∣ d := hcop.dvd_of_dvd_mul_left hk'd2
    obtain ⟨q, rfl⟩ := hk'd
    have hq_pow : (-1 : ℂ) ^ q = 1 := by
      have hstep : (-zetaC k') ^ k' = -1 := by
        rw [neg_eq_neg_one_mul, mul_pow, hk'_odd.neg_one_pow, hz'.pow_eq_one, mul_one]
      rw [pow_mul, hstep] at hd
      exact hd
    have h2q : 2 ∣ q := by
      by_contra hnot
      have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
      rw [hq_odd.neg_one_pow] at hq_pow
      norm_num at hq_pow
    obtain ⟨t, rfl⟩ := h2q
    exact ⟨t, by ring⟩

private lemma cycField_two_mul {k' : ℕ} (hk'0 : k' ≠ 0) (hk'_odd : Odd k') :
    cycField (2 * k') = cycField k' := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    have hk0 : 2 * k' ≠ 0 := by omega
    let : NeZero (2 * k') := ⟨hk0⟩
    have hprim := neg_zetaC_isPrimitiveRoot hk'0 hk'_odd
    obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one (zetaC_isPrimitiveRoot hk0).pow_eq_one
    rw [← hi]
    exact (cycField k').pow_mem ((cycField k').neg_mem (zetaC_mem_cycField k')) i
  · apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rw [← zetaC_two_mul_sq hk'0]
    exact (cycField (2 * k')).pow_mem (zetaC_mem_cycField (2 * k')) 2

private lemma finrank_adjoin_sqrt_eq_two {E : IntermediateField ℚ ℂ} {u : ℤ} {w : ℂ}
    (hw2 : w ^ 2 = (u : ℂ)) (hw_not : w ∉ E) :
    Module.finrank E (IntermediateField.adjoin E ({w} : Set ℂ)) = 2 := by
  have hw_int : IsIntegral E w := by
    refine ⟨X ^ 2 - C (u : E), monic_X_pow_sub_C (u : E) (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hw2]
    simp
  have hnsq : ∀ r : E, r ^ 2 ≠ (u : E) := by
    intro r hr
    have hrC : r.1 ^ 2 = w ^ 2 := by
      have h := congrArg Subtype.val hr
      simpa [hw2] using h
    have hfac : (r.1 - w) * (r.1 + w) = 0 := by linear_combination hrC
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have hwr : w = r.1 := by linear_combination -hsub
      exact hw_not (hwr ▸ r.2)
    · have hwr : w = -r.1 := by linear_combination hadd
      exact hw_not (hwr ▸ E.neg_mem r.2)
  have hirr : Irreducible (X ^ 2 - C (u : E) : E[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two hnsq
  have hmin : minpoly E w = X ^ 2 - C (u : E) :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, map_pow, aeval_X, aeval_C, hw2]; simp)
      (monic_X_pow_sub_C (u : E) (by norm_num))).symm
  rw [IntermediateField.adjoin.finrank hw_int, hmin, natDegree_X_pow_sub_C]

/-! ## Step 1d(C): `kummer_finrank_of_sqrt_iff` -/

/-- Exact degree `[K_k : ℚ] = kummerDeg m u k` for all squarefree `k ≥ 1`, parameterized by the
quadratic cyclotomic membership criterion `hsqrt`. -/
lemma kummer_finrank_of_sqrt_iff {a b u : ℤ} {m k : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k)
    [NumberField (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos))]
    (hsqrt : ∀ {u : ℤ}, Squarefree u → u ≠ 1 → ∀ {k : ℕ}, 1 ≤ k →
      Squarefree k → Odd k →
      ((∃ w : ℂ, w ^ 2 = (u : ℂ) ∧ w ∈ IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ)) ↔
        (u % 4 = 1 ∧ u.natAbs ∣ k))) :
    Module.finrank ℚ (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos)) = kummerDeg m u k := by
  by_cases h2k : 2 ∣ k
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
    have ha0 : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
    set k' := k / 2
    have hk_eq : k = 2 * k' := (Nat.mul_div_cancel' h2k).symm
    have hk'_pos : 1 ≤ k' := by omega
    have hk'0 : k' ≠ 0 := by omega
    have hk'_sqf : Squarefree k' := hk_sqf.squarefree_of_dvd ⟨2, by omega⟩
    have h2_ndvd_k' : ¬ 2 ∣ k' := by
      intro h2
      obtain ⟨t, ht⟩ := h2
      have h4 : 2 * 2 ∣ k := ⟨t, by omega⟩
      have hu2 : IsUnit (2 : ℕ) := hk_sqf 2 h4
      rw [Nat.isUnit_iff] at hu2
      omega
    have hk'_odd : Odd k' := Nat.odd_iff.mpr (by omega)
    have hcop_2k' : Nat.Coprime 2 k' := Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_k'
    have htot : Nat.totient k = Nat.totient k' := by
      rw [hk_eq, Nat.totient_mul hcop_2k', Nat.totient_two, one_mul]
    have hcop_2m : Nat.Coprime 2 m :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
        (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h2)
    have hgcd : Nat.gcd k m = Nat.gcd k' m := by
      rw [hk_eq, Nat.gcd_comm (2 * k') m, Nat.gcd_comm k' m, hcop_2m.gcd_mul_left_cancel_right]
    have hk1_eq : k / Nat.gcd k m = 2 * (k' / Nat.gcd k' m) := by
      rw [hgcd, hk_eq, Nat.mul_div_assoc 2 (Nat.gcd_dvd_left k' m)]
    obtain ⟨c, hc⟩ := hau
    have hu_ne_one : u ≠ 1 := by
      intro hu1
      apply hnsq
      exact ⟨c, by rw [hc, hu1, one_mul, sq]⟩
    have hc0 : c ≠ 0 := by
      intro h
      apply ha0
      rw [hc, h]
      ring
    have hcC0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    obtain ⟨hNF', _, _⟩ := kummerField_isSplittingField ha0 hk'0
    set K := kummerField a hk0
    set K' := kummerField a hk'0
    set F' := cycField k'
    have hF_eq : cycField k = F' := by
      have h := cycField_two_mul hk'0 hk'_odd
      rwa [← hk_eq] at h
    let x : ℂ := radC a hk0
    let x' : ℂ := radC a hk'0
    have hx_pow : x ^ k = (a : ℂ) := radC_pow a hk0
    have hx'_pow : x' ^ k' = (a : ℂ) := radC_pow a hk'0
    have hx2_pow : (x ^ 2) ^ k' = (a : ℂ) := by
      rw [← pow_mul, ← hk_eq, hx_pow]
    have haC0 : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have hx_ne : x ≠ 0 := fun h => haC0 (by rw [← hx_pow, h, zero_pow hk0])
    have hx'_ne : x' ≠ 0 := fun h => haC0 (by rw [← hx'_pow, h, zero_pow hk'0])
    let : NeZero k' := ⟨hk'0⟩
    have hz' : IsPrimitiveRoot (zetaC k') k' := zetaC_isPrimitiveRoot hk'0
    have hzeta'_mem_K : zetaC k' ∈ K := by
      have hsq := zetaC_two_mul_sq hk'0
      rw [← hk_eq] at hsq
      rw [← hsq]
      exact K.pow_mem (zetaC_mem_kummerField a hk0) 2
    have hK'K : K' ≤ K := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hzeta'_mem_K
      · have hq : (x' / x ^ 2) ^ k' = 1 := by
          rw [div_pow, hx'_pow, hx2_pow, div_self haC0]
        obtain ⟨i, _, hi⟩ := hz'.eq_pow_of_pow_eq_one hq
        have hx'_eq : x' = (zetaC k') ^ i * x ^ 2 :=
          (div_eq_iff (pow_ne_zero 2 hx_ne)).mp hi.symm
        change x' ∈ K
        rw [hx'_eq]
        exact K.mul_mem (K.pow_mem hzeta'_mem_K i) (K.pow_mem (radC_mem_kummerField a hk0) 2)
    have hx2_mem_K' : x ^ 2 ∈ K' := by
      have hq : (x ^ 2 / x') ^ k' = 1 := by
        rw [div_pow, hx2_pow, hx'_pow, div_self haC0]
      obtain ⟨i, _, hi⟩ := hz'.eq_pow_of_pow_eq_one hq
      have hx2_eq : x ^ 2 = (zetaC k') ^ i * x' := (div_eq_iff hx'_ne).mp hi.symm
      rw [hx2_eq]
      exact K'.mul_mem (K'.pow_mem (zetaC_mem_kummerField a hk'0) i) (radC_mem_kummerField a hk'0)
    let s : ℂ := x ^ k'
    let w : ℂ := s / (c : ℂ)
    have hs2 : s ^ 2 = (a : ℂ) := by
      dsimp only [s]
      rw [← pow_mul, mul_comm, ← hk_eq, hx_pow]
    have hw2 : w ^ 2 = (u : ℂ) := by
      dsimp only [w]
      rw [div_pow, hs2]
      have ha_eq : (a : ℂ) = (u : ℂ) * (c : ℂ) ^ 2 := by exact_mod_cast hc
      rw [ha_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hcC0)]
    have hw_mem_K : w ∈ K :=
      K.div_mem (K.pow_mem (radC_mem_kummerField a hk0) k') (K.intCast_mem c)
    set K_K' : IntermediateField K' ℂ := IntermediateField.extendScalars hK'K
    have hKK'_eq : K_K' = IntermediateField.adjoin K' ({w} : Set ℂ) := by
      apply le_antisymm
      · intro y hy
        have hKle : K ≤ (IntermediateField.adjoin K' ({w} : Set ℂ)).restrictScalars ℚ := by
          apply IntermediateField.adjoin_le_iff.mpr
          intro v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl
          · change zetaC k ∈ IntermediateField.adjoin K' ({w} : Set ℂ)
            have hzk_in_F' : zetaC k ∈ F' := hF_eq ▸ zetaC_mem_cycField k
            have hF'K' : F' ≤ K' :=
              IntermediateField.adjoin_le_iff.mpr (by
                intro z hz
                rcases Set.mem_singleton_iff.mp hz with rfl
                exact zetaC_mem_kummerField a hk'0)
            exact (IntermediateField.adjoin K' ({w} : Set ℂ)).algebraMap_mem ⟨zetaC k, hF'K' hzk_in_F'⟩
          · change x ∈ IntermediateField.adjoin K' ({w} : Set ℂ)
            obtain ⟨t, ht⟩ := hk'_odd
            have hs_eq : s = w * (c : ℂ) := by
              dsimp only [w]
              rw [div_mul_cancel₀ _ hcC0]
            have hx_expr : x = (w * (c : ℂ)) / (x ^ 2) ^ t := by
              have hx2t_ne : x ^ (2 * t) ≠ 0 := pow_ne_zero (2 * t) hx_ne
              rw [← hs_eq]
              dsimp only [s]
              rw [ht, ← pow_mul, pow_succ, mul_div_cancel_left₀ _ hx2t_ne]
            rw [hx_expr]
            set E := IntermediateField.adjoin K' ({w} : Set ℂ)
            have hwE : w ∈ E := IntermediateField.subset_adjoin K' {w} (Set.mem_singleton w)
            have hcE : (c : ℂ) ∈ E := E.intCast_mem c
            have hx2E : x ^ 2 ∈ E := E.algebraMap_mem ⟨x ^ 2, hx2_mem_K'⟩
            exact E.div_mem (E.mul_mem hwE hcE) (E.pow_mem hx2E t)
        exact hKle hy
      · apply IntermediateField.adjoin_le_iff.mpr
        intro v hv
        rcases Set.mem_singleton_iff.mp hv with rfl
        exact hw_mem_K
    have hK'_deg : Module.finrank ℚ K' = Nat.totient k' * (k' / Nat.gcd k' m) :=
      odd_kummer_finrank ha hm1 hmodd hab hb hk'_pos hk'_sqf hk'_odd
    have hF'K' : F' ≤ K' :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact zetaC_mem_kummerField a hk'0)
    have hK'_rel_deg : Module.finrank F' (IntermediateField.extendScalars hF'K') =
        k' / Nat.gcd k' m := by
      have hmul := finrank_mul_extendScalars hF'K'
      rw [cycField_finrank hk'_pos, hK'_deg] at hmul
      exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by omega)) hmul
    have hw_iff_F' : w ∈ K' ↔ w ∈ F' := by
      constructor
      · intro hwK'
        by_contra hw_not_F'
        have hL_deg : Module.finrank F' (IntermediateField.adjoin F' ({w} : Set ℂ)) = 2 :=
          finrank_adjoin_sqrt_eq_two hw2 hw_not_F'
        have hL_le : IntermediateField.adjoin F' ({w} : Set ℂ) ≤
            IntermediateField.extendScalars hF'K' := by
          apply IntermediateField.adjoin_le_iff.mpr
          intro v hv
          rcases Set.mem_singleton_iff.mp hv with rfl
          exact hwK'
        have h2dvd : 2 ∣ k' / Nat.gcd k' m := by
          rw [← hL_deg, ← hK'_rel_deg]
          exact finrank_dvd_of_le hL_le
        have h2k' : 2 ∣ k' := h2dvd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k' m))
        exact h2_ndvd_k' h2k'
      · exact fun hwF' => hF'K' hwF'
    have hw_iff_exists : w ∈ F' ↔ (∃ w₀ : ℂ, w₀ ^ 2 = (u : ℂ) ∧ w₀ ∈ F') := by
      constructor
      · exact fun hwF' => ⟨w, hw2, hwF'⟩
      · rintro ⟨w₀, hw₀2, hw₀F'⟩
        have hfac : (w - w₀) * (w + w₀) = 0 := by linear_combination hw2 - hw₀2
        rcases mul_eq_zero.mp hfac with hsub | hadd
        · have : w = w₀ := by linear_combination hsub
          rwa [this]
        · have : w = -w₀ := by linear_combination hadd
          rw [this]
          exact F'.neg_mem hw₀F'
    have hw_iff_arith : w ∈ K' ↔ (u % 4 = 1 ∧ u.natAbs ∣ k') :=
      hw_iff_F'.trans (hw_iff_exists.trans (hsqrt hu_sqf hu_ne_one hk'_pos hk'_sqf hk'_odd))
    have hcond_iff : (u % 4 = 1 ∧ 2 ∣ k ∧ u.natAbs ∣ k) ↔ (u % 4 = 1 ∧ u.natAbs ∣ k') := by
      constructor
      · rintro ⟨hmod, _, hdvd⟩
        refine ⟨hmod, ?_⟩
        have h2_ndvd_u : ¬ 2 ∣ u.natAbs := by
          intro h2u
          have h2z : (2 : ℤ) ∣ u := Int.ofNat_dvd_left.mpr h2u
          obtain ⟨t, ht⟩ := h2z
          omega
        have hcop_u2 : Nat.Coprime u.natAbs 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_u).symm
        rw [hk_eq] at hdvd
        exact hcop_u2.dvd_of_dvd_mul_left hdvd
      · rintro ⟨hmod, hdvd⟩
        exact ⟨hmod, h2k, hdvd.trans ⟨2, by omega⟩⟩
    have hmul_tot : Nat.totient k * (k / Nat.gcd k m) =
        2 * (Nat.totient k' * (k' / Nat.gcd k' m)) := by
      rw [htot, hk1_eq]
      ring
    unfold kummerDeg
    by_cases hcond : u % 4 = 1 ∧ u.natAbs ∣ k'
    · have hcond_full : u % 4 = 1 ∧ 2 ∣ k ∧ u.natAbs ∣ k := hcond_iff.mpr hcond
      simp only [hcond_full, and_self, ↓reduceIte]
      rw [hmul_tot, Nat.mul_div_right _ (by norm_num)]
      have hwK' : w ∈ K' := hw_iff_arith.mpr hcond
      have hKK'_bot : K_K' = ⊥ := by
        rw [hKK'_eq]
        apply le_antisymm
        · apply IntermediateField.adjoin_le_iff.mpr
          intro v hv
          rcases Set.mem_singleton_iff.mp hv with rfl
          exact (⊥ : IntermediateField K' ℂ).algebraMap_mem ⟨w, hwK'⟩
        · exact bot_le
      have hdeg1 : Module.finrank K' K_K' = 1 := by
        rw [hKK'_bot]
        exact IntermediateField.finrank_bot
      rw [← finrank_mul_extendScalars hK'K, hK'_deg, hdeg1, mul_one]
    · have hcond_full : ¬ (u % 4 = 1 ∧ 2 ∣ k ∧ u.natAbs ∣ k) := fun h => hcond (hcond_iff.mp h)
      simp only [hcond_full, ↓reduceIte]
      rw [hmul_tot]
      have hw_not_K' : w ∉ K' := fun h => hcond (hw_iff_arith.mp h)
      have hdeg2 : Module.finrank K' K_K' = 2 := by
        rw [hKK'_eq]
        exact finrank_adjoin_sqrt_eq_two hw2 hw_not_K'
      rw [← finrank_mul_extendScalars hK'K, hK'_deg, hdeg2, mul_comm]
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    unfold kummerDeg
    have hnot : ¬ (u % 4 = 1 ∧ 2 ∣ k ∧ u.natAbs ∣ k) := fun h => h2k h.2.1
    simp only [hnot, ↓reduceIte]
    exact odd_kummer_finrank ha hm1 hmodd hab hb hk_pos hk_sqf hk_odd

end OddAndFinrank

end ArtinHooleyArtinConstantNonpower
