import Mathlib

/-!
# Mann's Theorem (1965) on Vanishing Sums of Roots of Unity

Proves:
1. `mann_theorem`: For any minimal vanishing rational linear combination `∑ z ∈ S, (c z : ℂ) * z = 0`
   of `N`-th roots of unity, there exists a squarefree `m ∣ N` whose prime factors are all
   `≤ S.card` such that `(z / w) ^ m = 1` for all `z, w ∈ S`.
2. `partition_minimal_vanishing`: Every vanishing rational linear combination partitions into
   pairwise disjoint minimal vanishing subsets with the exact same coefficients.
3. `minimal_odd_card_cases`, `minimal_odd_card_three`, `minimal_odd_card_le_eight_dvd_105`:
   Structural consequences for odd-order roots of unity.
-/

noncomputable section

namespace CycleNoMixing

open scoped BigOperators
open Polynomial

/-- `IsRootOfUnity z` means `∃ m > 0, z ^ m = 1`. -/
def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ z ^ m = 1

lemma isRootOfUnity_ne_zero {z : ℂ} (hz : IsRootOfUnity z) : z ≠ 0 := by
  rcases hz with ⟨m, hm, hzm⟩
  intro h0
  rw [h0, zero_pow hm.ne'] at hzm
  exact zero_ne_one hzm

/-- A minimal vanishing rational linear combination of roots of unity. -/
def IsMinimalVanishing (S : Finset ℂ) (c : ℂ → ℚ) : Prop :=
  S.Nonempty ∧
  (∀ z ∈ S, IsRootOfUnity z) ∧
  (∀ z ∈ S, c z ≠ 0) ∧
  (∑ z ∈ S, (c z : ℂ) * z = 0) ∧
  (∀ T ⊂ S, T.Nonempty → ∑ z ∈ T, (c z : ℂ) * z ≠ 0)

/-- The cyclotomic subfield `ℚ(ζ_m) ⊆ ℂ` for `m > 0`. -/
def cycloField (m : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)}

lemma zeta_mem_cycloField (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / m) ∈ cycloField m :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

lemma pow_mem_cycloField {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m = 1) :
    z ∈ cycloField m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨k, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one hz
  exact pow_mem (zeta_mem_cycloField m) k

lemma cycloField_le_of_dvd {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) :
    cycloField d ≤ cycloField m := by
  rw [cycloField, IntermediateField.adjoin_le_iff]
  rintro x rfl
  refine pow_mem_cycloField hm ?_
  rcases hdm with ⟨q, rfl⟩
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [pow_mul, hprim.pow_eq_one, one_pow]

lemma finrank_cycloField {m : ℕ} (hm : 0 < m) :
    Module.finrank ℚ (cycloField m) = Nat.totient m := by
  have : NeZero m := ⟨hm.ne'⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hint : IsIntegral ℚ ζ := (hprim.isIntegral hm).tower_top
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hm
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic m ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  change Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = Nat.totient m
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_cyclotomic]

lemma cycloField_eq_adjoin_of_dvd {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) :
    IntermediateField.adjoin (cycloField d) ({Complex.exp (2 * Real.pi * Complex.I / m)} : Set ℂ) =
      IntermediateField.extendScalars (cycloField_le_of_dvd hd hm hdm) := by
  set ζm := Complex.exp (2 * Real.pi * Complex.I / m)
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x rfl
    exact zeta_mem_cycloField m
  · intro x hx
    change x ∈ cycloField m at hx
    have hsub : cycloField m ≤
        (IntermediateField.adjoin (cycloField d) ({ζm} : Set ℂ)).restrictScalars ℚ := by
      rw [cycloField, IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact IntermediateField.subset_adjoin (cycloField d) _ (Set.mem_singleton _)
    exact hsub hx

lemma minpoly_natDegree_over_cycloField {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) :
    (minpoly (cycloField d) (Complex.exp (2 * Real.pi * Complex.I / m))).natDegree *
      Nat.totient d = Nat.totient m := by
  set ζm := Complex.exp (2 * Real.pi * Complex.I / m)
  have hprim : IsPrimitiveRoot ζm m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hint : IsIntegral (cycloField d) ζm := (hprim.isIntegral hm).tower_top
  have hle := cycloField_le_of_dvd hd hm hdm
  have hfin_eq : Module.finrank (cycloField d) (IntermediateField.extendScalars hle) =
      (minpoly (cycloField d) ζm).natDegree := by
    rw [← cycloField_eq_adjoin_of_dvd hd hm hdm, IntermediateField.adjoin.finrank hint]
  have hmul := Module.finrank_mul_finrank ℚ (cycloField d) (IntermediateField.extendScalars hle)
  have htop : Module.finrank ℚ (IntermediateField.extendScalars hle) = Nat.totient m := by
    let e : IntermediateField.extendScalars hle ≃ₗ[ℚ] cycloField m := LinearEquiv.refl ℚ _
    rw [e.finrank_eq, finrank_cycloField hm]
  rw [finrank_cycloField hd, hfin_eq, htop, mul_comm] at hmul
  exact hmul

private lemma coeff_finset_sum_poly {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-- When `m = p * d` with `p` prime and `p ∣ d`, the powers `1, ζ_m, ..., ζ_m^(p-1)` are linearly
independent over `cycloField d`. -/
lemma linearIndep_pow_of_prime_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hpd : p ∣ d)
    (a : Fin p → ℂ) (ha : ∀ r, a r ∈ cycloField d)
    (hsum : ∑ r : Fin p, a r * (Complex.exp (2 * Real.pi * Complex.I / (p * d : ℕ))) ^ r.val = 0) :
    ∀ r : Fin p, a r = 0 := by
  set m := p * d
  have hm : 0 < m := Nat.mul_pos hp.pos hd
  set ζm := Complex.exp (2 * Real.pi * Complex.I / m)
  have hdeg_mul := minpoly_natDegree_over_cycloField hd hm (dvd_mul_left d p)
  have htot : Nat.totient m = p * Nat.totient d := Nat.totient_mul_of_dvd hpd
  have htot_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  have hdeg : (minpoly (cycloField d) ζm).natDegree = p := by
    rw [htot] at hdeg_mul
    exact Nat.eq_of_mul_eq_mul_right htot_pos hdeg_mul
  let P : Polynomial (cycloField d) :=
    ∑ r : Fin p, Polynomial.C (⟨a r, ha r⟩ : cycloField d) * Polynomial.X ^ r.val
  have hP_coeff : ∀ r : Fin p, P.coeff r.val = ⟨a r, ha r⟩ := by
    intro r
    simp only [P, coeff_finset_sum_poly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr
      have hne' : r.val ≠ x.val := fun h => hxr (Fin.ext h.symm)
      simp [hne']
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hP_coeff_ge : ∀ k, p ≤ k → P.coeff k = 0 := by
    intro k hk
    simp only [P, coeff_finset_sum_poly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hlt : x.val < p := x.isLt
    simp [show k ≠ x.val by omega]
  have hP_eval : Polynomial.aeval ζm P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hsum
  have hP_zero : P = 0 := by
    by_contra hne
    have hdvd : minpoly (cycloField d) ζm ∣ P := minpoly.dvd (cycloField d) ζm hP_eval
    have hle : p ≤ P.natDegree := hdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hne
    have hle_p : P.natDegree ≤ p - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hP_coeff_ge k (by omega)
    have hp2 := hp.two_le
    omega
  intro r
  have hc : P.coeff r.val = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  rw [hP_coeff r] at hc
  exact congrArg Subtype.val hc

/-- When `m = p * d` with `p` prime and `¬ p ∣ d`, any `cycloField d`-linear relation among
`1, ζ_p, ..., ζ_p^(p-1)` must have all coefficients equal. -/
lemma eq_coeffs_of_prime_not_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hnd : ¬ p ∣ d)
    (a : Fin p → ℂ) (ha : ∀ r, a r ∈ cycloField d)
    (hsum : ∑ r : Fin p, a r * (Complex.exp (2 * Real.pi * Complex.I / p)) ^ r.val = 0) :
    ∀ r s : Fin p, a r = a s := by
  set m := p * d
  have hm : 0 < m := Nat.mul_pos hp.pos hd
  set ζp := Complex.exp (2 * Real.pi * Complex.I / p)
  set ζm := Complex.exp (2 * Real.pi * Complex.I / m)
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
  have hprim_p : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hint_p : IsIntegral (cycloField d) ζp := (hprim_p.isIntegral hp.pos).tower_top
  have hle := cycloField_le_of_dvd hd hm (dvd_mul_left d p)
  have hadj : IntermediateField.adjoin (cycloField d) ({ζp} : Set ℂ) =
      IntermediateField.extendScalars hle := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact cycloField_le_of_dvd hp.pos hm (dvd_mul_right p d) (zeta_mem_cycloField p)
    · rw [← cycloField_eq_adjoin_of_dvd hd hm (dvd_mul_left d p), IntermediateField.adjoin_le_iff]
      rintro x rfl
      have hbez : (Nat.gcd p d : ℤ) = p * Nat.gcdA p d + d * Nat.gcdB p d := Nat.gcd_eq_gcd_ab p d
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      have hζm_ne : ζm ≠ 0 := Complex.exp_ne_zero _
      have hpow_d : ζm ^ d = ζp := by
        simp only [ζm, ζp, ← Complex.exp_nat_mul]
        congr 1
        have hm' : (m : ℂ) = (p : ℂ) * (d : ℂ) := by exact_mod_cast rfl
        have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [hm']; field_simp
      have hpow_p_mem : ζm ^ p ∈ cycloField d := by
        refine pow_mem_cycloField hd ?_
        rw [← pow_mul]
        exact (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one
      have hζm_eq : ζm = (ζm ^ p) ^ (Nat.gcdA p d) * ζp ^ (Nat.gcdB p d) := by
        rw [← hpow_d, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζm_ne]
        rw [← hbez, zpow_one]
      change ζm ∈ _
      rw [hζm_eq]
      have hbase : ζm ^ p ∈ IntermediateField.adjoin (cycloField d) ({ζp} : Set ℂ) :=
        IntermediateField.algebraMap_mem (IntermediateField.adjoin (cycloField d) ({ζp} : Set ℂ))
          (⟨ζm ^ p, hpow_p_mem⟩ : cycloField d)
      exact mul_mem (zpow_mem hbase _)
        (zpow_mem (IntermediateField.subset_adjoin (cycloField d) _ (Set.mem_singleton _)) _)
  have hdeg : (minpoly (cycloField d) ζp).natDegree = p - 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (cycloField d) (IntermediateField.extendScalars hle)
    have hfin_eq : Module.finrank (cycloField d) (IntermediateField.extendScalars hle) =
        (minpoly (cycloField d) ζp).natDegree := by
      rw [← hadj, IntermediateField.adjoin.finrank hint_p]
    have htop : Module.finrank ℚ (IntermediateField.extendScalars hle) = Nat.totient m := by
      let e : IntermediateField.extendScalars hle ≃ₗ[ℚ] cycloField m := LinearEquiv.refl ℚ _
      rw [e.finrank_eq, finrank_cycloField hm]
    have htot : Nat.totient m = (p - 1) * Nat.totient d := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [finrank_cycloField hd, hfin_eq, htop, htot, mul_comm (Nat.totient d)] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hd) hmul
  let Q : Polynomial (cycloField d) := ∑ r ∈ Finset.range p, Polynomial.X ^ r
  have hQ_eval : Polynomial.aeval ζp Q = 0 := by
    simp only [Q, map_sum, map_pow, Polynomial.aeval_X]
    have hgeom : (ζp - 1) * ∑ r ∈ Finset.range p, ζp ^ r = ζp ^ p - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hprim_p.pow_eq_one, sub_self] at hgeom
    have hne1 : ζp - 1 ≠ 0 := sub_ne_zero.mpr (hprim_p.ne_one hp.one_lt)
    exact (mul_eq_zero.mp hgeom).resolve_left hne1
  have hQ_coeff : ∀ k < p, Q.coeff k = 1 := by
    intro k hk
    simp only [Q, coeff_finset_sum_poly, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [Ne.symm hxk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  have hQ_coeff_ge : ∀ k, p ≤ k → Q.coeff k = 0 := by
    intro k hk
    simp only [Q, coeff_finset_sum_poly, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hlt : x < p := Finset.mem_range.mp hx
    simp [show k ≠ x by omega]
  let last : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
  let P : Polynomial (cycloField d) :=
    ∑ r : Fin p, Polynomial.C (⟨a r, ha r⟩ : cycloField d) * Polynomial.X ^ r.val
  let R : Polynomial (cycloField d) := P - Polynomial.C (⟨a last, ha last⟩ : cycloField d) * Q
  have hP_coeff : ∀ r : Fin p, P.coeff r.val = ⟨a r, ha r⟩ := by
    intro r
    simp only [P, coeff_finset_sum_poly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr
      have hne' : r.val ≠ x.val := fun h => hxr (Fin.ext h.symm)
      simp [hne']
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hP_coeff_ge : ∀ k, p ≤ k → P.coeff k = 0 := by
    intro k hk
    simp only [P, coeff_finset_sum_poly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hlt : x.val < p := x.isLt
    simp [show k ≠ x.val by omega]
  have hR_eval : Polynomial.aeval ζp R = 0 := by
    simp only [R, map_sub, map_mul, Polynomial.aeval_C, hQ_eval, mul_zero, sub_zero]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hsum
  have hR_zero : R = 0 := by
    by_contra hne
    have hdvd : minpoly (cycloField d) ζp ∣ R := minpoly.dvd (cycloField d) ζp hR_eval
    have hle_deg : p - 1 ≤ R.natDegree := hdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hne
    have hR_ge : ∀ k, p - 1 ≤ k → R.coeff k = 0 := by
      intro k hk
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hklt : k < p
      · have hkeq : k = p - 1 := by omega
        subst hkeq
        rw [hP_coeff last, hQ_coeff (p - 1) (Nat.sub_lt hp.pos Nat.one_pos), mul_one, sub_self]
      · rw [hP_coeff_ge k (by omega), hQ_coeff_ge k (by omega), mul_zero, sub_self]
    have hdeg_le : R.natDegree ≤ p - 2 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hR_ge k (by omega)
    have hp2 := hp.two_le
    omega
  have hall : ∀ r : Fin p, a r = a last := by
    intro r
    have hc : R.coeff r.val = 0 := by rw [hR_zero, Polynomial.coeff_zero]
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP_coeff r,
      hQ_coeff r.val r.isLt, mul_one, sub_eq_zero] at hc
    exact congrArg Subtype.val hc
  intro r s
  rw [hall r, hall s]

/-- **Mann's Theorem 1 (1965):**
For a minimal vanishing rational linear combination `∑ z ∈ S, (c z : ℂ) * z = 0` where all
`z ∈ S` are `N`-th roots of unity (`N > 0`), there exists a squarefree divisor `m ∣ N` with
all prime factors `p ∣ m` satisfying `p ≤ S.card`, such that `(z / w) ^ m = 1` for all `z, w ∈ S`. -/
theorem mann_theorem {S : Finset ℂ} {c : ℂ → ℚ} (hmin : IsMinimalVanishing S c)
    {N : ℕ} (hN : 0 < N) (hSN : ∀ z ∈ S, z ^ N = 1) :
    ∃ m : ℕ, 0 < m ∧ m ∣ N ∧ Squarefree m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ S.card) ∧
      ∀ z ∈ S, ∀ w ∈ S, (z / w) ^ m = 1 := by
  classical
  rcases hmin with ⟨⟨z0, hz0⟩, hroots, hcnz, hsum, hno_sub⟩
  let S' : Finset ℂ := S.image (· / z0)
  let c' : ℂ → ℚ := fun x => c (x * z0)
  have hz0_ne : z0 ≠ 0 := isRootOfUnity_ne_zero (hroots z0 hz0)
  have hinj : Set.InjOn (· / z0) (S : Set ℂ) := fun x _ y _ h => (div_left_inj₀ hz0_ne).mp h
  have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hinj
  have h1_mem : (1 : ℂ) ∈ S' := Finset.mem_image.mpr ⟨z0, hz0, div_self hz0_ne⟩
  have hS'_pow : ∀ x ∈ S', x ^ N = 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rw [div_pow, hSN z hz, hSN z0 hz0, div_one]
  have hS'_sum : ∑ x ∈ S', (c' x : ℂ) * x = 0 := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    have : (∑ z ∈ S, (c' (z / z0) : ℂ) * (z / z0)) =
        (∑ z ∈ S, (c z : ℂ) * z) / z0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [c', div_mul_cancel₀ _ hz0_ne, mul_div_assoc]
    rw [this, hsum, zero_div]
  have hS'_min : ∀ T ⊂ S', T.Nonempty → ∑ x ∈ T, (c' x : ℂ) * x ≠ 0 := by
    intro T hT hTne hTsum
    let T0 : Finset ℂ := T.image (· * z0)
    have hT0_sub : T0 ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp (hT.1 hx) with ⟨w, hw, rfl⟩
        rwa [div_mul_cancel₀ _ hz0_ne]
      · intro heq
        have hle : S'.card ≤ T.card := by
          rw [hS'_card, ← heq]; exact Finset.card_image_le
        have hTeq : T = S' := Finset.eq_of_subset_of_card_le hT.1 hle
        exact hT.2 (hTeq ▸ Finset.Subset.refl _)
    have hT0_ne : T0.Nonempty := hTne.image _
    have hinj' : Set.InjOn (· * z0) (T : Set ℂ) := fun x _ y _ h => mul_right_cancel₀ hz0_ne h
    apply hno_sub T0 hT0_sub hT0_ne
    rw [Finset.sum_image (fun x hx y hy h => hinj' hx hy h)]
    have : (∑ x ∈ T, (c (x * z0) : ℂ) * (x * z0)) = (∑ x ∈ T, (c' x : ℂ) * x) * z0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by simp only [c']; ring
    rw [this, hTsum, zero_mul]
  have hex : ∃ m : ℕ, 0 < m ∧ m ∣ N ∧ ∀ x ∈ S', x ^ m = 1 := ⟨N, hN, dvd_refl N, hS'_pow⟩
  let m := Nat.find hex
  have hm_spec : 0 < m ∧ m ∣ N ∧ ∀ x ∈ S', x ^ m = 1 := Nat.find_spec hex
  have hm_pos : 0 < m := hm_spec.1
  have hm_dvd : m ∣ N := hm_spec.2.1
  have hm_pow : ∀ x ∈ S', x ^ m = 1 := hm_spec.2.2
  have hm_least : ∀ d < m, 0 < d → d ∣ N → ¬ ∀ x ∈ S', x ^ d = 1 := fun d hlt hdpos hdN hall =>
    Nat.find_min hex hlt ⟨hdpos, hdN, hall⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  -- (a) `m` is squarefree
  have hm_sqfree : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    rcases hp2 with ⟨k, hmk⟩
    set d := p * k
    have hmd : m = p * d := by rw [hmk]; ring
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · rw [h0, mul_zero] at hmd; omega
      · exact hpos
    have hpd : p ∣ d := dvd_mul_right p k
    have hd_lt : d < m := by have hp2' := hp.two_le; nlinarith
    have hd_dvd : d ∣ N := dvd_trans ⟨p, by rw [hmd, mul_comm]⟩ hm_dvd
    set ζm := Complex.exp (2 * Real.pi * Complex.I / m)
    have hprim_m : IsPrimitiveRoot ζm m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
    have hexp : ∀ x : ℂ, x ∈ S' → ∃ e < m, ζm ^ e = x := fun x hx =>
      hprim_m.eq_pow_of_pow_eq_one (hm_pow x hx)
    let e : ℂ → ℕ := fun x => if hx : x ∈ S' then (hexp x hx).choose else 0
    have he_eq : ∀ x ∈ S', ζm ^ (e x) = x := fun x hx => by
      simp only [e, hx, ↓reduceDIte]; exact (hexp x hx).choose_spec.2
    let bucket : Fin p → Finset ℂ := fun r => S'.filter (fun x => e x % p = r.val)
    let a : Fin p → ℂ := fun r => ∑ x ∈ bucket r, (c' x : ℂ) * (ζm ^ p) ^ (e x / p)
    have hζmp_mem : ζm ^ p ∈ cycloField d := by
      refine pow_mem_cycloField hd_pos ?_
      rw [← pow_mul, ← hmd]; exact hprim_m.pow_eq_one
    have ha_mem : ∀ r : Fin p, a r ∈ cycloField d := fun r => by
      refine sum_mem fun x _ => mul_mem (IntermediateField.algebraMap_mem _ (c' x))
        (pow_mem hζmp_mem _)
    have ha_sum : ∑ r : Fin p, a r *
        (Complex.exp (2 * Real.pi * Complex.I / (p * d : ℕ))) ^ r.val = 0 := by
      have hζeq : Complex.exp (2 * Real.pi * Complex.I / (p * d : ℕ)) = ζm := by simp only [ζm, hmd]
      rw [← hS'_sum]
      trans ∑ r : Fin p, ∑ x ∈ bucket r, (c' x : ℂ) * x
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [hζeq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxS : x ∈ S' := (Finset.mem_filter.mp hx).1
        have hrem : e x % p = r.val := (Finset.mem_filter.mp hx).2
        rw [mul_assoc, ← pow_mul, ← pow_add, ← hrem, Nat.div_add_mod, he_eq x hxS]
      · rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
          constructor
          · rintro ⟨r, hx, _⟩; exact hx
          · intro hx; exact ⟨⟨e x % p, Nat.mod_lt _ hp.pos⟩, hx, rfl⟩
        · intro r1 _ r2 _ hne
          change Disjoint (bucket r1) (bucket r2)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
    have ha_zero := linearIndep_pow_of_prime_dvd hp hd_pos hpd a ha_mem ha_sum
    have he1 : e 1 = 0 := by
      have h1lt : e 1 < m := by simp only [e, h1_mem, ↓reduceDIte]; exact (hexp 1 h1_mem).choose_spec.1
      have h1eq : ζm ^ (e 1) = 1 := he_eq 1 h1_mem
      have hdvd0 : m ∣ e 1 := hprim_m.dvd_of_pow_eq_one (e 1) h1eq
      exact Nat.eq_zero_of_dvd_of_lt hdvd0 h1lt
    have h1_b0 : (1 : ℂ) ∈ bucket ⟨0, hp.pos⟩ := by
      simp only [bucket, Finset.mem_filter, h1_mem, true_and, he1, Nat.zero_mod]
    have hb0_sum : ∑ x ∈ bucket ⟨0, hp.pos⟩, (c' x : ℂ) * x = 0 := by
      have h0 := ha_zero ⟨0, hp.pos⟩
      rw [← h0]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S' := (Finset.mem_filter.mp hx).1
      have hrem : e x % p = 0 := (Finset.mem_filter.mp hx).2
      have hdiv_eq : p * (e x / p) = e x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem)
      rw [← pow_mul, hdiv_eq, he_eq x hxS]
    have hb0_eq : bucket ⟨0, hp.pos⟩ = S' := by
      by_contra hne
      have hss : bucket ⟨0, hp.pos⟩ ⊂ S' :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩
      exact hS'_min _ hss ⟨1, h1_b0⟩ hb0_sum
    apply hm_least d hd_lt hd_pos hd_dvd
    intro x hx
    have hx0 : x ∈ bucket ⟨0, hp.pos⟩ := hb0_eq ▸ hx
    have hrem : e x % p = 0 := (Finset.mem_filter.mp hx0).2
    have hdiv_eq : p * (e x / p) = e x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem)
    rw [← he_eq x hx, ← pow_mul]
    have hdiv : m ∣ e x * d := by
      rw [hmd, ← hdiv_eq]; exact ⟨e x / p, by ring⟩
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, hprim_m.pow_eq_one, one_pow]
  -- (b) Every prime `p ∣ m` satisfies `p ≤ S.card`
  have hm_primes : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ S.card := by
    intro p hp hpm
    by_contra hgt
    push Not at hgt
    have : NeZero p := ⟨hp.ne_zero⟩
    rcases hpm with ⟨d, hmd⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · rw [h0, mul_zero] at hmd; omega
      · exact hpos
    have hnd : ¬ p ∣ d := by
      intro hpd
      rcases hpd with ⟨k, rfl⟩
      have hp2 : p * p ∣ m := ⟨k, by rw [hmd]; ring⟩
      exact hp.not_isUnit (hm_sqfree p hp2)
    have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
    have hd_lt : d < m := by have hp2' := hp.two_le; nlinarith
    have hd_dvd : d ∣ N := dvd_trans ⟨p, by rw [hmd, mul_comm]⟩ hm_dvd
    set ζp := Complex.exp (2 * Real.pi * Complex.I / p)
    have hprim_p : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hdecomp : ∀ x ∈ S', ∃ r < p, (x / ζp ^ r) ^ d = 1 := by
      intro x hx
      have hxdp : (x ^ d) ^ p = 1 := by rw [← pow_mul, mul_comm d p, ← hmd]; exact hm_pow x hx
      obtain ⟨k, _, hk⟩ := hprim_p.eq_pow_of_pow_eq_one hxdp
      have hbez : (Nat.gcd p d : ℤ) = p * Nat.gcdA p d + d * Nat.gcdB p d := Nat.gcd_eq_gcd_ab p d
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      let b : ℕ := Int.toNat ((Nat.gcdB p d * k) % (p : ℤ))
      have hb_lt : b < p := by
        have hpos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        have h1 : 0 ≤ (Nat.gcdB p d * k) % (p : ℤ) := Int.emod_nonneg _ hpos.ne'
        have h2 : (Nat.gcdB p d * k) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpos
        omega
      refine ⟨b, hb_lt, ?_⟩
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _)))]
      rw [← hk, ← pow_mul]
      have hmod : ((b : ℤ) * d - k) % (p : ℤ) = 0 := by
        have hb_eq : (b : ℤ) = (Nat.gcdB p d * k) % (p : ℤ) := by
          have h1 : 0 ≤ (Nat.gcdB p d * k) % (p : ℤ) :=
            Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hp.ne_zero)
          omega
        rw [hb_eq]
        have h1 : (((Nat.gcdB p d * k) % (p : ℤ)) * d - k) % (p : ℤ) =
            (Nat.gcdB p d * k * d - k) % (p : ℤ) := by
          conv_lhs => rw [Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
        rw [h1]
        have h2 : Nat.gcdB p d * (k : ℤ) * d - k = -(p : ℤ) * (Nat.gcdA p d * k) := by
          linear_combination -(k : ℤ) * hbez
        rw [h2]
        simp
      have hdvd_z : (p : ℤ) ∣ ((b : ℤ) * d - k) := Int.dvd_of_emod_eq_zero hmod
      rcases hdvd_z with ⟨q, hq⟩
      have hζp_ne : ζp ≠ 0 := Complex.exp_ne_zero _
      have heq_z : ζp ^ ((b : ℤ) * d) = ζp ^ (k : ℤ) := by
        have : (b : ℤ) * d = (k : ℤ) + (p : ℤ) * q := by linarith
        rw [this, zpow_add₀ hζp_ne, zpow_mul]
        have hp1 : ζp ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact hprim_p.pow_eq_one
        rw [hp1, one_zpow, mul_one]
      simpa [← zpow_natCast] using heq_z.symm
    let rOf : ℂ → ℕ := fun x => if hx : x ∈ S' then (hdecomp x hx).choose else 0
    have hr_lt : ∀ x ∈ S', rOf x < p := fun x hx => by
      simp only [rOf, hx, ↓reduceDIte]; exact (hdecomp x hx).choose_spec.1
    have hr_pow : ∀ x ∈ S', (x / ζp ^ (rOf x)) ^ d = 1 := fun x hx => by
      simp only [rOf, hx, ↓reduceDIte]; exact (hdecomp x hx).choose_spec.2
    let bucket : Fin p → Finset ℂ := fun r => S'.filter (fun x => rOf x = r.val)
    let a : Fin p → ℂ := fun r => ∑ x ∈ bucket r, (c' x : ℂ) * (x / ζp ^ r.val)
    have ha_mem : ∀ r : Fin p, a r ∈ cycloField d := fun r => by
      refine sum_mem fun x hx => mul_mem (IntermediateField.algebraMap_mem _ (c' x)) ?_
      have hxS : x ∈ S' := (Finset.mem_filter.mp hx).1
      have hreq : rOf x = r.val := (Finset.mem_filter.mp hx).2
      exact pow_mem_cycloField hd_pos (hreq ▸ hr_pow x hxS)
    have ha_sum : ∑ r : Fin p, a r * ζp ^ r.val = 0 := by
      rw [← hS'_sum]
      trans ∑ r : Fin p, ∑ x ∈ bucket r, (c' x : ℂ) * x
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]
      · rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
          constructor
          · rintro ⟨r, hx, _⟩; exact hx
          · intro hx; exact ⟨⟨rOf x, hr_lt x hx⟩, hx, rfl⟩
        · intro r1 _ r2 _ hne
          change Disjoint (bucket r1) (bucket r2)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
    have ha_eq := eq_coeffs_of_prime_not_dvd hp hd_pos hnd a ha_mem ha_sum
    have hex_empty : ∃ r0 : Fin p, bucket r0 = ∅ := by
      let img : Finset (Fin p) := S'.image (fun x => if hx : x ∈ S' then ⟨rOf x, hr_lt x hx⟩ else ⟨0, hp.pos⟩)
      have hcard : img.card < (Finset.univ : Finset (Fin p)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le (hS'_card.symm ▸ hgt)
      obtain ⟨r0, _, hr0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨r0, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hr0_not ?_⟩
      have hxS : x ∈ S' := (Finset.mem_filter.mp hx).1
      have hreq : rOf x = r0.val := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨x, hxS, ?_⟩
      simp only [hxS, ↓reduceDIte]
      exact Fin.ext hreq
    obtain ⟨r0, hr0⟩ := hex_empty
    have ha_zero : ∀ r : Fin p, a r = 0 := fun r => by
      rw [ha_eq r r0]; simp [a, hr0]
    have hr1 : rOf 1 = 0 := by
      have h1d := hr_pow 1 h1_mem
      rw [one_div, inv_pow, inv_eq_one, ← pow_mul] at h1d
      have hdvd_p : p ∣ rOf 1 * d := hprim_p.dvd_of_pow_eq_one _ h1d
      have hdvd_r : p ∣ rOf 1 := hcop.dvd_of_dvd_mul_right hdvd_p
      exact Nat.eq_zero_of_dvd_of_lt hdvd_r (hr_lt 1 h1_mem)
    have h1_b0 : (1 : ℂ) ∈ bucket ⟨0, hp.pos⟩ := by
      simp only [bucket, Finset.mem_filter, h1_mem, true_and, hr1]
    have hb0_sum : ∑ x ∈ bucket ⟨0, hp.pos⟩, (c' x : ℂ) * x = 0 := by
      simpa [a] using ha_zero ⟨0, hp.pos⟩
    have hb0_eq : bucket ⟨0, hp.pos⟩ = S' := by
      by_contra hne
      have hss : bucket ⟨0, hp.pos⟩ ⊂ S' :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩
      exact hS'_min _ hss ⟨1, h1_b0⟩ hb0_sum
    apply hm_least d hd_lt hd_pos hd_dvd
    intro x hx
    have hx0 : x ∈ bucket ⟨0, hp.pos⟩ := hb0_eq ▸ hx
    have hreq : rOf x = 0 := (Finset.mem_filter.mp hx0).2
    have := hr_pow x hx
    rwa [hreq, pow_zero, div_one] at this
  refine ⟨m, hm_pos, hm_dvd, hm_sqfree, hm_primes, ?_⟩
  intro z hz w hw
  have hz' : (z / z0) ^ m = 1 := hm_pow (z / z0) (Finset.mem_image_of_mem _ hz)
  have hw' : (w / z0) ^ m = 1 := hm_pow (w / z0) (Finset.mem_image_of_mem _ hw)
  have heq : z / w = (z / z0) / (w / z0) := by
    field_simp [hz0_ne, isRootOfUnity_ne_zero (hroots w hw)]
  rw [heq, div_pow, hz', hw', div_one]

/-- Every vanishing rational linear combination of roots of unity partitions into pairwise
disjoint minimal vanishing subsets with the exact same coefficients. -/
lemma partition_minimal_vanishing (S : Finset ℂ) (c : ℂ → ℚ)
    (hroots : ∀ z ∈ S, IsRootOfUnity z)
    (hcnz : ∀ z ∈ S, c z ≠ 0)
    (hsum : ∑ z ∈ S, (c z : ℂ) * z = 0) :
    ∃ P : List (Finset ℂ),
      (∀ A ∈ P, IsMinimalVanishing A c) ∧
      P.Pairwise Disjoint ∧
      (∀ z, z ∈ S ↔ ∃ A ∈ P, z ∈ A) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hne : S.Nonempty
    · by_cases hmin : ∀ T ⊂ S, T.Nonempty → ∑ z ∈ T, (c z : ℂ) * z ≠ 0
      · refine ⟨[S], ?_, List.pairwise_singleton _ _, ?_⟩
        · intro A hA
          rw [List.mem_singleton.mp hA]
          exact ⟨hne, hroots, hcnz, hsum, hmin⟩
        · intro z; simp
      · push Not at hmin
        rcases hmin with ⟨T, hTss, hTne, hTsum⟩
        have hTlt : T.card < k := hcard ▸ Finset.card_lt_card hTss
        have hUsub : S \ T ⊆ S := Finset.sdiff_subset
        have hUlt : (S \ T).card < k := by
          rw [← hcard, Finset.card_sdiff_of_subset hTss.1]
          exact Nat.sub_lt (Finset.card_pos.mpr hne) (Finset.card_pos.mpr hTne)
        have hUsum : ∑ z ∈ S \ T, (c z : ℂ) * z = 0 := by
          have hadd := Finset.sum_sdiff (f := fun z => (c z : ℂ) * z) hTss.1
          rw [hTsum, add_zero, hsum] at hadd
          exact hadd
        obtain ⟨P1, hP1m, hP1d, hP1u⟩ := ih T.card hTlt T
          (fun z hz => hroots z (hTss.1 hz)) (fun z hz => hcnz z (hTss.1 hz)) hTsum rfl
        obtain ⟨P2, hP2m, hP2d, hP2u⟩ := ih (S \ T).card hUlt (S \ T)
          (fun z hz => hroots z (hUsub hz)) (fun z hz => hcnz z (hUsub hz)) hUsum rfl
        refine ⟨P1 ++ P2, ?_, ?_, ?_⟩
        · intro A hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact hP1m A h1
          · exact hP2m A h2
        · rw [List.pairwise_append]
          refine ⟨hP1d, hP2d, fun A hA B hB => ?_⟩
          rw [Finset.disjoint_left]
          intro z hzA hzB
          have hzT : z ∈ T := (hP1u z).mpr ⟨A, hA, hzA⟩
          have hzU : z ∈ S \ T := (hP2u z).mpr ⟨B, hB, hzB⟩
          exact (Finset.mem_sdiff.mp hzU).2 hzT
        · intro z
          constructor
          · intro hz
            by_cases hzT : z ∈ T
            · obtain ⟨A, hA, hzA⟩ := (hP1u z).mp hzT
              exact ⟨A, List.mem_append_left P2 hA, hzA⟩
            · obtain ⟨A, hA, hzA⟩ := (hP2u z).mp (Finset.mem_sdiff.mpr ⟨hz, hzT⟩)
              exact ⟨A, List.mem_append_right P1 hA, hzA⟩
          · rintro ⟨A, hA, hzA⟩
            rcases List.mem_append.mp hA with h1 | h2
            · exact hTss.1 ((hP1u z).mpr ⟨A, h1, hzA⟩)
            · exact hUsub ((hP2u z).mpr ⟨A, h2, hzA⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], by simp, List.Pairwise.nil, by simp⟩

private lemma prod_primeFactors_dvd_of_subset {m : ℕ} (hmsq : Squarefree m) {F : Finset ℕ}
    (hsub : m.primeFactors ⊆ F) : m ∣ F.prod id := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hmsq
  have hle : (m.primeFactors.prod id) ∣ F.prod id := Finset.prod_dvd_prod_of_subset _ _ id hsub
  simpa [id, hprod] using hle

/-- Any minimal vanishing subset of odd-order roots of unity cannot have size 1, 2, or 4. -/
lemma minimal_odd_card_cases {S : Finset ℂ} {c : ℂ → ℚ} (hmin : IsMinimalVanishing S c)
    {N : ℕ} (hNodd : Odd N) (hSN : ∀ z ∈ S, z ^ N = 1) :
    S.card = 3 ∨ 5 ≤ S.card := by
  have hNpos : 0 < N := by rcases hNodd with ⟨k, rfl⟩; omega
  rcases hmin with ⟨hne, hroots, hcnz, hsum, hno_sub⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hne1 : S.card ≠ 1 := by
    intro h1
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hsum
    have hcz : (c z : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (hcnz z (Finset.mem_singleton_self z))
    exact isRootOfUnity_ne_zero (hroots z (Finset.mem_singleton_self z))
      ((mul_eq_zero.mp hsum).resolve_left hcz)
  have hne2 : S.card ≠ 2 := by
    intro h2
    obtain ⟨z, w, hzw, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hzw] at hsum
    have hcz : (c z : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (hcnz z (by simp))
    have hw_ne : w ≠ 0 := isRootOfUnity_ne_zero (hroots w (by simp))
    have hreal : z / w = (-(c w / c z) : ℝ) := by
      have h1 : (c z : ℂ) * z = -((c w : ℂ) * w) := eq_neg_of_add_eq_zero_left hsum
      have h2' : z / w = -(c w : ℂ) / (c z : ℂ) := by
        rw [div_eq_iff hw_ne]
        apply mul_left_cancel₀ hcz
        calc (c z : ℂ) * z = -((c w : ℂ) * w) := h1
          _ = (c z : ℂ) * (-(c w : ℂ) / (c z : ℂ) * w) := by field_simp [hcz]
      rw [h2']; push_cast; ring
    have hpow : (z / w) ^ N = 1 := by
      rw [div_pow, hSN z (by simp), hSN w (by simp), div_one]
    rw [hreal] at hpow
    have hrpow : (-(c w / c z) : ℝ) ^ N = 1 := by exact_mod_cast hpow
    have hr1 : (-(c w / c z) : ℝ) = 1 := by
      rcases hNodd with ⟨k, rfl⟩
      have hge0 : (-(c w / c z) : ℝ) ≥ 0 := by
        by_contra hlt
        push Not at hlt
        have : (-(c w / c z) : ℝ) ^ (2 * k + 1) < 0 := Odd.pow_neg ⟨k, rfl⟩ hlt
        linarith
      have habs : (-(c w / c z) : ℝ) ^ (2 * k + 1) = 1 ^ (2 * k + 1) := by rw [one_pow]; exact hrpow
      exact (pow_left_inj₀ hge0 zero_le_one (by omega)).mp habs
    have hzeqw : z = w := by
      rw [hr1, Complex.ofReal_one] at hreal
      exact (div_eq_one_iff_eq hw_ne).mp hreal
    exact hzw hzeqw
  have hne4 : S.card ≠ 4 := by
    intro h4
    obtain ⟨m, hmpos, hmdvd, hmsq, hmpr, hmratio⟩ :=
      mann_theorem ⟨hne, hroots, hcnz, hsum, hno_sub⟩ hNpos hSN
    have hmodd : Odd m := hNodd.of_dvd_nat hmdvd
    have hm_dvd3 : m ∣ 3 := by
      have hsub : m.primeFactors ⊆ {3} := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hple : p ≤ 4 := h4 ▸ hmpr p hpp hpm
        have hp2 : p ≠ 2 := by
          intro h2; subst h2; rcases hmodd with ⟨k, hk⟩; rcases hpm with ⟨q, hq⟩; omega
        have hne4' : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
        have hge2 := hpp.two_le
        exact Finset.mem_singleton.mpr (by omega)
      simpa using prod_primeFactors_dvd_of_subset hmsq hsub
    obtain ⟨z0, hz0⟩ := hne
    have h3 : ∀ z ∈ S, (z / z0) ^ 3 = 1 := by
      intro z hz
      rcases hm_dvd3 with ⟨q, hq⟩
      rw [hq, pow_mul, hmratio z hz z0 hz0, one_pow]
    have hprim3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hsub3 : S.image (· / z0) ⊆ Finset.image (fun k : Fin 3 => Complex.exp (2 * Real.pi * Complex.I / 3) ^ k.val) Finset.univ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := hprim3.eq_pow_of_pow_eq_one (h3 z hz)
      exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hkeq⟩
    have hz0_ne : z0 ≠ 0 := isRootOfUnity_ne_zero (hroots z0 hz0)
    have hcard_le : S.card ≤ 3 := by
      calc S.card = (S.image (· / z0)).card :=
            (Finset.card_image_of_injOn fun x _ y _ h => (div_left_inj₀ hz0_ne).mp h).symm
        _ ≤ _ := Finset.card_le_card hsub3
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    omega
  omega

/-- A minimal vanishing subset of size 3 of odd-order roots of unity has equal coefficients
and sums to `0`. -/
lemma minimal_odd_card_three {S : Finset ℂ} {c : ℂ → ℚ} (hmin : IsMinimalVanishing S c)
    {N : ℕ} (hNodd : Odd N) (hSN : ∀ z ∈ S, z ^ N = 1) (h3 : S.card = 3) :
    (∀ z ∈ S, ∀ w ∈ S, c z = c w) ∧
    (∀ z ∈ S, ∀ w ∈ S, (z / w) ^ 3 = 1) ∧
    (∀ z ∈ S, ∀ w ∈ S, z ≠ w → ∀ u ∈ S, u ≠ z → u ≠ w → u = -(z + w)) := by
  have hNpos : 0 < N := by rcases hNodd with ⟨k, rfl⟩; omega
  obtain ⟨m, hmpos, hmdvd, hmsq, hmpr, hmratio⟩ := mann_theorem hmin hNpos hSN
  have hmodd : Odd m := hNodd.of_dvd_nat hmdvd
  have hm_dvd3 : m ∣ 3 := by
    have hsub : m.primeFactors ⊆ {3} := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ 3 := h3 ▸ hmpr p hpp hpm
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; rcases hmodd with ⟨k, hk⟩; rcases hpm with ⟨q, hq⟩; omega
      have hge2 := hpp.two_le
      exact Finset.mem_singleton.mpr (by omega)
    simpa using prod_primeFactors_dvd_of_subset hmsq hsub
  have hrat3 : ∀ z ∈ S, ∀ w ∈ S, (z / w) ^ 3 = 1 := by
    intro z hz w hw
    rcases hm_dvd3 with ⟨q, hq⟩
    rw [hq, pow_mul, hmratio z hz w hw, one_pow]
  obtain ⟨x, y, z, hxy, hxz, hyz, hSeq⟩ := Finset.card_eq_three.mp h3
  have hx_ne : x ≠ 0 := isRootOfUnity_ne_zero (hmin.2.1 x (by simp [hSeq]))
  set ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim3 : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hy3 : (y / x) ^ 3 = 1 := hrat3 y (by simp [hSeq]) x (by simp [hSeq])
  have hz3 : (z / x) ^ 3 = 1 := hrat3 z (by simp [hSeq]) x (by simp [hSeq])
  have hy1 : y / x ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hx_ne).mp h).symm
  have hz1 : z / x ≠ 1 := fun h => hxz ((div_eq_one_iff_eq hx_ne).mp h).symm
  have hyz' : y / x ≠ z / x := fun h => hyz ((div_left_inj₀ hx_ne).mp h)
  have hsum_ratio : 1 + y / x + z / x = 0 := by
    obtain ⟨ky, hkylt, hky⟩ := hprim3.eq_pow_of_pow_eq_one hy3
    obtain ⟨kz, hkzlt, hkz⟩ := hprim3.eq_pow_of_pow_eq_one hz3
    have hky0 : ky ≠ 0 := fun h => hy1 (by rw [← hky, h, pow_zero])
    have hkz0 : kz ≠ 0 := fun h => hz1 (by rw [← hkz, h, pow_zero])
    have hkyz : ky ≠ kz := fun h => hyz' (by rw [← hky, ← hkz, h])
    have hgeom : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [hprim3.pow_eq_one, sub_self] at hgeom
    have hωsum : 1 + ω + ω ^ 2 = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr (hprim3.ne_one (by decide)))
    have hcases : (ky = 1 ∧ kz = 2) ∨ (ky = 2 ∧ kz = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hky, ← hkz, pow_one]; exact hωsum
    · rw [← hky, ← hkz, pow_one]; linear_combination hωsum
  have hsum_xyz : x + y + z = 0 := by
    have := congrArg (· * x) hsum_ratio
    simp only [add_mul, one_mul, div_mul_cancel₀ _ hx_ne, zero_mul] at this
    exact this
  have hsum_S : (c x : ℂ) * x + (c y : ℂ) * y + (c z : ℂ) * z = 0 := by
    have h0 := hmin.2.2.2.1
    rw [hSeq] at h0
    simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset ℂ) by simp [hxy, hxz]),
      Finset.sum_pair hyz, ← add_assoc] at h0
    exact h0
  have hlin : ((c x - c z : ℚ) : ℂ) + ((c y - c z : ℚ) : ℂ) * (y / x) = 0 := by
    have h1 : ((c x : ℂ) - (c z : ℂ)) * x + ((c y : ℂ) - (c z : ℂ)) * y = 0 := by
      linear_combination hsum_S - (c z : ℂ) * hsum_xyz
    have h2 := congrArg (· / x) h1
    simp only [add_div, mul_div_cancel_right₀ _ hx_ne, zero_div, mul_div_assoc] at h2
    simpa [Rat.cast_sub] using h2
  have hy_not_real : (y / x).im ≠ 0 := by
    intro him
    have hre : y / x = ((y / x).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hre] at hy3
    have hr3 : (y / x).re ^ 3 = 1 := by exact_mod_cast hy3
    have hr1 : (y / x).re = 1 := by
      have : ((y / x).re - 1) * ((y / x).re ^ 2 + (y / x).re + 1) = 0 := by linarith
      have hpos : (y / x).re ^ 2 + (y / x).re + 1 > 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> linarith
    exact hy1 (by rw [hre, hr1, Complex.ofReal_one])
  have hcyz : c y = c z := by
    have him := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      zero_add, zero_mul, add_zero, Complex.zero_im] at him
    have h0 : ((c y - c z : ℚ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hy_not_real
    have h0' : c y - c z = 0 := by exact_mod_cast h0
    linarith
  have hcxz : c x = c z := by
    rw [hcyz, sub_self, Rat.cast_zero, zero_mul, add_zero] at hlin
    have h0 : c x - c z = 0 := by exact_mod_cast hlin
    linarith
  refine ⟨?_, hrat3, ?_⟩
  · intro u hu v hv
    rw [hSeq] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [hcxz, hcyz]
  · intro u hu v hv huv w hw hwu hwv
    rw [hSeq] at hu hv hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact absurd rfl hwu | exact absurd rfl hwv |
        linear_combination hsum_xyz

/-- For `N` odd and a minimal vanishing subset `S` with `S.card ≤ 8`, all ratios `z / w` satisfy
`(z / w) ^ 105 = 1`. -/
lemma minimal_odd_card_le_eight_dvd_105 {S : Finset ℂ} {c : ℂ → ℚ} (hmin : IsMinimalVanishing S c)
    {N : ℕ} (hNodd : Odd N) (hSN : ∀ z ∈ S, z ^ N = 1) (h8 : S.card ≤ 8) :
    ∀ z ∈ S, ∀ w ∈ S, (z / w) ^ 105 = 1 := by
  have hNpos : 0 < N := by rcases hNodd with ⟨k, rfl⟩; omega
  obtain ⟨m, hmpos, hmdvd, hmsq, hmpr, hmratio⟩ := mann_theorem hmin hNpos hSN
  have hmodd : Odd m := hNodd.of_dvd_nat hmdvd
  have hm_dvd105 : m ∣ 105 := by
    have hpf : m.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ 8 := le_trans (hmpr p hpp hpm) h8
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; rcases hmodd with ⟨k, hk⟩; rcases hpm with ⟨q, hq⟩; omega
      have hge2 := hpp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
      have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hpp (by decide)
      have hne8 : p ≠ 8 := fun h => by subst h; exact absurd hpp (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simpa using prod_primeFactors_dvd_of_subset hmsq hpf
  intro z hz w hw
  rcases hm_dvd105 with ⟨q, hq⟩
  rw [hq, pow_mul, hmratio z hz w hw, one_pow]

end CycleNoMixing
