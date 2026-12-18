import Mathlib
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1A

/-!
# Worker 1B: Quadratic Subfield Entanglement (`sqrt_mem_cyclotomic_iff`, Lemma 5)

Standalone complete proof of `ArtinHooleyArtinConstantNonpower.sqrt_mem_cyclotomic_iff` with exact signature matching
`Hooley1_KummerDegree.lean`. All helper lemmas are `private`.
-/

namespace ArtinHooleyArtinConstantNonpower

open Module NumberField Polynomial
open scoped NumberField BigOperators

section KummerConstruction

/-! ## Lemma 5 (`sqrt_mem_cyclotomic_iff`) and `private` helpers -/

/-- A squarefree integer `u ≠ 1` is not a square in `ℚ`. -/
private lemma not_sq_rat_of_squarefree {u : ℤ} (hu_sqf : Squarefree u) (hu_ne_one : u ≠ 1)
    (q : ℚ) : q ^ 2 ≠ (u : ℚ) := by
  intro hq
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 2 - C u, monic_X_pow_sub_C u two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hq, sub_self]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [eq_intCast] at hz
  have hzu : z ^ 2 = u := by
    exact Int.cast_injective (α := ℚ) (by push_cast; rw [hz, hq])
  have hunit : IsUnit z := hu_sqf z (by rw [← hzu, sq])
  rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> norm_num at hzu <;> exact hu_ne_one hzu.symm

/-- If `u : ℤ` is squarefree and `u * q ^ 2` is an integer for `q : ℚ`, then `q` is an integer. -/
private lemma rat_is_int_of_sqfree_mul_sq_eq_int {u : ℤ} (hu_sqf : Squarefree u)
    {q : ℚ} {m : ℤ} (h : (u : ℚ) * q ^ 2 = (m : ℚ)) : ∃ b : ℤ, (b : ℚ) = q := by
  have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : ((u * q.num ^ 2 : ℤ) : ℚ) = ((m * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hq] at h
    field_simp at h
    linarith
  have hmulZ : u * q.num ^ 2 = m * (q.den : ℤ) ^ 2 := Int.cast_injective hmulQ
  have hdvd : (q.den : ℤ) ^ 2 ∣ u * q.num ^ 2 := ⟨m, by linarith⟩
  have hcop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact q.reduced.symm
  have hdvd_u : (q.den : ℤ) * (q.den : ℤ) ∣ u := by
    rw [← sq]
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hunit : IsUnit (q.den : ℤ) := hu_sqf (q.den : ℤ) hdvd_u
  have hden1 : q.den = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega
  refine ⟨q.num, ?_⟩
  calc
    (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) := by rw [hden1]; simp
    _ = q := hq

/-- Exact discriminant of a quadratic field `E = ℚ(w)` with `w ^ 2 = u`, `u ≠ 1` squarefree:
`discr E = u` if `u % 4 = 1`, and `discr E = 4 * u` otherwise. -/
private lemma quadratic_discr_eq {E : Type*} [Field E] [NumberField E]
    {u : ℤ} (hu_sqf : Squarefree u) (hu_ne_one : u ≠ 1)
    {w : E} (hw2 : w ^ 2 = (u : E))
    (hgen : IntermediateField.adjoin ℚ ({w} : Set E) = ⊤) :
    NumberField.discr E = if u % 4 = 1 then u else 4 * u := by
  have hirr : Irreducible (X ^ 2 - C (u : ℚ) : ℚ[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two (not_sq_rat_of_squarefree hu_sqf hu_ne_one)
  have hmon : (X ^ 2 - C (u : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have haeval : aeval w (X ^ 2 - C (u : ℚ) : ℚ[X]) = 0 := by
    simp [hw2]
  have hmin : minpoly ℚ w = X ^ 2 - C (u : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  have hw_int : IsIntegral ℚ w := IsIntegral.of_finite ℚ w
  have hw_intZ : IsIntegral ℤ w := by
    refine ⟨X ^ 2 - C u, monic_X_pow_sub_C u two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hw2, sub_self]
  -- Build a `ℚ`-basis `B` of `E` with `B 0 = 1` and `B 1 = w`.
  let pbTop : PowerBasis ℚ (⊤ : IntermediateField ℚ E) :=
    (IntermediateField.adjoin.powerBasis hw_int).map (IntermediateField.equivOfEq hgen)
  let pb : PowerBasis ℚ E := pbTop.map IntermediateField.topEquiv
  have hpb_gen : pb.gen = w := by
    simp [pb, pbTop, IntermediateField.adjoin.powerBasis_gen]
  have hpb_dim : pb.dim = 2 := by
    simp only [pb, pbTop, PowerBasis.map_dim, IntermediateField.adjoin.powerBasis_dim,
      hmin, natDegree_X_pow_sub_C]
  let B : Basis (Fin 2) ℚ E := pb.basis.reindex (finCongr hpb_dim)
  have hB0 : B 0 = 1 := by
    rw [Basis.reindex_apply, pb.basis_eq_pow]
    simp
  have hB1 : B 1 = w := by
    rw [Basis.reindex_apply, pb.basis_eq_pow, hpb_gen]
    simp
  -- Every `x : E` has unique coordinates `r, s : ℚ` with `x = (r : E) + (s : E) * w`.
  have hdecomp : ∀ x : E, x = (B.repr x 0 : E) + (B.repr x 1 : E) * w := by
    intro x
    have hx := (B.sum_repr x).symm
    rw [Fin.sum_univ_two, hB0, hB1] at hx
    simpa [Algebra.smul_def, mul_one] using hx
  -- Compute left multiplication matrix, trace, and norm on `(r : E) + (s : E) * w`.
  have hlm : ∀ (r s : ℚ),
      Algebra.leftMulMatrix B ((r : E) + (s : E) * w) = !![r, s * (u : ℚ); s, r] := by
    intro r s
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul0 : ((r : E) + (s : E) * w) * B 0 = r • B 0 + s • B 1 := by
      rw [hB0, hB1]; simp [Algebra.smul_def]
    have hmul1 : ((r : E) + (s : E) * w) * B 1 = (s * (u : ℚ)) • B 0 + r • B 1 := by
      rw [hB0, hB1]
      have h : ((r : E) + (s : E) * w) * w = (s : E) * w ^ 2 + (r : E) * w := by ring
      rw [h, hw2]
      simp [Algebra.smul_def]
    fin_cases i <;> fin_cases j
    · change B.repr (((r : E) + (s : E) * w) * B 0) 0 = r
      rw [hmul0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
    · change B.repr (((r : E) + (s : E) * w) * B 1) 0 = s * (u : ℚ)
      rw [hmul1, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
    · change B.repr (((r : E) + (s : E) * w) * B 0) 1 = s
      rw [hmul0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
    · change B.repr (((r : E) + (s : E) * w) * B 1) 1 = r
      rw [hmul1, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
  have htrace : ∀ (r s : ℚ), Algebra.trace ℚ E ((r : E) + (s : E) * w) = 2 * r := by
    intro r s
    rw [Algebra.trace_eq_matrix_trace B, hlm r s, Matrix.trace_fin_two]
    simp; ring
  have hnorm : ∀ (r s : ℚ), Algebra.norm ℚ ((r : E) + (s : E) * w) = r ^ 2 - (u : ℚ) * s ^ 2 := by
    intro r s
    rw [Algebra.norm_eq_matrix_det B, hlm r s, Matrix.det_fin_two]
    simp; ring
  -- Integrality characterization of `x = r + s * w ∈ 𝓞 E`.
  have hint_coords : ∀ x : 𝓞 E,
      ∃ a b : ℤ, B.repr (x : E) 0 = (a : ℚ) / 2 ∧ B.repr (x : E) 1 = (b : ℚ) / 2 ∧
        (4 : ℤ) ∣ a ^ 2 - u * b ^ 2 := by
    intro x
    set r := B.repr (x : E) 0
    set s := B.repr (x : E) 1
    have hx_eq : (x : E) = (r : E) + (s : E) * w := hdecomp (x : E)
    have htr_int : (Algebra.trace ℤ (𝓞 E) x : ℚ) = 2 * r := by
      rw [Algebra.coe_trace_int, hx_eq, htrace]
    have hnm_int : (Algebra.norm ℤ x : ℚ) = r ^ 2 - (u : ℚ) * s ^ 2 := by
      rw [Algebra.coe_norm_int, hx_eq, hnorm]
    set a : ℤ := Algebra.trace ℤ (𝓞 E) x
    set c : ℤ := Algebra.norm ℤ x
    have h2s_sq : (u : ℚ) * (2 * s) ^ 2 = ((a ^ 2 - 4 * c : ℤ) : ℚ) := by
      push_cast
      rw [htr_int, hnm_int]
      ring
    obtain ⟨b, hb⟩ := rat_is_int_of_sqfree_mul_sq_eq_int hu_sqf h2s_sq
    refine ⟨a, b, by linarith, by linarith, ?_⟩
    have h4c : ((a ^ 2 - u * b ^ 2 : ℤ) : ℚ) = ((4 * c : ℤ) : ℚ) := by
      push_cast
      rw [htr_int, hb, hnm_int]
      ring
    exact ⟨c, Int.cast_injective h4c⟩
  -- Split on `u % 4 = 1`.
  split_ifs with hmod
  · -- Case `u % 4 = 1`: `ℤ`-basis `{1, (1 + w) / 2}`, discriminant `u`.
    set ω : E := ((1 : ℚ) / 2 : E) + ((1 : ℚ) / 2 : E) * w
    have hω_int : IsIntegral ℤ ω := by
      refine ⟨X ^ 2 - X + C ((1 - u) / 4 : ℤ), ?_, ?_⟩
      · have hpoly : (X ^ 2 - X + C ((1 - u) / 4 : ℤ) : ℤ[X]) =
            X ^ 2 + (-X + C ((1 - u) / 4 : ℤ)) := by ring
        rw [hpoly]
        refine (monic_X_pow 2).add_of_left ?_
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · rw [degree_neg, degree_X, degree_X_pow]; norm_num
        · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; norm_num)
      · have h4u : (4 : ℤ) * ((1 - u) / 4) = 1 - u := by omega
        have h4uE : (4 : E) * (((1 - u) / 4 : ℤ) : E) = 1 - (u : E) := by
          exact_mod_cast h4u
        rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast]
        have h2 : ω ^ 2 - ω = ((w ^ 2 - 1) / 4 : E) := by
          simp only [ω]; push_cast; ring
        rw [h2, hw2]
        have h4ne : (4 : E) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h4ne
        calc
          (4 : E) * (((u : E) - 1) / 4 + (((1 - u) / 4 : ℤ) : E))
              = ((u : E) - 1) + (4 : E) * (((1 - u) / 4 : ℤ) : E) := by field_simp
          _ = ((u : E) - 1) + (1 - (u : E)) := by rw [h4uE]
          _ = 0 := by ring
          _ = (4 : E) * 0 := by ring
    let ωO : 𝓞 E := ⟨ω, hω_int⟩
    let v : Fin 2 → 𝓞 E := ![1, ωO]
    have hv0 : (algebraMap (𝓞 E) E) (v 0) = 1 := rfl
    have hv1 : (algebraMap (𝓞 E) E) (v 1) = ω := rfl
    have hv_li : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : (algebraMap (𝓞 E) E) (∑ j, g j • v j) = 0 := by rw [hg, map_zero]
      rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, hv0, hv1] at h0
      have hlin : (((g 0 : ℚ) + (g 1 : ℚ) / 2) : ℚ) • B 0 + ((g 1 : ℚ) / 2) • B 1 = 0 := by
        rw [hB0, hB1]
        simp only [Algebra.smul_def, map_add, map_div₀, map_intCast, map_ofNat, mul_one]
        simp only [zsmul_eq_mul, mul_one, ω] at h0
        push_cast at h0 ⊢
        linear_combination h0
      have hrepr1 := congrArg (fun z => B.repr z 1) hlin
      simp only [map_add, map_smul, map_zero, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.zero_apply] at hrepr1
      have hg1Q : (g 1 : ℚ) = 0 := by
        simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, smul_eq_mul, mul_one] at hrepr1
        linarith
      have hg1 : g 1 = 0 := Int.cast_injective hg1Q
      have hrepr0 := congrArg (fun z => B.repr z 0) hlin
      simp only [map_add, map_smul, map_zero, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.zero_apply, hg1, Int.cast_zero, zero_div] at hrepr0
      have hg0Q : (g 0 : ℚ) = 0 := by
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, mul_one] at hrepr0
        linarith
      have hg0 : g 0 = 0 := Int.cast_injective hg0Q
      fin_cases i <;> assumption
    have hv_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro x _
      obtain ⟨a, b, hr, hs, hdvd⟩ := hint_coords x
      have hpar : (2 : ℤ) ∣ a - b := by
        obtain ⟨c, hc⟩ := hdvd
        have hodd_u : u % 2 = 1 := by omega
        have hsq_mod : (a ^ 2 - u * b ^ 2) % 2 = 0 := by omega
        have ha2 : a ^ 2 % 2 = a % 2 := by
          rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [sq, Int.mul_emod, h]
        have hb2 : b ^ 2 % 2 = b % 2 := by
          rcases Int.emod_two_eq_zero_or_one b with h | h <;> simp [sq, Int.mul_emod, h]
        have h1 : (a ^ 2 - u * b ^ 2) % 2 = (a % 2 - b % 2) % 2 := by
          rw [Int.sub_emod, Int.mul_emod, hodd_u, ha2, hb2, one_mul, Int.emod_emod]
        have : (a - b) % 2 = 0 := by omega
        exact Int.dvd_of_emod_eq_zero this
      obtain ⟨k, hk⟩ := hpar
      have hx_eq : x = k • v 0 + b • v 1 := by
        apply RingOfIntegers.ext
        change (algebraMap (𝓞 E) E) x = (algebraMap (𝓞 E) E) (k • v 0 + b • v 1)
        rw [map_add, map_zsmul, map_zsmul, hv0, hv1]
        have hxE : (algebraMap (𝓞 E) E) x = (B.repr (x : E) 0 : E) + (B.repr (x : E) 1 : E) * w :=
          hdecomp (x : E)
        rw [hxE, hr, hs]
        have ha_eq : (a : E) = 2 * (k : E) + (b : E) := by
          exact_mod_cast (show a = 2 * k + b by omega)
        simp only [zsmul_eq_mul, mul_one, ω]
        push_cast
        rw [ha_eq]
        ring
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    let e : Basis (Fin 2) ℤ (𝓞 E) := Basis.mk hv_li hv_span
    have hdiscrQ : (NumberField.discr E : ℚ) = (u : ℚ) := by
      change (algebraMap ℤ ℚ) (NumberField.discr E) = (u : ℚ)
      rw [← NumberField.discr_eq_discr E e,
        ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) E e]
      have he0 : (e 0 : E) = 1 := by simp [e, v]
      have he1 : (e 1 : E) = ω := by
        change (algebraMap (𝓞 E) E) (e 1) = ω
        simp [e, hv1]
      have h00 : Algebra.trace ℚ E ((e 0 : E) * (e 0 : E)) = 2 := by
        have h : ((e 0 : E) * (e 0 : E)) = ((1 : ℚ) : E) + ((0 : ℚ) : E) * w := by
          rw [he0]; simp
        rw [h, htrace]; norm_num
      have h01 : Algebra.trace ℚ E ((e 0 : E) * (e 1 : E)) = 1 := by
        have h : ((e 0 : E) * (e 1 : E)) = ((1 / 2 : ℚ) : E) + ((1 / 2 : ℚ) : E) * w := by
          rw [he0, he1]; simp [ω]
        rw [h, htrace]; norm_num
      have h10 : Algebra.trace ℚ E ((e 1 : E) * (e 0 : E)) = 1 := by
        rw [mul_comm]; exact h01
      have h11 : Algebra.trace ℚ E ((e 1 : E) * (e 1 : E)) = (1 + (u : ℚ)) / 2 := by
        have h : ((e 1 : E) * (e 1 : E)) =
            (((1 + (u : ℚ)) / 4 : ℚ) : E) + ((1 / 2 : ℚ) : E) * w := by
          rw [he1]
          have hsq : ω * ω = (1 + w ^ 2) / 4 + (1 / 2 : E) * w := by
            simp only [ω]; push_cast; ring
          rw [hsq, hw2]; push_cast; ring
        rw [h, htrace]; ring
      rw [Algebra.discr_def, Matrix.det_fin_two]
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Basis.localizationLocalization_apply]
      rw [h00, h01, h10, h11]
      ring
    exact Int.cast_injective hdiscrQ
  · -- Case `u % 4 ≠ 1`: `ℤ`-basis `{1, w}`, discriminant `4 * u`.
    have hu_mod4 : u % 4 = 2 ∨ u % 4 = 3 := by
      have hnot0 : u % 4 ≠ 0 := by
        intro h0
        have h4 : (2 : ℤ) * 2 ∣ u := ⟨u / 4, by omega⟩
        exact (Int.isUnit_iff.not.mpr (by omega)) (hu_sqf 2 h4)
      omega
    let wO : 𝓞 E := ⟨w, hw_intZ⟩
    let v : Fin 2 → 𝓞 E := ![1, wO]
    have hv0 : (algebraMap (𝓞 E) E) (v 0) = 1 := rfl
    have hv1 : (algebraMap (𝓞 E) E) (v 1) = w := rfl
    have hv_li : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : (algebraMap (𝓞 E) E) (∑ j, g j • v j) = 0 := by rw [hg, map_zero]
      rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, hv0, hv1] at h0
      have hlin : (g 0 : ℚ) • B 0 + (g 1 : ℚ) • B 1 = 0 := by
        rw [hB0, hB1]
        simp only [Algebra.smul_def, map_intCast, mul_one]
        simpa only [zsmul_eq_mul, mul_one] using h0
      have hrepr1 := congrArg (fun z => B.repr z 1) hlin
      simp only [map_add, map_smul, map_zero, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.zero_apply] at hrepr1
      have hg1Q : (g 1 : ℚ) = 0 := by
        simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, smul_eq_mul, mul_one] at hrepr1
        linarith
      have hrepr0 := congrArg (fun z => B.repr z 0) hlin
      simp only [map_add, map_smul, map_zero, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.zero_apply] at hrepr0
      have hg0Q : (g 0 : ℚ) = 0 := by
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, mul_one] at hrepr0
        linarith
      have hg0 : g 0 = 0 := Int.cast_injective hg0Q
      have hg1 : g 1 = 0 := Int.cast_injective hg1Q
      fin_cases i <;> assumption
    have hv_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro x _
      obtain ⟨a, b, hr, hs, hdvd⟩ := hint_coords x
      have hab_even : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
        obtain ⟨c, hc⟩ := hdvd
        set qa := a / 2
        set ra := a % 2
        set qb := b / 2
        set rb := b % 2
        set qu := u / 4
        set ru := u % 4
        have ha_eq : a = 2 * qa + ra := by omega
        have hb_eq : b = 2 * qb + rb := by omega
        have hu_eq : u = 4 * qu + ru := by omega
        have hrem : 4 ∣ ra ^ 2 - ru * rb ^ 2 := by
          refine ⟨c - (qa ^ 2 + qa * ra - qu * (2 * qb + rb) ^ 2 - ru * (qb ^ 2 + qb * rb)), ?_⟩
          rw [ha_eq, hb_eq, hu_eq] at hc
          linarith
        obtain ⟨d, hd⟩ := hrem
        have hra : ra = 0 ∨ ra = 1 := Int.emod_two_eq_zero_or_one a
        have hrb : rb = 0 ∨ rb = 1 := Int.emod_two_eq_zero_or_one b
        have hboth : ra = 0 ∧ rb = 0 := by
          rcases hra with hra | hra <;> rcases hrb with hrb | hrb <;>
            rcases hu_mod4 with hru | hru <;>
            simp only [hra, hrb, hru] at hd <;> omega
        exact ⟨Int.dvd_of_emod_eq_zero hboth.1, Int.dvd_of_emod_eq_zero hboth.2⟩
      obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hab_even
      have hx_eq : x = k1 • v 0 + k2 • v 1 := by
        apply RingOfIntegers.ext
        change (algebraMap (𝓞 E) E) x = (algebraMap (𝓞 E) E) (k1 • v 0 + k2 • v 1)
        rw [map_add, map_zsmul, map_zsmul, hv0, hv1]
        have hxE : (algebraMap (𝓞 E) E) x = (B.repr (x : E) 0 : E) + (B.repr (x : E) 1 : E) * w :=
          hdecomp (x : E)
        rw [hxE, hr, hs, hk1, hk2]
        simp only [zsmul_eq_mul, mul_one]
        push_cast; ring
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    let e : Basis (Fin 2) ℤ (𝓞 E) := Basis.mk hv_li hv_span
    have hdiscrQ : (NumberField.discr E : ℚ) = ((4 * u : ℤ) : ℚ) := by
      change (algebraMap ℤ ℚ) (NumberField.discr E) = ((4 * u : ℤ) : ℚ)
      rw [← NumberField.discr_eq_discr E e,
        ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) E e]
      have he0 : (e 0 : E) = 1 := by simp [e, v]
      have he1 : (e 1 : E) = w := by
        change (algebraMap (𝓞 E) E) (e 1) = w
        simp [e, hv1]
      have h00 : Algebra.trace ℚ E ((e 0 : E) * (e 0 : E)) = 2 := by
        have h : ((e 0 : E) * (e 0 : E)) = ((1 : ℚ) : E) + ((0 : ℚ) : E) * w := by
          rw [he0]; simp
        rw [h, htrace]; norm_num
      have h01 : Algebra.trace ℚ E ((e 0 : E) * (e 1 : E)) = 0 := by
        have h : ((e 0 : E) * (e 1 : E)) = ((0 : ℚ) : E) + ((1 : ℚ) : E) * w := by
          rw [he0, he1]; simp
        rw [h, htrace]; norm_num
      have h10 : Algebra.trace ℚ E ((e 1 : E) * (e 0 : E)) = 0 := by
        rw [mul_comm]; exact h01
      have h11 : Algebra.trace ℚ E ((e 1 : E) * (e 1 : E)) = 2 * (u : ℚ) := by
        have h : ((e 1 : E) * (e 1 : E)) = ((u : ℚ) : E) + ((0 : ℚ) : E) * w := by
          rw [he1, ← sq, hw2]; simp
        rw [h, htrace]
      rw [Algebra.discr_def, Matrix.det_fin_two]
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Basis.localizationLocalization_apply]
      rw [h00, h01, h10, h11]
      push_cast; ring
    exact Int.cast_injective hdiscrQ

/-- For an odd prime `p ∣ k`, there exists a quadratic Gauss sum `g ∈ ℚ(ζ_k)` with
`g ^ 2 = (-1) ^ ((p - 1) / 2) * p`. -/
private lemma exists_gaussSum_mem_cyclotomic {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k ≠ 0) (hpk : p ∣ k) :
    ∃ g : ℂ, g ^ 2 = (((-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) : ℤ) : ℂ) ∧
      g ∈ IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set L := IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ)
  have hζk : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk
  set η : ℂ := (zetaC k) ^ (k / p)
  have hη : IsPrimitiveRoot η p := by
    have hk_eq : k = (k / p) * p := (Nat.div_mul_cancel hpk).symm
    exact hζk.pow (Nat.pos_of_ne_zero hk) hk_eq
  have hηL : η ∈ L := Subalgebra.pow_mem L.toSubalgebra (IntermediateField.subset_adjoin ℚ _ rfl) _
  let ψ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hη.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hη
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hχ_ne : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have hval := congrArg (fun f : MulChar (ZMod p) ℂ => f a) h1
    simp only [χ, MulChar.ringHomComp_apply, ha, map_neg, map_one, MulChar.one_apply a.isUnit] at hval
    norm_num at hval
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  refine ⟨gaussSum χ ψ, ?_, ?_⟩
  · rw [gaussSum_sq hχ_ne hχ_quad hψ]
    simp only [χ, MulChar.ringHomComp_apply, ZMod.card, eq_intCast, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_eq_neg_one_pow hp_mod2]
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    rw [hdiv]
    push_cast; rfl
  · rw [gaussSum]
    refine Subalgebra.sum_mem L.toSubalgebra fun a _ => ?_
    refine Subalgebra.mul_mem L.toSubalgebra ?_ ?_
    · simp only [χ, MulChar.ringHomComp_apply, eq_intCast]
      exact intCast_mem L _
    · simp only [ψ, AddChar.zmodChar_apply]
      exact Subalgebra.pow_mem L.toSubalgebra hηL _

/-- Claim B (Quadratic Subfield Entanglement): for squarefree `u ≠ 1` and odd squarefree `k_odd`,
`√u ∈ ℚ(ζ_{k_odd}) ↔ u % 4 = 1 ∧ u.natAbs ∣ k_odd`. -/
lemma sqrt_mem_cyclotomic_iff {u : ℤ} (hu_sqf : Squarefree u) (hu_ne_one : u ≠ 1)
    {k : ℕ} (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k) (hk_odd : Odd k) :
    (∃ w : ℂ, w ^ 2 = (u : ℂ) ∧ w ∈ IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ)) ↔
      (u % 4 = 1 ∧ u.natAbs ∣ k) := by
  have hk : k ≠ 0 := hk_sqf.ne_zero
  have _hk_pos_use : 0 < k := hk_pos
  have : NeZero k := ⟨hk⟩
  set L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zetaC k} : Set ℂ)
  have hζk : IsPrimitiveRoot (zetaC k) k := zetaC_isPrimitiveRoot hk
  have : IsCyclotomicExtension {k} ℚ L := hζk.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField L := IsCyclotomicExtension.numberField {k} ℚ L
  constructor
  · -- (→): Compare discriminants via `discr E' ∣ discr L` and `(discr L).natAbs ∣ k ^ φ(k)`.
    rintro ⟨w, hw2, hwL⟩
    let wL : L := ⟨w, hwL⟩
    let E' : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({wL} : Set L)
    let wE : E' := ⟨wL, IntermediateField.subset_adjoin ℚ _ rfl⟩
    have hwE2 : wE ^ 2 = (u : E') := by
      apply Subtype.ext; apply Subtype.ext
      simpa [wE, wL] using hw2
    have hE'gen : IntermediateField.adjoin ℚ ({wE} : Set E') = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmap : (IntermediateField.adjoin ℚ ({wE} : Set E')).map E'.val = E' := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
        rfl
      have h1 : (x : L) ∈ (IntermediateField.adjoin ℚ ({wE} : Set E')).map E'.val := by
        rw [hmap]; exact x.2
      obtain ⟨y, hy, hyx⟩ := h1
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have hdiscrE : NumberField.discr E' = if u % 4 = 1 then u else 4 * u :=
      quadratic_discr_eq hu_sqf hu_ne_one hwE2 hE'gen
    have hdvd_discr : NumberField.discr E' ∣ NumberField.discr L :=
      NumberField.discr_dvd_discr E' L
    have hdvd_nat : (NumberField.discr E').natAbs ∣ (NumberField.discr L).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_discr
    have hL_dvd : (NumberField.discr L).natAbs ∣ k ^ k.totient := by
      rw [IsCyclotomicExtension.Rat.natAbs_discr k L]
      exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd k)
    have hE_dvd_k : (NumberField.discr E').natAbs ∣ k ^ k.totient := hdvd_nat.trans hL_dvd
    have hmod : u % 4 = 1 := by
      by_contra hne
      rw [ite_eq_right hne] at hdiscrE
      have h2_dvd : 2 ∣ (NumberField.discr E').natAbs := by
        rw [hdiscrE, Int.natAbs_mul]
        exact dvd_mul_of_dvd_left (by decide : 2 ∣ (4 : ℤ).natAbs) _
      have h2k : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (h2_dvd.trans hE_dvd_k)
      exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2k)
    refine ⟨hmod, ?_⟩
    rw [ite_eq_left hmod] at hdiscrE
    rw [hdiscrE] at hE_dvd_k
    have hu_nat_sqf : Squarefree u.natAbs := Int.squarefree_natAbs.mpr hu_sqf
    rw [← Nat.prod_primeFactors_of_squarefree hu_nat_sqf]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu : p ∣ u.natAbs := Nat.dvd_of_mem_primeFactors hp
    exact hpr.dvd_of_dvd_pow (hpu.trans hE_dvd_k)
  · -- (←): Product of quadratic Gauss sums over `p ∈ u.natAbs.primeFactors`.
    rintro ⟨hmod, hu_dvd⟩
    have hu_sqf_nat : Squarefree u.natAbs := Int.squarefree_natAbs.mpr hu_sqf
    have hp_odd : ∀ p ∈ u.natAbs.primeFactors, p ≠ 2 := by
      intro p hp heq
      subst heq
      have h2u : 2 ∣ u.natAbs := Nat.dvd_of_mem_primeFactors hp
      have h2k : 2 ∣ k := h2u.trans hu_dvd
      exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2k)
    let pStar : ℕ → ℤ := fun p => (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)
    have hpStar_mod4 : ∀ p ∈ u.natAbs.primeFactors, pStar p % 4 = 1 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 := hp_odd p hp
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have h2 : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hne2)
        omega
      rcases hp_mod with h1 | h3
      · have hev : Even ((p - 1) / 2) := by
          rw [Nat.even_iff]; omega
        simp only [pStar, hev.neg_one_pow, one_mul]
        omega
      · have hodd_half : Odd ((p - 1) / 2) := by
          rw [Nat.odd_iff]; omega
        simp only [pStar, hodd_half.neg_one_pow, neg_one_mul]
        omega
    have hprod_mod4 : (∏ p ∈ u.natAbs.primeFactors, pStar p) % 4 = 1 := by
      refine Finset.prod_induction (f := pStar) (p := fun x : ℤ => x % 4 = 1)
        (fun a b ha hb => by rw [Int.mul_emod, ha, hb]; norm_num) (by norm_num) hpStar_mod4
    have hprod_natAbs : (∏ p ∈ u.natAbs.primeFactors, pStar p).natAbs = u.natAbs := by
      have h1 : ∀ s : Finset ℕ, (∏ p ∈ s, pStar p).natAbs = ∏ p ∈ s, (pStar p).natAbs := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
      rw [h1]
      have h2 : ∀ p ∈ u.natAbs.primeFactors, (pStar p).natAbs = p := by
        intro p _
        simp [pStar, Int.natAbs_mul, Int.natAbs_pow]
      rw [Finset.prod_congr rfl h2, Nat.prod_primeFactors_of_squarefree hu_sqf_nat]
    have hprod_eq : ∏ p ∈ u.natAbs.primeFactors, pStar p = u := by
      rcases Int.natAbs_eq_natAbs_iff.mp hprod_natAbs with h | h
      · exact h
      · rw [h] at hprod_mod4
        omega
    have hchoose : ∀ p : ℕ, ∃ g : ℂ,
        (p ∈ u.natAbs.primeFactors → g ^ 2 = (pStar p : ℂ) ∧ g ∈ L) := by
      intro p
      by_cases hp : p ∈ u.natAbs.primeFactors
      · obtain ⟨g, hg2, hgL⟩ := exists_gaussSum_mem_cyclotomic
          (Nat.prime_of_mem_primeFactors hp) (hp_odd p hp) hk
          ((Nat.dvd_of_mem_primeFactors hp).trans hu_dvd)
        exact ⟨g, fun _ => ⟨hg2, hgL⟩⟩
      · exact ⟨1, fun h => (hp h).elim⟩
    choose g hg using hchoose
    refine ⟨∏ p ∈ u.natAbs.primeFactors, g p, ?_, ?_⟩
    · rw [← Finset.prod_pow]
      calc
        ∏ p ∈ u.natAbs.primeFactors, g p ^ 2
            = ∏ p ∈ u.natAbs.primeFactors, (pStar p : ℂ) :=
              Finset.prod_congr rfl fun p hp => (hg p hp).1
        _ = ((∏ p ∈ u.natAbs.primeFactors, pStar p : ℤ) : ℂ) := by push_cast; rfl
        _ = (u : ℂ) := by rw [hprod_eq]
    · exact Subalgebra.prod_mem L.toSubalgebra fun p hp => (hg p hp).2

end KummerConstruction

end ArtinHooleyArtinConstantNonpower
